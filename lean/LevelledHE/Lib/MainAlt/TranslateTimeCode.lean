module

public import LevelledHE.Lib.Main.Translate
public import CslibFrontier.Computability.Circuit.Boolean.Encoding

/-! The raw gate-list implementation of the constant-folding NAND translation. -/

@[expose] public section

namespace LevelledHE.Lib.MainAlt

open Cslib Cslib.Circuits LevelledHE.Lib.Main

abbrev WireValue := Bool ⊕ ℕ
abbrev NandGateCode := NandOp × List ℕ
abbrev BooleanGateCode := Boolean.Op × List ℕ
abbrev TranslationState := List NandGateCode × List WireValue
abbrev TranslationInput := ℕ × (List BooleanGateCode × List ℕ)
abbrev TranslationOutput := Bool ⊕ (ℕ × (List NandGateCode × List ℕ))

def readWire (n : ℕ) (values : List WireValue) (i : ℕ) : WireValue :=
  if i < n then .inr i else values.getD (i - n) (.inl false)

def emitFolded (base : ℕ) : FoldedGate ℕ → List NandGateCode × WireValue
  | .constant b => ([], .inl b)
  | .wire u => ([], .inr u)
  | .neg u => ([(.nand, [u, u])], .inr base)
  | .conj u v => ([(.nand, [u, v]), (.nand, [base, base])], .inr (base + 1))
  | .disj u v => ([(.nand, [u, u]), (.nand, [v, v]), (.nand, [base, base + 1])],
      .inr (base + 2))

def translateStep (n : ℕ) (state : TranslationState) (line : BooleanGateCode) :
    TranslationState :=
  let folded := foldGate line.1 fun i => readWire n state.2 (line.2.getD i 0)
  let next := emitFolded (n + state.1.length) folded
  (state.1 ++ next.1, state.2 ++ [next.2])

def translationState (n : ℕ) (gates : List BooleanGateCode) : TranslationState :=
  gates.foldl (translateStep n) ([], [])

def finishTranslation (n : ℕ) (state : TranslationState) (output : ℕ) :
    TranslationOutput :=
  (readWire n state.2 output).map id fun w => (n, state.1, [w])

def translateCode (input : TranslationInput) : TranslationOutput :=
  finishTranslation input.1 (translationState input.1 input.2.1) (input.2.2.getD 0 0)

def labelFolded {α β : Type} (f : α → β) : FoldedGate α → FoldedGate β
  | .constant b => .constant b
  | .wire u => .wire (f u)
  | .neg u => .neg (f u)
  | .conj u v => .conj (f u) (f v)
  | .disj u v => .disj (f u) (f v)

private theorem labelFolded_foldGate {α β : Type} (f : α → β) (op : Boolean.Op)
    (ws : Fin (Boolean.signature.Arity op) → Bool ⊕ α) :
    labelFolded f (foldGate op ws) = foldGate op (fun i => (ws i).map id f) := by
  cases op with
  | const => rfl
  | not => cases h : ws 0 <;> simp [h, foldGate, FoldedGate.not, labelFolded]
  | and =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [h₀, h₁, foldGate, FoldedGate.and, FoldedGate.ofWire, labelFolded]
  | or =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [h₀, h₁, foldGate, FoldedGate.or, FoldedGate.ofWire, labelFolded]

private theorem nandLine_code {n g : ℕ} (u v : Wire n g) :
    (nandLine u v).code = (.nand, [u.toNat, v.toNat]) := by
  simp [nandLine, Line.code, List.ofFn_succ]

private theorem nandLine_mapWires {n g m k : ℕ} (u v : Wire n g) (f : Wire n g → Wire m k) :
    (nandLine u v).mapWires f = nandLine (f u) (f v) := by
  change (⟨.nand, _⟩ : Line nandSignature m k) = ⟨.nand, _⟩
  congr 1
  funext i
  change f (if i = 0 then u else v) = if i = 0 then f u else f v
  split <;> rfl

private theorem attach_code {n g : ℕ} (p : Program nandSignature n g)
    (op : FoldedGate (Wire n g)) :
    (attach p op).2.1.code = p.code ++ (emitFolded (n + g) (labelFolded Wire.toNat op)).1 ∧
      (attach p op).2.2.map id Wire.toNat = (emitFolded (n + g) (labelFolded Wire.toNat op)).2 := by
  cases op <;>
    simp [attach, FoldedGate.gadget, Circuit.wiring, nandNot, nandAnd, nandOr,
      emitFolded, labelFolded, Program.append, nandLine_mapWires, nandLine_code,
      List.append_assoc, Nat.add_assoc]

private def reprState {n g : ℕ} (p : Program Boolean.signature n g) :
    TranslationState :=
  ((compileProgram p).2.1.code,
    List.ofFn fun i : Fin g => ((compileProgram p).2.2 (.gate i)).map id Wire.toNat)

private theorem compileProgram_input {n g : ℕ} (p : Program Boolean.signature n g) (i : Fin n) :
    (compileProgram p).2.2 (.input i) = .inr (.input i) := by
  induction p with
  | empty => rfl
  | gate q line ih =>
    simp [compileProgram, Wire.lastCases, Function.comp_apply, ih]

private theorem readWire_reprState {n g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g) :
    readWire n (reprState p).2 w.toNat = ((compileProgram p).2.2 w).map id Wire.toNat := by
  cases w with
  | input i => simp [readWire, Wire.toNat, i.isLt, compileProgram_input]
  | gate i =>
    simp [readWire, reprState, Nat.not_lt.mpr (Nat.le_add_right n i.val)]

private theorem reprState_gate {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) :
    reprState (.gate p line) = translateStep n (reprState p) line.code := by
  let prior := compileProgram p
  let folded := foldGate line.op (prior.2.2 ∘ line.wires)
  let next := attach prior.2.1 folded
  have hf : foldGate line.code.1
      (fun i => readWire n (reprState p).2 (line.code.2.getD i 0)) =
      labelFolded Wire.toNat folded := by
    rw [show line.code.1 = line.op from rfl, show
      labelFolded Wire.toNat folded = _ from labelFolded_foldGate _ _ _]
    congr 1
    funext i
    have hi : i.val < line.code.2.length := by simp
    rw [List.getD_eq_getElem _ _ hi]
    simpa only [Line.code, List.getElem_ofFn, Function.comp_apply] using
      readWire_reprState p (line.wires i)
  unfold translateStep
  rw [hf]
  change (next.2.1.code, _) =
    (prior.2.1.code ++ (emitFolded (n + prior.2.1.code.length) (labelFolded Wire.toNat folded)).1,
      (reprState p).2 ++
        [(emitFolded (n + prior.2.1.code.length) (labelFolded Wire.toNat folded)).2])
  rw [Program.length_code]
  obtain ⟨hcode, hwire⟩ := attach_code prior.2.1 folded
  refine Prod.ext hcode ?_
  change (List.ofFn fun i : Fin (g + 1) =>
    ((compileProgram (p.gate line)).2.2 (.gate i)).map id Wire.toNat) =
    (reprState p).2 ++ [(emitFolded (n + prior.1) (labelFolded Wire.toNat folded)).2]
  rw [List.ofFn_succ', List.concat_eq_append, ← hwire]
  refine congrArg₂ List.append ?_ ?_
  · change List.ofFn _ = List.ofFn _
    congr 1
    funext i
    simp [compileProgram, Wire.lastCases]
    cases ((compileProgram p).2.2 (Wire.gate i)) <;> simp
  · simp [compileProgram, Wire.lastCases, prior, folded]

private theorem translationState_code {n g : ℕ} (p : Program Boolean.signature n g) :
    translationState n p.code = reprState p := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.code_gate, translationState, List.foldl_append]
    change translateStep n (translationState n p.code) line.code = _
    rw [ih, reprState_gate]

/-- The raw compiler re-encodes to exactly the same result as the typed compiler. -/
theorem translateCode_eq {n : ℕ} (C : Circuit Boolean.signature n 1) :
    translateCode (n, C.code) = (translate C).map id (fun D => (n, D.code)) := by
  change finishTranslation n (translationState n C.program.code) (C.code.2.getD 0 0) = _
  rw [translationState_code]
  have ho : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    rw [Circuit.code, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [ho, finishTranslation, readWire_reprState, translate]
  cases h : (compileProgram C.program).2.2 (C.outputs 0) <;>
    simp [Circuit.code, List.ofFn_succ, reprState, h]

end LevelledHE.Lib.MainAlt

end
