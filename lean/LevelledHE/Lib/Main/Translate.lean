module

public import LevelledHE.Defs.AppCircuit
public import Cslib.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition

/-! Constant folding and depth-preserving NAND compilation for the D6 wrapper. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Circuits
variable {W : Type} {A : Type*} {n g : ℕ}

/-- With constants folded, a gate either returns a constant or one of four operations on wires. -/
inductive FoldedGate (W : Type) where
  | constant (b : Bool)
  | wire (w : W)
  | neg (w : W)
  | conj (u v : W)
  | disj (u v : W)

def FoldedGate.ofWire : Bool ⊕ W → FoldedGate W
  | .inl b => .constant b
  | .inr w => .wire w

def FoldedGate.not : Bool ⊕ W → FoldedGate W
  | .inl b => .constant (!b)
  | .inr w => .neg w

def FoldedGate.and : Bool ⊕ W → Bool ⊕ W → FoldedGate W
  | .inl false, _ | _, .inl false => .constant false
  | .inl true, y => .ofWire y
  | x, .inl true => .ofWire x
  | .inr u, .inr v => .conj u v

def FoldedGate.or : Bool ⊕ W → Bool ⊕ W → FoldedGate W
  | .inl true, _ | _, .inl true => .constant true
  | .inl false, y => .ofWire y
  | x, .inl false => .ofWire x
  | .inr u, .inr v => .disj u v

def foldGate (op : Boolean.Op) (ws : Fin (Boolean.signature.Arity op) → Bool ⊕ W) :
    FoldedGate W :=
  match op with
  | .const b => .constant b
  | .not => .not (ws 0)
  | .and => .and (ws 0) (ws 1)
  | .or => .or (ws 0) (ws 1)

def FoldedGate.eval (f : W → Bool) : FoldedGate W → Bool
  | .constant b => b
  | .wire w => f w
  | .neg w => !(f w)
  | .conj u v => f u && f v
  | .disj u v => f u || f v

private theorem foldGate_eval (op : Boolean.Op) (ws : Fin (Boolean.signature.Arity op) → Bool ⊕ W)
    (f : W → Bool) : (foldGate op ws).eval f = Boolean.interpretation op (Sum.elim id f ∘ ws) := by
  cases op with
  | const b => rfl
  | not => cases h : ws 0 <;> simp [foldGate, FoldedGate.not, FoldedGate.eval,
      Boolean.interpretation, Function.comp_apply, h]
  | and =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.and, FoldedGate.ofWire, FoldedGate.eval,
        Boolean.interpretation, Function.comp_apply, h₀, h₁]
  | or =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.or, FoldedGate.ofWire, FoldedGate.eval,
        Boolean.interpretation, Function.comp_apply, h₀, h₁]

def nandLine (u v : Wire n g) : Line nandSignature n g :=
  ⟨.nand, fun i => if i = 0 then u else v⟩

def nandNot : Circuit nandSignature 1 1 :=
  ⟨.gate .empty (nandLine (.input 0) (.input 0)), fun _ => .gate 0⟩

def nandAnd : Circuit nandSignature 2 1 :=
  ⟨.gate (.gate .empty (nandLine (.input 0) (.input 1))) (nandLine (.gate (Fin.last 0)) (.gate (Fin.last 0))),
    fun _ => .gate 1⟩

def nandOr : Circuit nandSignature 2 1 :=
  ⟨.gate (.gate (.gate .empty (nandLine (.input 0) (.input 0))) (nandLine (.input 1) (.input 1)))
      (nandLine ((Wire.gate (Fin.last 0)).castSucc) (.gate (Fin.last 1))), fun _ => .gate 2⟩

structure Gadget (W : Type) where
  inputs : ℕ
  circuit : Circuit nandSignature inputs 1
  feed : Fin inputs → W

def FoldedGate.gadget : FoldedGate W → Bool ⊕ Gadget W
  | .constant b => .inl b
  | .wire w => .inr ⟨1, Circuit.wiring nandSignature id, fun _ => w⟩
  | .neg w => .inr ⟨1, nandNot, fun _ => w⟩
  | .conj u v => .inr ⟨2, nandAnd, fun i => if i = 0 then u else v⟩
  | .disj u v => .inr ⟨2, nandOr, fun i => if i = 0 then u else v⟩

private theorem trace_nand_gate (p : Program nandSignature n g) (x : Fin n → Bool)
    (u v : Wire n g) :
    (p.gate (nandLine u v)).trace nandInterpretation x (.gate (Fin.last g)) =
      !(p.trace nandInterpretation x u && p.trace nandInterpretation x v) := by
  change (p.gate (nandLine u v)).eval _ x (Fin.last g) = _
  rw [Program.eval_gate_last]
  rfl

private theorem depth_nand_gate (p : Program nandSignature n g) (x : Fin n → ℕ)
    (u v : Wire n g) :
    (p.gate (nandLine u v)).trace (depthInterpretation fun _ => 1) x (.gate (Fin.last g)) =
      max (p.trace (depthInterpretation fun _ => 1) x u)
        (p.trace (depthInterpretation fun _ => 1) x v) + 1 := by
  change (p.gate (nandLine u v)).eval _ x (Fin.last g) = _
  rw [Program.eval_gate_last]
  rfl

private theorem FoldedGate.gadget_eval (op : FoldedGate W) (f : W → Bool) :
    Sum.elim id (fun G => G.circuit.eval nandInterpretation (f ∘ G.feed) 0) op.gadget =
      op.eval f := by
  cases op with
  | constant | wire => rfl
  | neg w =>
    change (nandNot.program.trace nandInterpretation (fun _ => f w) (.gate (Fin.last 0))) = _
    dsimp only [nandNot]
    rw [trace_nand_gate]
    simp [FoldedGate.eval]
  | conj u v =>
    change nandAnd.program.trace nandInterpretation _ (.gate (Fin.last 1)) = _
    dsimp only [nandAnd]
    rw [trace_nand_gate, trace_nand_gate]
    change (!(!(f u && f v) && !(f u && f v))) = (f u && f v)
    cases f u <;> cases f v <;> rfl
  | disj u v =>
    change nandOr.program.trace nandInterpretation _ (.gate (Fin.last 2)) = _
    dsimp only [nandOr]
    rw [trace_nand_gate]
    rw [Program.trace_gate_castSucc, trace_nand_gate, trace_nand_gate]
    change (!(!(f u && f u) && !(f v && f v))) = (f u || f v)
    cases f u <;> cases f v <;> rfl

private theorem gadget_depth_le (op : FoldedGate W) (d : W → ℕ) (D : ℕ)
    (h : ∀ G, op.gadget = .inr G → ∀ i, d (G.feed i) ≤ D) :
    Sum.elim (fun _ => 0) (fun G => G.circuit.program.trace (depthInterpretation fun _ => 1)
      (d ∘ G.feed) (G.circuit.outputs 0)) op.gadget ≤ D + 2 := by
  cases op with
  | constant => simp [FoldedGate.gadget]
  | wire w =>
    have hw : d w ≤ D := h _ rfl (0 : Fin 1)
    change d w ≤ D + 2
    omega
  | neg w =>
    have hw : d w ≤ D := h _ rfl (0 : Fin 1)
    change nandNot.program.trace _ _ (.gate (Fin.last 0)) ≤ D + 2
    dsimp only [nandNot]
    rw [depth_nand_gate]
    change max (d w) (d w) + 1 ≤ D + 2
    omega
  | conj u v =>
    have hu : d u ≤ D := h _ rfl (0 : Fin 2)
    have hv : d v ≤ D := h _ rfl (1 : Fin 2)
    change nandAnd.program.trace _ _ (.gate (Fin.last 1)) ≤ D + 2
    dsimp only [nandAnd]
    rw [depth_nand_gate, depth_nand_gate]
    change max (max (d u) (d v) + 1) (max (d u) (d v) + 1) + 1 ≤ D + 2
    omega
  | disj u v =>
    have hu : d u ≤ D := h _ rfl (0 : Fin 2)
    have hv : d v ≤ D := h _ rfl (1 : Fin 2)
    change nandOr.program.trace _ _ (.gate (Fin.last 2)) ≤ D + 2
    dsimp only [nandOr]
    rw [depth_nand_gate]
    rw [Program.trace_gate_castSucc, depth_nand_gate, depth_nand_gate]
    change max (max (d u) (d u) + 1) (max (d v) (d v) + 1) + 1 ≤ D + 2
    omega

private theorem gadget_feed_mem (op : Boolean.Op)
    (ws : Fin (Boolean.signature.Arity op) → Bool ⊕ W) (G : Gadget W)
    (h : (foldGate op ws).gadget = .inr G) (i : Fin G.inputs) : ∃ j, ws j = .inr (G.feed i) := by
  cases op with
  | const b => simp [foldGate, FoldedGate.gadget] at h
  | not =>
    rcases h₀ : ws 0 with (b | w)
    · simp [foldGate, FoldedGate.not, FoldedGate.gadget, h₀] at h
    · simp only [foldGate, h₀, FoldedGate.not, FoldedGate.gadget, Sum.inr.injEq] at h
      subst G
      exact ⟨0, h₀⟩
  | and =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.and, FoldedGate.gadget, FoldedGate.ofWire, h₀, h₁] at h <;>
      subst G
    · exact ⟨1, h₁⟩
    · exact ⟨0, h₀⟩
    · by_cases hi : i = 0
      · exact ⟨0, by simpa [hi] using h₀⟩
      · exact ⟨1, by simpa [hi] using h₁⟩
  | or =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.or, FoldedGate.gadget, FoldedGate.ofWire, h₀, h₁] at h <;>
      subst G
    · exact ⟨1, h₁⟩
    · exact ⟨0, h₀⟩
    · by_cases hi : i = 0
      · exact ⟨0, by simpa [hi] using h₀⟩
      · exact ⟨1, by simpa [hi] using h₁⟩

def attach (p : Program nandSignature n g) (op : FoldedGate (Wire n g)) :
    Σ extra : ℕ, Program nandSignature n (g + extra) × (Bool ⊕ Wire n (g + extra)) :=
  match op.gadget with
  | .inl b => ⟨0, p, .inl b⟩
  | .inr G => ⟨G.circuit.size, p.append G.feed G.circuit.program,
      .inr (Program.appendedWire G.feed (G.circuit.outputs 0))⟩

private theorem attach_trace_old (p : Program nandSignature n g) (op : FoldedGate (Wire n g))
    (I : Interpretation nandSignature A) (x : Fin n → A) (w : Wire n g) :
    (attach p op).2.1.trace I x (w.castAdd (attach p op).1) = p.trace I x w := by
  unfold attach
  split
  · cases w <;> rfl
  · exact Program.trace_append_castAdd _ _ _ _ _ _

private theorem attach_trace (p : Program nandSignature n g) (op : FoldedGate (Wire n g))
    (I : Interpretation nandSignature A) (x : Fin n → A) (constant : Bool → A) :
    Sum.elim constant ((attach p op).2.1.trace I x) (attach p op).2.2 =
      Sum.elim constant (fun G => G.circuit.eval I (p.trace I x ∘ G.feed) 0) op.gadget := by
  unfold attach
  cases op.gadget
  · rfl
  · exact Program.trace_append_appendedWire _ _ _ _ _ _

def compileProgram {g : ℕ} (p : Program Boolean.signature n g) :
    Σ k : ℕ, Program nandSignature n k × (Wire n g → Bool ⊕ Wire n k) :=
  match p with
  | .empty => ⟨0, .empty, Sum.inr⟩
  | .gate q line =>
    let prior := compileProgram q
    let next := attach prior.2.1 (foldGate line.op (prior.2.2 ∘ line.wires))
    ⟨prior.1 + next.1, next.2.1, Wire.lastCases next.2.2
      (Sum.map id (Wire.castAdd next.1) ∘ prior.2.2)⟩

private theorem lastCases_last {g n : ℕ} {A : Type} (last : A) (prior : Wire n g → A) :
    Wire.lastCases last prior (.gate (Fin.last g)) = last := by
  simp [Wire.lastCases]

private theorem lastCases_castSucc {g n : ℕ} {A : Type} (last : A) (prior : Wire n g → A)
    (w : Wire n g) : Wire.lastCases last prior w.castSucc = prior w := by
  cases w <;> simp [Wire.lastCases]

private theorem trace_gate_last (q : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (x : Fin n → Bool) :
    (q.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation line.op (q.trace Boolean.interpretation x ∘ line.wires) :=
  (Program.eval_gate_last q line Boolean.interpretation x (gateCount := g))

private theorem compileProgram_eval (p : Program Boolean.signature n g) (x : Fin n → Bool)
    (w : Wire n g) :
    Sum.elim id ((compileProgram p).2.1.trace nandInterpretation x) ((compileProgram p).2.2 w) =
      p.trace Boolean.interpretation x w := by
  induction p with
  | empty => cases w with
    | input => rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    let prior := compileProgram q
    let folded := foldGate line.op (prior.2.2 ∘ line.wires)
    let next := attach prior.2.1 folded
    change Sum.elim id (next.2.1.trace nandInterpretation x)
      (Wire.lastCases next.2.2 (Sum.map id (Wire.castAdd next.1) ∘ prior.2.2) w) = _
    refine Wire.lastCases ?_ (fun v => ?_) w
    · rw [lastCases_last, attach_trace, FoldedGate.gadget_eval, trace_gate_last]
      dsimp only [folded]
      rw [foldGate_eval]
      congr 1
      funext i
      exact ih (line.wires i)
    · rw [lastCases_castSucc, Program.trace_gate_castSucc, ← ih v]
      change Sum.elim id _ (Sum.map id _ (prior.2.2 v)) = Sum.elim id _ (prior.2.2 v)
      cases prior.2.2 v with
      | inl => rfl
      | inr w => exact attach_trace_old _ _ _ _ w

private theorem wireDepths_eq_trace (p : Program nandSignature n g) (w : Wire n g) :
    p.wireDepths w = p.trace (depthInterpretation fun _ => 1) (fun _ => 0) w := by
  cases w <;> rfl

private theorem compileProgram_depth (p : Program Boolean.signature n g) (w : Wire n g) :
    Sum.elim (fun _ => 0) (compileProgram p).2.1.wireDepths ((compileProgram p).2.2 w) ≤
      2 * p.wireDepths w := by
  induction p with
  | empty => cases w with
    | input => exact le_rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    let prior := compileProgram q
    let folded := foldGate line.op (prior.2.2 ∘ line.wires)
    let next := attach prior.2.1 folded
    change Sum.elim (fun _ => 0) next.2.1.wireDepths
      (Wire.lastCases next.2.2 (Sum.map id (Wire.castAdd next.1) ∘ prior.2.2) w) ≤ _
    refine Wire.lastCases ?_ (fun v => ?_) w
    · rw [lastCases_last]
      change Sum.elim (fun _ => 0) _ _ ≤ 2 * (q.gate line).depths (Fin.last _)
      rw [Program.depths_gate_last]
      let D := Fin.foldl (Boolean.signature.Arity line.op)
        (fun d i => max d (q.wireDepths (line.wires i))) 0
      change _ ≤ 2 * (D + 1)
      have harg := (line.depth_le_add_one_iff q.wireDepths (d := D)).mp le_rfl
      have hfeed (G : Gadget (Wire n prior.1)) (hG : folded.gadget = .inr G) (i : Fin G.inputs) :
          prior.2.1.wireDepths (G.feed i) ≤ 2 * D := by
        obtain ⟨j, hj⟩ := gadget_feed_mem line.op (prior.2.2 ∘ line.wires) G hG i
        have hi := ih (line.wires j)
        change prior.2.2 (line.wires j) = _ at hj
        rw [hj] at hi
        exact hi.trans (Nat.mul_le_mul_left 2 (harg j))
      have hG := gadget_depth_le folded prior.2.1.wireDepths (2 * D) hfeed
      have htrace := attach_trace prior.2.1 folded (depthInterpretation fun _ => 1)
        (fun _ => 0) (fun _ => 0)
      have hs {k : ℕ} (p : Program nandSignature n k) : p.wireDepths =
          p.trace (depthInterpretation fun _ => 1) (fun _ => 0) :=
        funext (wireDepths_eq_trace p)
      rw [hs, htrace]
      rw [← hs] at *
      simpa only [Circuit.eval, Function.comp_apply, Nat.mul_add, Nat.mul_one] using hG
    · rw [lastCases_castSucc, Program.wireDepths_gate_castSucc]
      have hi := ih v
      change Sum.elim (fun _ => 0) _ (Sum.map id _ (prior.2.2 v)) ≤ _
      change Sum.elim (fun _ => 0) prior.2.1.wireDepths (prior.2.2 v) ≤ _ at hi
      cases hv : prior.2.2 v with
      | inl => exact Nat.zero_le _
      | inr w =>
        rw [hv] at hi
        change next.2.1.wireDepths (w.castAdd next.1) ≤ _
        rw [wireDepths_eq_trace, attach_trace_old, ← wireDepths_eq_trace]
        exact hi

/-- Fold constants and compile the live output to a circuit over NAND, keeping its input indexing. -/
def translate (C : Circuit Boolean.signature n 1) : Bool ⊕ Circuit nandSignature n 1 :=
  let p := compileProgram C.program
  (p.2.2 (C.outputs 0)).map id (fun w => ⟨p.2.1, fun _ => w⟩)

/-- Translation preserves the designated output on every input, including when no inputs exist. -/
theorem translate_eval (C : Circuit Boolean.signature n 1) (x : Fin n → Bool) :
    Sum.elim id (fun D => D.eval nandInterpretation x 0) (translate C) =
      C.eval Boolean.interpretation x 0 := by
  have h := compileProgram_eval C.program x (C.outputs 0)
  dsimp only [translate]
  cases hw : (compileProgram C.program).2.2 (C.outputs 0) <;> rw [hw] at h <;> exact h

private theorem attach_size_le (p : Program nandSignature n g) (op : FoldedGate (Wire n g)) :
    (attach p op).1 ≤ 3 := by
  cases op <;> simp [attach, FoldedGate.gadget, nandNot, nandAnd, nandOr]

private theorem compileProgram_size (p : Program Boolean.signature n g) :
    (compileProgram p).1 ≤ 3 * g := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    change (compileProgram q).1 + (attach _ _).1 ≤ _
    have h := attach_size_le (compileProgram q).2.1
      (foldGate line.op ((compileProgram q).2.2 ∘ line.wires))
    omega

/-- Translation adds at most three gates per source gate. -/
theorem translate_size (C : Circuit Boolean.signature n 1) (D : Circuit nandSignature n 1)
    (h : translate C = .inr D) : D.size ≤ 3 * C.size := by
  dsimp only [translate] at h
  cases hw : (compileProgram C.program).2.2 (C.outputs 0) with
  | inl b => simp only [hw, Sum.map_inl, reduceCtorEq] at h
  | inr w =>
    simp only [hw, Sum.map_inr, Sum.inr.injEq] at h
    subst D
    exact compileProgram_size C.program

/-- A surviving NAND output has at most twice the designated output depth of the source. -/
theorem translate_depth (C : Circuit Boolean.signature n 1) (D : Circuit nandSignature n 1)
    (h : translate C = .inr D) : D.depth ≤ 2 * C.depth := by
  dsimp only [translate] at h
  have hd := compileProgram_depth C.program (C.outputs 0)
  cases hw : (compileProgram C.program).2.2 (C.outputs 0) with
  | inl b => simp only [hw, Sum.map_inl, reduceCtorEq] at h
  | inr w =>
    simp only [hw, Sum.map_inr, Sum.inr.injEq] at h
    subst D
    apply (Circuit.depth_le_iff _).mpr
    intro i
    change (compileProgram C.program).2.1.wireDepths w ≤ 2 * C.depth
    rw [hw] at hd
    exact hd.trans (Nat.mul_le_mul_left 2 (C.outputDepths_le_depth 0))

end LevelledHE.Lib.Main

end
