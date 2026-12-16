module

public import LevelledHE.Lib.FHE.ClosedCircuit
public import LevelledHE.Lib.MainAlt.TranslateTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-! The constant wires extend the compiled circuit's input block by two positions.
The numerical gate references therefore increase by two. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- A NAND gate list with its actual input arity and its designated outputs. -/
abbrev NandCode := ℕ × (List MainAlt.NandGateCode × List ℕ)

abbrev encNandCode : NandCode ↪ List Bool :=
  encProd encUnary (encProd (encList MainAlt.encNandGateCode) (encList encNat))

private def addConstantInputs (n i : ℕ) : ℕ :=
  if i < n then i else i + 2

private theorem wire_mapInputs_toNat {n k : ℕ} (w : Wire n k) :
    (w.mapInputs (Fin.castAdd 2)).toNat = addConstantInputs n w.toNat := by
  cases w with
  | input i => simp [Wire.toNat, addConstantInputs, Wire.mapInputs_input, i.isLt]
  | gate i =>
    change n + 2 + i.val = if n + i.val < n then n + i.val else n + i.val + 2
    rw [ite_eq_right (by omega)]
    omega

private def addConstantGateCode (n : ℕ) (g : MainAlt.NandGateCode) : MainAlt.NandGateCode :=
  (g.1, g.2.map (addConstantInputs n))

private theorem line_code_mapInputs {n k : ℕ} (l : Line nandSignature n k) :
    (l.mapInputs (Fin.castAdd 2)).code = addConstantGateCode n l.code := by
  simp only [Line.code, Line.mapInputs_op, addConstantGateCode, List.map_ofFn,
    Line.mapInputs_wires, Function.comp_apply, wire_mapInputs_toNat]
  rfl

private theorem program_code_mapInputs {n k : ℕ} (p : Program nandSignature n k) :
    (p.mapInputs (Fin.castAdd 2)).code = p.code.map (addConstantGateCode n) := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    simp only [Program.mapInputs_gate, Program.code_gate, List.map_append, List.map_singleton,
      ih, line_code_mapInputs]

private theorem circuit_code_mapInputs {n : ℕ} (C : Circuit nandSignature n 1) :
    (C.mapInputs (Fin.castAdd 2)).code =
      (C.code.1.map (addConstantGateCode n), C.code.2.map (addConstantInputs n)) := by
  simp only [Circuit.code, Circuit.mapInputs, program_code_mapInputs, List.map_ofFn,
    Function.comp_apply, wire_mapInputs_toNat]
  rfl

private theorem addConstantInputs_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => addConstantInputs p.1 p.2)
      (encProd encUnary encNat) encNat := by
  have hn := unary_to_binary.comp (fst encUnary encNat)
  have hi := snd encUnary encNat
  simpa only [addConstantInputs, Function.comp_apply, decide_eq_true_eq] using
    ComputableInPolyTime.ite (binary_lt' hi hn) hi (binary_add' hi (.const 2))

private theorem addConstantGateCode_polyTime :
    ComputableInPolyTime (fun p : ℕ × MainAlt.NandGateCode => addConstantGateCode p.1 p.2)
      (encProd encUnary MainAlt.encNandGateCode) MainAlt.encNandGateCode := by
  let ei := encProd encUnary MainAlt.encNandGateCode
  have hcode := snd encUnary MainAlt.encNandGateCode
  have hn := fst encUnary MainAlt.encNandGateCode
  have hm : ComputableInPolyTime (fun p : (ℕ × MainAlt.NandGateCode) × ℕ =>
      addConstantInputs p.1.1 p.2) (encProd ei encNat) encNat :=
    addConstantInputs_polyTime.comp ((hn.comp (fst ei encNat)).prod (snd ei encNat))
  exact hcode.fst'.prod (mapWithInput hcode.snd' hm)

private def addConstantCode (p : NandCode) : NandCode :=
  (p.1 + 2, p.2.1.map (addConstantGateCode p.1), p.2.2.map (addConstantInputs p.1))

private theorem addConstantCode_polyTime :
    ComputableInPolyTime addConstantCode encNandCode encNandCode := by
  let ei := encNandCode
  have h := id' (encIn := ei)
  have hgate : ComputableInPolyTime (fun x : NandCode × MainAlt.NandGateCode =>
      addConstantGateCode x.1.1 x.2) (encProd ei MainAlt.encNandGateCode) MainAlt.encNandGateCode :=
    addConstantGateCode_polyTime.comp
      ((h.fst'.comp (fst ei MainAlt.encNandGateCode)).prod (snd ei MainAlt.encNandGateCode))
  have hwire : ComputableInPolyTime (fun x : NandCode × ℕ =>
      addConstantInputs x.1.1 x.2) (encProd ei encNat) encNat :=
    addConstantInputs_polyTime.comp ((h.fst'.comp (fst ei encNat)).prod (snd ei encNat))
  exact (unary_add' h.fst' (.const 2)).prod
    ((mapWithInput h.snd'.fst' hgate).prod (mapWithInput h.snd'.snd' hwire))

private def constantCode (n : ℕ) (b : Bool) : NandCode :=
  (n + 2, [], [n + if b then 1 else 0])

private theorem constantCode_polyTime :
    ComputableInPolyTime (fun a : ℕ × Bool => constantCode a.1 a.2)
      (encProd encUnary encBool) encNandCode := by
  have hn := fst encUnary encBool
  have hb := snd encUnary encBool
  have hbit : ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then 1 else 0)
      (encProd encUnary encBool) encNat := ComputableInPolyTime.ite hb (const 1) (const 0)
  have hw := binary_add' (unary_to_binary.comp hn) hbit
  exact (unary_add' hn (const 2)).prod ((const []).prod (cons' hw (const [])))

/-- A uniform polynomial-time machine computes the exact closed NAND circuit used by Eval. -/
theorem closedCircuit_polyTime :
    ComputableInPolyTime (fun C : Σ m, Circuit Boolean.signature m 1 =>
      (⟨C.1 + 2, closedCircuit C.2⟩ : Σ m, Circuit nandSignature m 1))
      (Boolean.encCircuit 1) encNandCircuit := by
  let encIn := Boolean.encCircuit 1
  let f : (Σ m, Circuit Boolean.signature m 1) → Bool ⊕ NandCode := fun C =>
    (Main.translate C.2).map id (fun D => (C.1, D.code))
  have hf : ComputableInPolyTime f encIn (encSum encBool encNandCode) := by
    refine MainAlt.computableInPolyTime_translate.of_enc_eq ?_
    intro C
    dsimp only [f]
    cases Main.translate C.2 <;> rfl
  have hcode : ComputableInPolyTime
      (fun C : Σ m, Circuit Boolean.signature m 1 => (C.1, C.2.code))
      encIn (encProd encUnary (Boolean.encCode)) := of_eq fun _ => rfl
  have hn := (fst encUnary Boolean.encCode).comp hcode
  have hleft : ComputableInPolyTime
      (fun p : (Σ m, Circuit Boolean.signature m 1) × Bool => constantCode p.1.1 p.2)
      (encProd encIn encBool) encNandCode :=
    constantCode_polyTime.comp ((hn.comp (fst encIn encBool)).prod (snd encIn encBool))
  have hright := addConstantCode_polyTime.comp (snd encIn encNandCode)
  refine (sumElimWithInput (left := fun (C : Σ m, Circuit Boolean.signature m 1) b => constantCode C.1 b)
    (right := fun _ c => addConstantCode c) hf hleft hright).of_enc_eq ?_
  intro C
  change encNandCode (C.1 + 2, (closedCircuit C.2).code) = _
  unfold f closedCircuit
  rcases Main.translate C.2 with b | D
  · simp only [Sum.map_inl, id_eq, Sum.elim_inl, constantCode, Circuit.code_wiring,
      List.ofFn_succ, List.ofFn_zero, Fin.val_natAdd]
    cases b <;> rfl
  · simp only [Sum.map_inr, Sum.elim_inr, addConstantCode, circuit_code_mapInputs]

end LevelledHE.Lib.FHE

end
