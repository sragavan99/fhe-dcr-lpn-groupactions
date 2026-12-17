module

public import LevelledHE.Lib.SEInfraAlt.EvalInputLength
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Foundations.Data.List.Range

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev SchemeGateCode := SE.SchemeGate × List ℕ
abbrev encSchemeGateCode : SchemeGateCode ↪ List Bool := Circuit.encGate SE.encSchemeGate
abbrev encSchemeCode : List SchemeGateCode × List ℕ ↪ List Bool := Circuit.encCode SE.encSchemeGate

theorem schemeCode_polyTime :
    ComputableInPolyTime (fun c : SEEvalCircuit => (c.1, c.2.code)) SE.encSchemeCircuit
      (encProd encUnary encSchemeCode) :=
  of_eq fun _ => rfl

theorem schemeOutput_polyTime :
    ComputableInPolyTime (fun c : SEEvalCircuit => (SE.outWire c.2).toNat)
      SE.encSchemeCircuit encNat := by
  refine (listGetDWithInput schemeCode_polyTime.snd'.snd' (const 0) 0).of_enc_eq fun c => ?_
  simp [Circuit.code, SE.outWire]

theorem schemeWireCount_polyTime :
    ComputableInPolyTime (fun c : SEEvalCircuit => c.1 + c.2.size)
      SE.encSchemeCircuit encUnary := by
  refine (unary_add' schemeCode_polyTime.fst'
    (length_list' schemeCode_polyTime.snd'.fst')).of_enc_eq fun c => ?_
  change encUnary (c.1 + c.2.size) = encUnary (c.1 + c.2.code.1.length)
  rw [Circuit.length_code_fst]

/-- The wire numbering used for the encoded state agrees with the frozen traversal order. -/
theorem schemeWireList_toNat {m : ℕ} (c : SE.SchemeCircuit m) :
    (SE.wireList c).map Wire.toNat = List.range (m + c.size) := by
  apply List.ext_getElem
  · simp [SE.wireList]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    change (((List.finRange m).map Wire.input ++ (List.finRange c.size).map Wire.gate)[i]'(by simpa using hi₂) :
      Wire m c.size).toNat = i
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa using hi)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp [Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem schemeWireList_idxOf {m : ℕ} (c : SE.SchemeCircuit m) (w : Wire m c.size) :
    (SE.wireList c).idxOf w = w.toNat := by
  rw [← List.idxOf_map_of_injective (f := Wire.toNat) Wire.toNat_injective,
    schemeWireList_toNat, List.idxOf_range_of_lt w.toNat_lt]

def schemeCost : SE.SchemeGate → ℕ
  | .const _ => 0
  | .nand | .ident => 1

abbrev schemeDepthCode (n : ℕ) (gs : List SchemeGateCode) : List ℕ :=
  evalCode (depthInterpretation (σ := SE.schemeSignature) schemeCost) 0 (List.replicate n 0) gs

instance : Finite SE.SchemeGate := by
  let f : SE.SchemeGate → Bool × Bool
    | .nand => (false, false)
    | .ident => (false, true)
    | .const b => (true, b)
  apply Finite.of_injective f
  intro x y h
  cases x <;> cases y <;> simp_all [f]

private def depthAt (ds : List ℕ) (ws : List ℕ) (i : ℕ) : ℕ :=
  ws[i]?.elim 0 (ds.getD · 0)

private theorem depthStep_polyTime :
    ComputableInPolyTime (evalCodeStep (depthInterpretation
      (σ := SE.schemeSignature) schemeCost) 0)
      (encProd (encList encUnary) encSchemeGateCode) (encList encUnary) := by
  let e := encProd (encList encUnary) encSchemeGateCode
  have h := id' (encIn := e)
  have hget (i : ℕ) : ComputableInPolyTime (fun a : List ℕ × SchemeGateCode => depthAt a.1 a.2.2 i)
      e encUnary := by
    unfold depthAt
    exact optionElimWithInput (getElem? h.snd'.snd' (const i)) (const 0)
      (listGetD_binary 0 (fst e encNat).fst' (snd e encNat))

  have hOp : ComputableInPolyTime
      (fun a : List ℕ × SchemeGateCode => match a.2.1 with
        | .nand => max (depthAt a.1 a.2.2 0) (depthAt a.1 a.2.2 1) + 1
        | .ident => depthAt a.1 a.2.2 0 + 1
        | .const _ => 0)
      e encUnary := by
    refine finite_cases (output := encUnary) (tagEncoding := SE.encSchemeGate)
      (branch := fun (g : SE.SchemeGate) (a : List ℕ × SchemeGateCode) => match g with
        | .nand => max (depthAt a.1 a.2.2 0) (depthAt a.1 a.2.2 1) + 1
        | .ident => depthAt a.1 a.2.2 0 + 1
        | .const _ => 0) h.snd'.fst' ?_
    intro op
    cases op
    · exact unary_add' (unary_max' (hget 0) (hget 1)) (const 1)
    · exact unary_add' (hget 0) (const 1)
    · exact const 0
  refine (listAppend' h.fst' (cons' hOp (const []))).of_enc_eq fun a => ?_
  obtain ⟨ds, op, ws⟩ := a
  cases op <;>
    simp [evalCodeStep, depthInterpretation, Fin.foldl_succ, SE.schemeSignature, schemeCost, depthAt]

private theorem depthCode_bound (n : ℕ) (gs : List SchemeGateCode) :
    ∀ d ∈ schemeDepthCode n gs, d ≤ gs.length := by
  induction gs using List.reverseRecOn with
  | nil =>
    change ∀ d ∈ List.replicate n 0, d ≤ 0
    simp
  | append_singleton gs g ih =>
    intro d hd
    change d ∈ evalCode (depthInterpretation (σ := SE.schemeSignature) schemeCost) 0 (List.replicate n 0) (gs ++ [g]) at hd
    rw [evalCode_append_singleton, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (ih _ hd).trans (by simp)
    · obtain ⟨op, ws⟩ := g
      have hb (i : ℕ) : depthAt (schemeDepthCode n gs) ws i ≤ gs.length := by
        unfold depthAt
        rcases ws[i]? with _ | w
        · exact Nat.zero_le _
        · change (schemeDepthCode n gs).getD w 0 ≤ _
          by_cases hw : w < (schemeDepthCode n gs).length
          · rw [List.getD_eq_getElem _ _ hw]
            exact ih _ (List.getElem_mem hw)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hw)]
            exact Nat.zero_le _
      cases op <;> simp only [depthInterpretation, schemeCost, SE.schemeSignature, Fin.foldl_succ,
        Fin.foldl_zero, Fin.val_zero, Fin.val_succ, Nat.zero_max, Nat.add_zero,
        List.length_append, List.length_singleton]
      · exact Nat.add_le_add_right (max_le (hb 0) (hb 1)) _
      · exact Nat.add_le_add_right (hb 0) _
      · exact Nat.zero_le _

/-- The weighted depth scan follows the frontier raw-depth certificate with the
SE interpretation, in which a constant gate has depth zero. -/
theorem schemeDepthCode_polyTime :
    ComputableInPolyTime (fun a : ℕ × List SchemeGateCode => schemeDepthCode a.1 a.2)
      (encProd encUnary (encList encSchemeGateCode)) (encList encUnary) := by
  let e := encProd encUnary (encList encSchemeGateCode)
  have h := id' (encIn := e)
  refine foldl' (step := fun ds g => evalCodeStep (depthInterpretation (σ := SE.schemeSignature) schemeCost) 0 (ds, g)) h.snd' (replicate h.fst' (const 0)) depthStep_polyTime
    (B := fun a => (a.1 + a.2.length) * (2 * a.2.length + 1)) (by growth_poly) ?_
  intro a i hi
  change (encList encUnary (schemeDepthCode a.1 (a.2.take i))).length ≤ _
  exact length_encList_unary_le
    (by rw [length_evalCode, List.length_replicate]
        exact Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)
    (fun d hd => (depthCode_bound _ _ d hd).trans ((List.length_take_le _ _).trans hi))

theorem schemeDepthCode_getD {m : ℕ} (c : SE.SchemeCircuit m) (w : Wire m c.size) :
    (schemeDepthCode m c.code.1).getD w.toNat 0 = SE.layerOf c w := by
  let one : SE.SchemeCircuit m := ⟨c.program, fun _ => w⟩
  have h := one.eval_eq_getD (depthInterpretation schemeCost) 0 (fun _ => 0) 0
  rw [List.ofFn_const] at h
  change SE.layerOf c w = (schemeDepthCode m c.code.1).getD w.toNat 0 at h
  exact h.symm

theorem schemeDepth_polyTime :
    ComputableInPolyTime (fun c : SEEvalCircuit => SE.schemeDepth c.2)
      SE.encSchemeCircuit encUnary := by
  have hd := schemeDepthCode_polyTime.comp (schemeCode_polyTime.fst'.prod schemeCode_polyTime.snd'.fst')
  refine (listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 hd schemeOutput_polyTime).of_enc_eq fun c => ?_
  exact congrArg encUnary (schemeDepthCode_getD c.2 (SE.outWire c.2)).symm

end LevelledHE.Lib.SEInfraAlt

end
