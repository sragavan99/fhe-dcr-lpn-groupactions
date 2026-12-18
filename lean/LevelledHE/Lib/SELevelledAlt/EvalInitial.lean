module

public import LevelledHE.Lib.SEInfraAlt.EvalCone
public import LevelledHE.Lib.SECircuitAlt.EvalWords
import LevelledHE.Lib.Arith.Encoding
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open SEInfraAlt (SEEvalCircuit SchemeGateCode schemeCode_polyTime schemeOutput_polyTime
  schemeWireCount_polyTime schemeWireList_toNat schemeCone schemeCone_polyTime schemeCone_mem
  defaultSchemeGate readParamsT_unary)

/-- A constant bundle uses the binary modular encryption machine with randomizer zero.
At modulus zero the plaintext exponent is also zero, so its total convention agrees. -/
theorem constantPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × Bool => SE.constantPair a.1 a.2)
      (encProd encNat encBool) SE.encSEPair := by
  have hn := fst encNat encBool
  have hb := snd encNat encBool
  have hμ := hb.ite (binary_div' hn (const 2)) (const 0)
  refine (SECircuit.encryptPairNat_polyTime.comp
    ((hn.prod ((const 1).prod (const 1))).prod (hμ.prod (const 0)))).of_enc_eq ?_
  rintro ⟨N, b⟩
  by_cases hN : N = 0
  · subst N
    cases b <;> rfl
  · cases b <;>
      simp only [Function.comp_apply, Bool.false_eq_true, ite_false, ite_true,
        SECircuit.encryptPairNat_eq hN, SE.constantPair, Bool.toNat_false, Bool.toNat_true,
        Nat.mul_zero, Nat.mul_one]

abbrev EvalInitialInput := ℕ × ℕ × SEEvalCircuit × List (List Bool)

abbrev encEvalInitialInput : EvalInitialInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd SE.encSchemeCircuit (encList encBits)))

private abbrev WithCone := EvalInitialInput × List ℕ
private abbrev encWithCone : WithCone ↪ List Bool := encProd encEvalInitialInput (encList encNat)

private def initialBundleAt (a : EvalInitialInput) (cone : List ℕ) (i : ℕ) : List SE.Pair :=
  let (lam, N, C, cs) := a
  if i < C.1 then
    [SE.readInputPair (SE.params lam).t N (cs.getD i [])]
  else if cone.contains i then
    match (C.2.code.1.getD (i - C.1) defaultSchemeGate).1 with
    | .const b => [SE.constantPair N b]
    | .nand | .ident => []
  else []

private theorem initialBundleAt_polyTime :
    ComputableInPolyTime (fun a : WithCone × ℕ => initialBundleAt a.1.1 a.1.2 a.2)
      (encProd encWithCone encUnary) (encList SE.encSEPair) := by
  let e := encProd encWithCone encUnary
  let out := encList SE.encSEPair
  have h := id' (encIn := e)
  have ha := h.fst'.fst'
  have hlam := ha.fst'
  have hN := ha.snd'.fst'
  have hC := ha.snd'.snd'.fst'
  have hwords := ha.snd'.snd'.snd'
  have hnodes := schemeCode_polyTime.comp hC
  have hcount := hnodes.fst'
  have hwire := h.snd'
  have hlt := Arith.unary_lt' hwire hcount
  have hcone := contains h.fst'.snd' (unary_to_binary.comp hwire)
  have hword := listGetDWithInput hwords hwire []
  have hread := SECircuitAlt.readInputPair_polyTime.comp ((readParamsT_unary.comp hlam).prod (hN.prod hword))
  have hinput := cons' hread (const (encOut := out) [])
  have hgate := (listGetDWithInput hnodes.snd'.fst' (unary_sub' hwire hcount) defaultSchemeGate).fst'
  have hconstant : ComputableInPolyTime (fun a : WithCone × ℕ =>
      match ((a.1.1.2.2.1.2.code.1).getD (a.2 - a.1.1.2.2.1.1) defaultSchemeGate).1 with
      | .const b => [SE.constantPair a.1.1.2.1 b]
      | .nand | .ident => []) e out := by
    refine finite_cases (output := out) (tagEncoding := SE.encSchemeGate)
      (branch := fun g a => match g with
      | .const b => [SE.constantPair a.1.1.2.1 b]
      | .nand | .ident => []) hgate ?_
    intro g
    cases g with
    | nand | ident => exact const []
    | const b => exact cons' (constantPair_polyTime.comp (hN.prod (const b))) (const [])
  exact (hlt.ite hinput (hcone.ite hconstant (const []))).of_enc_eq fun a => by
    simp only [initialBundleAt, Function.comp_apply, decide_eq_true_eq]

private theorem initialBundleAt_eq (a : EvalInitialInput) (w : Wire a.2.2.1.1 a.2.2.1.2.size) :
    initialBundleAt a (schemeCone (a.2.2.1.1, a.2.2.1.2.code.1) (SE.outWire a.2.2.1.2).toNat) w.toNat =
      SE.initialBundles (SE.params a.1) a.2.1 a.2.2.1.2 a.2.2.2 w := by
  rcases a with ⟨lam, N, ⟨m, C⟩, cs⟩
  cases w with
  | input i =>
    have hi : (Wire.input i : Wire m C.size).toNat = i.val := rfl
    simp only [initialBundleAt, SE.initialBundles, hi, i.isLt, ite_true]
  | gate g =>
    have hcone : (schemeCone (m, C.code.1) (SE.outWire C).toNat).contains (m + g.val) =
        decide (Wire.gate g ∈ SE.keptWires C) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, decide_eq_true_eq]
      exact schemeCone_mem C (.gate g)
    have hg := congrArg Prod.fst (C.program.getD_code g defaultSchemeGate)
    change (C.code.1.getD g defaultSchemeGate).1 = (C.program.lines g).op at hg
    have hw : (Wire.gate g : Wire m C.size).toNat = m + g.val := rfl
    have hlt : ¬ m + g.val < m := by omega
    simp only [initialBundleAt, SE.initialBundles, hw, hlt, ite_false, hcone,
      decide_eq_true_eq, Nat.add_sub_cancel_left, hg]
    rfl

/-- Scan all original wires in the evaluator's order. Input bundles use the
existing pair reader, and only kept constant gates contribute a gate bundle. -/
theorem initialBundles_polyTime :
    ComputableInPolyTime (fun a : EvalInitialInput =>
      (SE.wireList a.2.2.1.2).map (SE.initialBundles (SE.params a.1) a.2.1 a.2.2.1.2 a.2.2.2))
      encEvalInitialInput SE.encPairLists := by
  have hC := (id' (encIn := encEvalInitialInput)).snd'.snd'.fst'
  have hcode := schemeCode_polyTime.comp hC
  have hcone := schemeCone_polyTime.comp
    ((hcode.fst'.prod hcode.snd'.fst').prod (schemeOutput_polyTime.comp hC))
  have hsize := (schemeWireCount_polyTime.comp hC).comp (fst encEvalInitialInput (encList encNat))
  have hmap := mapWithInput (f := fun a i => initialBundleAt a.1 a.2 i) (range.comp hsize)
    initialBundleAt_polyTime
  refine (hmap.comp (id'.prod hcone)).of_enc_eq fun a => congrArg SE.encPairLists ?_
  simp only [Function.comp_apply]
  rw [← schemeWireList_toNat, List.map_map]
  exact List.map_congr_left (fun w _ => (initialBundleAt_eq a w).symm)

end LevelledHE.Lib.SELevelledAlt

end
