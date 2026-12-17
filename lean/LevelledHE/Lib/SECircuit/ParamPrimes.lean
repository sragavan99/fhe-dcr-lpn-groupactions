module

public import LevelledHE.Defs.SE.ParamMachines
public import LevelledHE.Lib.SEParams.Canonical
import LevelledHE.Lib.Arith.Encoding
import LevelledHE.Lib.EfficiencyAlt.ParametersRounding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private theorem prefixGo_eq_findIdx (B acc : ℕ) (l : List ℕ) :
    takeUntilProductExceeds.go B acc l =
      l.take ((List.range l.length).findIdx fun i => decide (B < acc * (l.take i).prod)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [takeUntilProductExceeds.go, List.length_cons, List.range_succ_eq_map,
      List.findIdx_cons, List.take_zero, List.prod_nil, mul_one, decide_eq_true_eq]
    split_ifs
    · rfl
    · rw [List.findIdx_map, List.take_succ_cons, ih]
      simp only [Function.comp_def, List.take_succ_cons, List.prod_cons, Nat.mul_assoc]
      rfl

/-- Search the prime-list prefixes using binary products, following Part I's
`unary_prefix_product` in `ParametersPrimes`. -/
private theorem prefixProduct_unary {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {xs : α → List ℕ} (hB : ComputableInPolyTime B enc encNat)
    (hx : ComputableInPolyTime xs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => takeUntilProductExceeds (B a) (xs a)) enc (encList encUnary) := by
  have hp := fst enc encUnary
  have hi := snd enc encUnary
  have hprod := binary_prod.comp (reencodeList (listTakeWithInput (hx.comp hp) hi) unary_to_binary)
  refine (listTakeWithInput hx (findIdxWithInput
    (pred := fun a i => decide (B a < ((xs a).take i).prod))
    (range.comp ((length_list encUnary).comp hx)) (binary_lt' (hB.comp hp) hprod))).of_enc_eq ?_
  intro a
  congr 1
  simpa only [takeUntilProductExceeds, one_mul, Function.comp_apply] using (prefixGo_eq_findIdx (B a) 1 (xs a))

/-- An arithmetic progression with unary start, count and fixed step. -/
theorem rangeStep_unary {α : Type} {enc : α ↪ List Bool} {start count : α → ℕ}
    (hs : ComputableInPolyTime start enc encUnary) (hn : ComputableInPolyTime count enc encUnary)
    (step : ℕ) :
    ComputableInPolyTime (fun a => List.range' (start a) (count a) step) enc (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + step * p.2)
      (encProd encUnary encUnary) encUnary :=
    unary_add' (fst _ _) (unary_mul' (const step) (snd _ _))
  refine (mapWith h hs (range.comp hn)).of_enc_eq fun a => congrArg (encList encUnary) ?_
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The integer ceiling square root used by the short-exponent parameters. -/
theorem ceilSqrt_unary : ComputableInPolyTime G.ceilSqrt encUnary encUnary := by
  have hlt := Arith.unary_lt' (unary_mul' unary_sqrt unary_sqrt) id'
  exact (hlt.ite (unary_add' unary_sqrt (const 1)) unary_sqrt).of_enc_eq
    (fun n => by simp only [G.ceilSqrt, decide_eq_true_eq])

theorem paramT_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).t) encUnary encUnary := unary_pow 4

theorem paramEll_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).ell) encUnary encUnary :=
  ceilSqrt_unary.comp (unary_pow 3)

theorem paramY_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).y) encUnary encUnary :=
  EfficiencyAlt.unary_two_pow_clog_two.comp (unary_mul' (unary_mul' (const 64) paramEll_unary) paramT_unary)

theorem paramKstar_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Kstar) encUnary encUnary :=
  unary_mul' (const 2) paramY_unary

theorem paramB_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).B) encUnary encUnary :=
  unary_mul' (unary_add' paramEll_unary (const 1))
    (unary_add' (unary_mul' (const 4) paramT_unary)
      ((unary_clog_const 2).comp (unary_add' paramKstar_unary (const 1))))

private theorem paramPlistBase_unary :
    ComputableInPolyTime (fun v => (List.range' (SE.paramsAtV v).y (SE.paramsAtV v).y).filter Nat.Prime)
      encUnary (encList encUnary) :=
  (filter unary_decide_prime).comp (rangeStep_unary paramY_unary paramY_unary 1)

theorem paramPlist_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Plist) encUnary (encList encUnary) :=
  prefixProduct_unary (binary_two_pow.comp paramB_unary) paramPlistBase_unary

theorem paramThreshold_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).T) encUnary encUnary :=
  unary_mul' (unary_add' paramEll_unary (const 1))
    (unary_sub' (unary_mul' (const 2) paramY_unary) (const 2))

theorem paramYprime_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).y') encUnary encUnary :=
  EfficiencyAlt.unary_two_pow_clog_two.comp (unary_max' (const (2 ^ 16))
    (unary_mul' (const 2) ((unary_clog_const 2).comp (unary_add' paramThreshold_unary (const 1)))))

theorem paramRlist_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Rlist) encUnary (encList encUnary) :=
  prefixProduct_unary (unary_to_binary.comp paramThreshold_unary)
    ((filter unary_decide_prime).comp (rangeStep_unary (const 3)
      (unary_sub' paramYprime_unary (const 1)) 2))

theorem paramK_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).K) encUnary encUnary :=
  ((length_list encUnary).comp paramPlist_unary).of_enc_eq
    (fun v => congrArg encUnary (SEParams.canonical_list_data v).2.1)

theorem paramQ_binary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Q) encUnary encNat :=
  (binary_prod.comp (reencodeList paramPlist_unary unary_to_binary)).of_enc_eq
    (fun v => congrArg encNat (SEParams.canonical_list_data v).1)

private theorem primeLogRow_polytime :
    ComputableInPolyTime
      (fun P : ℕ => (P, TransitionAlt.leastGeneratorNat P,
        (List.range' 1 (P - 1)).map (TransitionAlt.dlogNat P)))
      encUnary (encProd encNat (encProd encNat (encList encNat))) := by
  have hres := reencodeList (rangeStep_unary (const 1) (unary_sub' id' (const 1)) 1) unary_to_binary
  exact unary_to_binary.prod (TransitionAlt.leastGeneratorNat_polytime.prod
    (mapWith TransitionAlt.dlogNat_polytime id' hres))

/-- The actual CRT generator and logarithm tables use the unary-prime certificates
from Part I's checksum machines. -/
theorem primeLogTables_polytime :
    ComputableInPolyTime SE.primeLogTables encUnary SE.encPrimeLogTables :=
  primeLogRow_polytime.map.comp paramPlist_unary

end LevelledHE.Lib.SECircuit

end
