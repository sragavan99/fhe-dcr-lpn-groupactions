module

public import LevelledHE.Lib.GSetupAlt.PrimeMachine
public import LevelledHE.Lib.Efficiency.SamplerMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
public import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Data.List.OfFn

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G

theorem gridR_unary : ComputableInPolyTime (fun b => (Grid.mk b).r) encUnary encUnary :=
  (length_list encUnary).comp gridPrimes_unary

theorem gridQ_binary : ComputableInPolyTime (fun b => (Grid.mk b).Q) encUnary encNat :=
  binary_prod.comp (reencodeList gridPrimes_unary unary_to_binary)

theorem gridUBits_unary : ComputableInPolyTime (fun b => (Grid.mk b).uBits) encUnary encUnary :=
  unary_div' (unary_add' ((unary_clog_const 2).comp (unary_mul' (const (2 ^ 24)) gridR_unary))
    (const 1)) (const 2)

theorem gridU_binary : ComputableInPolyTime (fun b => (Grid.mk b).U) encUnary encNat :=
  binary_two_pow.comp gridUBits_unary

theorem gridU_unary : ComputableInPolyTime (fun b => (Grid.mk b).U) encUnary encUnary := by
  apply binary_to_unary_bounded gridU_binary
    (unary_mul' (const 4) (unary_add' (unary_mul' (const (2 ^ 24)) gridR_unary) (const 1)))
  intro b
  let p := Grid.mk b
  calc
    p.U ≤ 2 ^ (Nat.clog 2 (2 ^ 24 * p.r) + 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.div_le_self _ _)
    _ = 2 * 2 ^ Nat.clog 2 (2 ^ 24 * p.r) := by rw [pow_succ']
    _ ≤ 4 * (2 ^ 24 * p.r + 1) := by
      have h := Nat.mul_le_mul_left 2 (Nat.two_pow_clog_two_le (2 ^ 24 * p.r))
      rwa [← Nat.mul_assoc] at h

theorem gridBudget_unary :
    ComputableInPolyTime (fun b => (Grid.mk b).c * (Grid.mk b).U) encUnary encUnary :=
  unary_mul' (const 201) gridU_unary

theorem gridJWidth_binary : ComputableInPolyTime (fun b => (Grid.mk b).j) encUnary encNat :=
  unary_to_binary.comp ((unary_clog_const 2).comp (unary_add' id' (const 1)))

theorem gridW_binary : ComputableInPolyTime (fun b => (Grid.mk b).W) encUnary encNat :=
  binary_mul' (binary_mul' (const (2 * 201)) (unary_to_binary.comp gridR_unary))
    (unary_to_binary.comp gridUBits_unary)

theorem gridE_binary : ComputableInPolyTime (fun b => (Grid.mk b).E) encUnary encNat :=
  binary_add' (binary_add' gridW_binary (unary_to_binary.comp
    (Lib.Efficiency.binary_clog_two.comp (binary_add' (binary_mul' (const 201) gridU_binary)
      (const 1))))) (const 20)

theorem gridLastPrime_binary :
    ComputableInPolyTime (fun b => (Grid.mk b).lastPrime) encUnary encNat := by
  have h := listHeadDWithInput
    ((listReverse encNat).comp (reencodeList gridPrimes_unary unary_to_binary)) (const 0)
  exact h.of_enc_eq fun b => by
    simp only [Grid.lastPrime, Function.comp_def, List.getLastD_eq_getLast?,
      List.headD_eq_head?_getD, List.head?_reverse]

private def degreeBase (b : ℕ) : ℕ := 1 + 2 * (Grid.mk b).lastPrime * (Grid.mk b).j
private def degreeScale (b : ℕ) : ℕ := 2 * (Grid.mk b).lastPrime * ((Grid.mk b).E + 1)

private theorem degree_eq_range (b i : ℕ) :
    (Grid.mk b).degree i = degreeScale b * ((List.range i).map fun k => degreeBase b ^ k).sum := by
  have hsum (n : ℕ) : ((List.range n).map fun k => degreeBase b ^ k).sum =
      ∑ k ∈ Finset.range n, degreeBase b ^ k := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [hsum]
  induction i with
  | zero => simp [Grid.degree]
  | succ i ih =>
    rw [Grid.degree, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    unfold degreeBase degreeScale
    ring

theorem gridDegree_binary :
    ComputableInPolyTime (fun p : ℕ × ℕ => (Grid.mk p.1).degree p.2) (encProd encUnary encUnary) encNat := by
  have hbase : ComputableInPolyTime degreeBase encUnary encNat :=
    binary_add' (const 1) (binary_mul' (binary_mul' (const 2) gridLastPrime_binary) gridJWidth_binary)
  have hscale : ComputableInPolyTime degreeScale encUnary encNat :=
    binary_mul' (binary_mul' (const 2) gridLastPrime_binary) (binary_add' gridE_binary (const 1))
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => degreeBase p.1 ^ p.2) (encProd encUnary encUnary) encNat :=
    binary_pow' (hbase.comp (fst encUnary encUnary)) (snd encUnary encUnary)
  have hsum := binary_sum.comp (mapWith hpow (fst encUnary encUnary)
    (range.comp (snd encUnary encUnary)))
  exact (binary_mul' (hscale.comp (fst encUnary encUnary)) hsum).of_enc_eq fun p =>
    congrArg encNat (degree_eq_range p.1 p.2)

theorem gridKappa_binary :
    ComputableInPolyTime (fun p : ℕ × ℕ => (Grid.mk p.1).kappa (p.2 + 1)) (encProd encUnary encUnary) encNat := by
  have hfirst := fst encUnary encUnary
  have h := binary_add' (binary_add' (gridE_binary.comp hfirst) (const 1))
    (binary_mul' gridDegree_binary (gridJWidth_binary.comp hfirst))
  exact h.of_enc_eq (fun p => by simp only [Grid.kappa, Nat.add_sub_cancel, Function.comp_apply])

theorem gridG_binary : ComputableInPolyTime (fun b => (Grid.mk b).g) encUnary encNat :=
  gridDegree_binary.comp (id'.prod gridBudget_unary)

theorem gridJ_binary : ComputableInPolyTime (fun b => (Grid.mk b).J) encUnary encNat := by
  have hmin : ComputableInPolyTime (fun b => min b (Grid.mk b).g) encUnary encUnary := by
    refine binary_to_unary_bounded ?_ id' (fun b => min_le_left _ _)
    have hle := binary_le' unary_to_binary gridG_binary
    have hif := ite' hle unary_to_binary gridG_binary
    refine hif.of_enc_eq fun b => congrArg encNat ?_
    by_cases h : b ≤ (Grid.mk b).g
    · simp only [h, decide_true, ite_true, min_eq_left]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, min_eq_right (Nat.le_of_not_ge h)]
  have hcount := unary_add' hmin (const 1)
  have hsum := binary_sum.comp (mapWith binary_choose id' (range.comp hcount))
  exact hsum.of_enc_eq fun b => congrArg encNat (by
    unfold Grid.J
    simp only [Function.comp_apply]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range])

private def crtWeightFor (Q q : ℕ) : ℕ :=
  ((List.range q).find? fun x => (Q / q * x) % q == 1).getD 0

theorem gridCRTWeights_binary :
    ComputableInPolyTime (fun b => List.ofFn (Grid.mk b).crtWeight) encUnary (encList encNat) := by
  let input := encProd encNat encUnary
  let testInput := encProd input encNat
  have hQ := (fst encNat encUnary).comp (fst input encNat)
  have hq := unary_to_binary.comp ((snd encNat encUnary).comp (fst input encNat))
  have hx := snd input encNat
  have htest : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      (p.1.1 / p.1.2 * p.2) % p.1.2 == 1) testInput encBool := by
    have h := decide_eq' (binary_mod' (binary_mul' (binary_div' hQ hq) hx) hq) (const 1)
    refine h.of_enc_eq fun p => congrArg encBool ?_
    change (p.1.1 / p.1.2 * p.2 % p.1.2 == 1) = decide (p.1.1 / p.1.2 * p.2 % p.1.2 = 1)
    by_cases hEq : p.1.1 / p.1.2 * p.2 % p.1.2 = 1 <;> simp [hEq]
  have hfind := findWithInput (test := fun (p : ℕ × ℕ) x => (p.1 / p.2 * x) % p.2 == 1)
    (range_binary.comp (snd encNat encUnary)) htest
  have hweight : ComputableInPolyTime (fun p : ℕ × ℕ => crtWeightFor p.1 p.2) input encNat :=
    optionGetDWithInput hfind (const 0)
  exact (mapWith hweight gridQ_binary gridPrimes_unary).of_enc_eq fun b => by
    apply congrArg (encList encNat)
    change (List.ofFn fun i : Fin (Grid.mk b).primes.length =>
      crtWeightFor (Grid.mk b).Q ((Grid.mk b).primes[i.val]'i.isLt)) = _
    rw [List.ofFn_getElem_eq_map]

theorem gridRecurrences_binary :
    ComputableInPolyTime (fun b =>
      (List.range ((Grid.mk b).c * (Grid.mk b).U)).flatMap fun i =>
        [(Grid.mk b).kappa (i + 1), (Grid.mk b).degree (i + 1)])
      encUnary (encList encNat) := by
  have hdeg : ComputableInPolyTime (fun p : ℕ × ℕ => (Grid.mk p.1).degree (p.2 + 1))
      (encProd encUnary encUnary) encNat :=
    gridDegree_binary.comp ((fst encUnary encUnary).prod (unary_add' (snd encUnary encUnary) (const 1)))
  have hrow : ComputableInPolyTime (fun p : ℕ × ℕ =>
      [(Grid.mk p.1).kappa (p.2 + 1), (Grid.mk p.1).degree (p.2 + 1)])
      (encProd encUnary encUnary) (encList encNat) :=
    (cons encNat).comp (gridKappa_binary.prod ((cons encNat).comp (hdeg.prod (const []))))
  exact flatMapWith hrow id' (range.comp gridBudget_unary)

end LevelledHE.Lib.GSetupAlt
end
