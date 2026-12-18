module

public import LevelledHE.Defs.SE.SamplerInstances
public import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

private theorem samplerClock_of_ppt {run : ℕ → ProbComp (Option ℕ)}
    (h : IsPPTOn encUnary (encOption encNat) run) :
    ∃ clock, SE.PrimeSamplerRunsInTime run clock := by
  obtain ⟨T, hT, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨clock, hclock⟩ := hT.exists_polynomial
  refine ⟨clock, T, hmachine, fun _ t _ => ?_⟩
  simpa only [encUnary_apply, List.length_replicate] using hclock t

private theorem fourthRoot_polyTime :
    ComputableInPolyTime (Nat.nthRoot 4) encUnary encUnary :=
  unary_nthRoot 4

private theorem fourthPowerTest_polyTime :
    ComputableInPolyTime (fun t : ℕ => decide (t = Nat.nthRoot 4 t ^ 4)) encUnary encBool :=
  decide_eq' (unary_to_binary.comp id') (unary_to_binary.comp ((unary_pow 4).comp fourthRoot_polyTime))

/-- The frozen uniform sampler adds the fourth-power parameter check to Part I's
`Efficiency.isPPTOn_drawPrime`, with no excluded prime. -/
theorem uniformPrimeRun_ppt :
    IsPPTOn encUnary (encOption encNat) SE.uniformPrimeRun := by
  have hparam := (id' (encIn := encUnary)).prod
    (fourthRoot_polyTime.prod (const (encOut := encOption encNat) none))
  have hrun := Efficiency.isPPTOn_drawPrime.preprocess hparam
  have hvalid : ComputableInPolyTime
      (fun t : ℕ => decide (3 ≤ Nat.nthRoot 4 t ∧ t = Nat.nthRoot 4 t ^ 4))
      encUnary encBool := by
    have hroot := unary_le' (const 3) fourthRoot_polyTime
    exact (bool_and' hroot fourthPowerTest_polyTime).of_enc_eq fun _ => rfl
  refine (IsPPTOn.ite hvalid hrun (const (encOut := encOption encNat) none).isPPTOn).congr
    fun t => ?_
  simp only [SE.uniformPrimeRun]
  congr 1
  split <;> simp [drawPrime, DrawComp.run, cappedRun]

/-- One halting fair-coin machine and one polynomial certify the uniform sampler. -/
theorem uniformPrimeRun_runsInTime :
    ∃ clock, SE.PrimeSamplerRunsInTime SE.uniformPrimeRun clock :=
  samplerClock_of_ppt uniformPrimeRun_ppt

private theorem primeAttempt_ppt : IsPPTOn encUnary encNat primeAttempt := by
  have hwidth := unary_sub' (id' (encIn := encUnary)) (const 1)
  have hoffset := binary_two_pow.comp hwidth
  exact (Efficiency.isPPTOn_fairNumber hwidth).map_with
    (binary_add' (hoffset.comp (fst encUnary encNat)) (snd encUnary encNat))

private theorem decision_eq (p : Prop) (d d' : Decidable p) :
    @decide p d = @decide p d' :=
  congrArg (@decide p) (Subsingleton.elim d d')

private theorem primeTest_polyTime :
    ComputableInPolyTime (fun n : ℕ => decide (n.Prime)) encNat encBool :=
  (Complexity.computableInPolyTime_decide_of_mem_P Complexity.primes_mem_P).of_enc_eq
    fun n => congrArg encBool (decision_eq n.Prime _ _)

open Classical in
private theorem safePrimeTest_polyTime :
    ComputableInPolyTime (fun n : ℕ => decide (SE.IsSafePrime n)) encNat encBool := by
  classical
  have hhalf := binary_div' (binary_sub' (id' (encIn := encNat)) (const 1)) (const 2)
  exact (bool_and' primeTest_polyTime (primeTest_polyTime.comp hhalf)).of_enc_eq fun n => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Function.comp_apply, SE.IsSafePrime, decide_eq_true_eq]
    exact @decide_eq_true_iff (SE.IsSafePrime n) (Classical.propDecidable _)

/-- The safe-prime routine uses Part I's `Efficiency.isPPTOn_cappedSampler` with two AKS
tests, the fixed polynomial retry cap, and the frozen fourth-power length test. -/
theorem safePrimeRun_ppt (G : Polynomial ℕ) :
    IsPPTOn encUnary (encOption encNat) (SE.safePrimeRun G) := by
  classical
  let sampler (t : ℕ) : CappedSampler ℕ :=
    ⟨primeAttempt t, SE.IsSafePrime, Classical.decPred _, 8 * G.eval t * Nat.nthRoot 4 t ^ 2⟩
  have hgood : ComputableInPolyTime (fun p : ℕ × ℕ => (sampler p.1).decGood p.2 |>.decide)
      (encProd encUnary encNat) encBool :=
    (safePrimeTest_polyTime.comp (snd encUnary encNat)).of_enc_eq fun _ => rfl
  have hcap : ComputableInPolyTime (fun t => (sampler t).cap) encUnary encUnary :=
    unary_mul' (unary_mul' (const 8) (unary_eval G)) ((unary_pow 2).comp fourthRoot_polyTime)
  have hrun := Efficiency.isPPTOn_cappedSampler sampler primeAttempt_ppt hgood hcap
  have hvalid : ComputableInPolyTime
      (fun t : ℕ => decide (64 ≤ t ∧ t = Nat.nthRoot 4 t ^ 4)) encUnary encBool := by
    have ht := unary_le' (const 64) (id' (encIn := encUnary))
    exact (bool_and' ht fourthPowerTest_polyTime).of_enc_eq fun _ => rfl
  exact (IsPPTOn.ite hvalid hrun (const (encOut := encOption encNat) none).isPPTOn).congr
    fun t => by simp only [SE.safePrimeRun, sampler]

/-- The safe-prime sampler's machine and polynomial work regardless of its density. -/
theorem safePrimeRun_runsInTime (G : Polynomial ℕ) :
    ∃ clock, SE.PrimeSamplerRunsInTime (SE.safePrimeRun G) clock :=
  samplerClock_of_ppt (safePrimeRun_ppt G)

end LevelledHE.Lib.SEInfraAlt

end
