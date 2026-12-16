module

public import LevelledHE.Statements.lem_samplers
public import LevelledHE.Lib.Samplers.Field
public import LevelledHE.Lib.Samplers.Unit
public import LevelledHE.Lib.Samplers.Prime
public import LevelledHE.Lib.Samplers.KeyGen
public import LevelledHE.Lib.Samplers.Matrix
public import LevelledHE.Proofs.lem_prime_counts
public import LevelledHE.Sanity.Params

/-! Proof of the sampler laws and bounds. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open scoped ENNReal

theorem lem_samplers : Statements.lem_samplers := by
  have prime_count (t : ℕ) (ht : 64 ≤ t) :
      (2 ^ (t - 1) : ℝ) / (2 * t) < ((Lib.Samplers.intervalPrimes t).card : ℝ) :=
    lem_prime_counts.1 t ht
  refine ⟨?_, Lib.Samplers.unit_sampler, (fun t r ht hr _ => Lib.Samplers.field_sampler t r ht hr),
    Sanity.Params.Rlist_lt_two_pow_t, (fun α θ δ' lam _ => Lib.Samplers.exact_draws α θ δ' lam),
    Lib.Samplers.eval_run_selectIndex,
    (fun r _ hr hr2 dim tries _ => Lib.Samplers.invertible_sampler r hr hr2 dim tries),
    (fun _ _ _ _ _ _ _ h => Lib.Samplers.couple_cappedRun_exactRun h),
    (fun S lam L ht => Lib.Samplers.keyGen_dummy_le S lam L
      (Lib.Samplers.prime_sampler_exhaustion _ _ ht (prime_count _ ht))),
    (fun t v ht => Lib.Samplers.exact_drawModulus t v ht (prime_count t ht)),
    Lib.Samplers.exact_unit_sampler,
    fun t r hr => ⟨Sanity.Samplers.exact_field_none t r hr.pos,
      Sanity.Samplers.exact_field t r hr.pos⟩⟩
  intro t v ht
  exact ⟨Sanity.Samplers.eval_primeAttempt t (by omega),
    Lib.Samplers.prime_sampler_success t v ht (prime_count t ht),
    Lib.Samplers.prime_sampler_exhaustion t v ht (prime_count t ht),
    Lib.Samplers.capped_drawModulus t v ht (prime_count t ht)⟩

end LevelledHE

end
