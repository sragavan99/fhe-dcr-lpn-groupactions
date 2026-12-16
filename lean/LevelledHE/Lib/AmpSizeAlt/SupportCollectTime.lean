module

public import LevelledHE.Lib.AmpSizeAlt.SupportCountClock

/-! A tidy machine and typed clock for collecting the support counts of one trial. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability LevelledHE.Lib.AmpSize
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle

private theorem collect_clock_framing_le (C m core bits context : ℕ) (hm : 0 < m) :
    C * (m * (core + m * (bits + 1) + context + 1)) ≤
      m * (C * (m * (core + m * bits + 1) + context + 1)) := by
  have hcore := Nat.le_mul_of_pos_left (core + m * bits) hm
  have h : core + m * (bits + 1) + context + 1 ≤ m * (core + m * bits + 1) + context + 1 := by
    simp only [Nat.mul_add, Nat.mul_one] at hcore ⊢
    omega
  calc
    _ ≤ C * (m * (m * (core + m * bits + 1) + context + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

/-- A single tidy machine collects the numeric support counts. On canonical typed requests,
its clock is polynomial in the dimension and linear in the repetition count and advised-call
budget. -/
theorem exists_tidy_supportCollect (D : AdvisedTest) :
    ∃ (tCollect : ℕ × SupportCountContext → ℕ) (C d : ℕ),
      ComputesTidilyInTimeOn (Operation := Empty) (encProd encUnary encSupportCountContext)
        encKernelRow tCollect (fun x => ProbOracleComp.sample (collectCounts (indexedSupportCount D) x)) ∧
      ∀ (r n : ℕ) [Fact r.Prime] (reps k : ℕ) (a : List Bool) (s : ℕ)
        (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
        (y : Fin (3 * n + 1) → ZMod r),
        r ≤ n → reps.size ≤ 4 * n + 20 → k ≤ s → a.length ≤ s →
        (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)),
          D.time ((k, a), x) ≤ s) →
        tCollect (4 * n + 1, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a))) ≤
          C * (n + 1) ^ d * (reps + 1) * (s + 1) := by
  obtain ⟨p, C₁, C₂, hp, hCount⟩ := exists_tidy_indexedSupportCount D
  obtain ⟨C, degree, hCollect⟩ := exists_tidy_collectCounts
    (b := fun ctx : SupportCountContext => ctx.1.1.1) hCount
    (fun x _ hx => indexedSupportCount_support_le D x hx)
  obtain ⟨B, d, hbound⟩ := exists_supportCollectClock_bound D p C₁ C₂ C degree hp
  refine ⟨_, 4 * B, d + 1, hCollect, ?_⟩
  intro r n _ reps k a s G y hr hreps hk ha htime
  let ctx : SupportCountContext :=
    (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a))
  let m := 4 * n + 1 + 1
  let core := coordinateDrawClock (indexedSupportClock D p C₁ C₂) (4 * n + 1, ctx) + m ^ degree
  let bits := (encNat reps).length
  let context := (encSupportCountContext ctx).length
  have hbase : C * (m * (core + m * bits + 1) + context + 1) ≤
      B * (n + 1) ^ d * (reps + 1) * (s + 1) :=
    hbound r n reps k a s G y hr hreps hk ha htime
  have hm : m ≤ 4 * (n + 1) := by dsimp only [m]; omega
  change C * (m * (core + m * (bits + 1) + context + 1)) ≤ _
  calc
    _ ≤ m * (C * (m * (core + m * bits + 1) + context + 1)) :=
      collect_clock_framing_le C m core bits context (Nat.succ_pos _)
    _ ≤ (4 * (n + 1)) * (B * (n + 1) ^ d * (reps + 1) * (s + 1)) :=
      Nat.mul_le_mul hm hbase
    _ = _ := by rw [pow_succ]; ring

end LevelledHE.Lib.AmpSizeAlt

end
