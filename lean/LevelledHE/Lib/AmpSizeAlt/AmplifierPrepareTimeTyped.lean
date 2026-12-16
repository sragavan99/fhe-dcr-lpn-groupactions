module

public import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTimeClock
import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTimeBounds

/-! The pre-trial clock on typed amplifier inputs. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSize

/-- The preparation work is polynomial in the dimension, linear in the repetition count, and
linear in a bound on the advice, size index and adversary clock. -/
theorem exists_tidy_prepareAmplifierWords (D : AdvisedTest) :
    ∃ (t : DecodedAmplifierInput → ℕ) (C d : ℕ),
      ComputesTidilyInTimeOn (Operation := Empty) encDecodedAmplifierInput encPreparedAmplifierInput t
        (fun a => ProbOracleComp.sample (prepareAmplifierWords D a)) ∧
      ∀ (r n reps trials threshold cutoff k : ℕ) [NeZero r],
        r ≤ n → reps.size ≤ 4 * n + 20 → trials.size ≤ n + 5 → threshold.size ≤ 4 * n + 20 →
        cutoff < 2 ^ n → ∀ (a : List Bool) (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
          (o : Fin (ampSamples n) → ZMod r) (s : ℕ),
        k ≤ s → a.length ≤ s →
        (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)), D.time ((k, a), x) ≤ s) →
        t (amplifierDataWords r n reps trials threshold cutoff A o, (k, a)) ≤
          C * (n + 1) ^ d * (reps + 1) * (s + 1) := by
  obtain ⟨t, qTop, qRef, Ctop, Cref, hqTop, hqRef, hMachine, hClock⟩ :=
    exists_tidy_prepareAmplifierWords_clock D
  obtain ⟨cq, dq, hq⟩ := (hqTop.add hqRef).exists_le
  let qConst := cq * (10000 + 1) ^ dq
  let d := 10 * dq
  let C := 5 * Ctop * (qConst + 4) + Cref * (qConst + 10) + 9
  refine ⟨t, C, d, hMachine, ?_⟩
  intro r n reps trials threshold cutoff k hNZ hr hReps hTrials hThresh hCutoff a A o s hk ha htime
  let data (y : Fin (ampSamples n) → ZMod r) := amplifierDataWords r n reps trials threshold cutoff A y
  let dim := (n + 1) ^ d
  let total := dim * (reps + 1) * (s + 1)
  have hdim : 0 < dim := Nat.pow_pos (Nat.succ_pos _)
  have htotal : 0 < total := Nat.mul_pos (Nat.mul_pos hdim (Nat.succ_pos _)) (Nat.succ_pos _)
  have hqState (y : Fin (ampSamples n) → ZMod r) : qTop (data y) + qRef (data y) ≤ qConst * dim := by
    have hlen := length_encAmplifierPreparationData_words_le hr hReps hTrials hThresh hCutoff A y
    have hbase : (encAmplifierPreparationData (data y)).length + 1 ≤ (10000 + 1) * (n + 1) ^ 10 := by
      dsimp only [data]
      rw [Nat.add_mul, one_mul]
      have hpos : 0 < (n + 1) ^ 10 := Nat.pow_pos (Nat.succ_pos _)
      omega
    calc
      _ ≤ cq * ((encAmplifierPreparationData (data y)).length + 1) ^ dq := hq (data y)
      _ ≤ cq * ((10000 + 1) * (n + 1) ^ 10) ^ dq :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase dq)
      _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
  let V := (encAdvContext (k, a)).length
  have hV : V ≤ 3 * (s + 1) := by
    dsimp only [V]
    change ((encProd encUnary encBits) (k, a)).length ≤ _
    rw [Cslib.Encoding.length_encProd encUnary encBits (k, a)]
    simp only [encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hCall (y : Fin (ampSamples n) → ZMod r) : amplifierReferenceTime D (data y, (k, a)) ≤ s := by
    change supportClock (cappedReferenceWords (r, n))
      (fun x => D.time (advisedPrefixInput (x, (k, a)))) ≤ s
    apply supportClock_le
    intro x hx
    exact htime _ (mem_range_of_referenceWords r n hx)
  have budget {u v b : ℕ} (hu : u ≤ qConst * dim) (hv : v ≤ b * (s + 1)) :
      u + v ≤ (qConst + b) * dim * (s + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (hu.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (hv.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hdim)))
  have hTop : qTop (data o) + V + 1 ≤ (qConst + 4) * dim * (s + 1) := by
    rw [Nat.add_assoc]
    exact budget ((Nat.le_add_right _ _).trans (hqState o)) (by omega)
  let B := Cref * (qConst + 10) * total
  have hbound := hClock (data o, (k, a)) B (fun b hb => by
    change b ∈ (topUpAmplifierData (data o)).eval.support at hb
    rw [show data o = amplifierDataWords r n reps trials threshold cutoff A o from rfl,
      eval_topUpAmplifierData, PMF.mem_support_map_iff] at hb
    obtain ⟨e, _, rfl⟩ := hb
    let y := o + e
    have hB : qRef (data y) + 3 * V + amplifierReferenceTime D (data y, (k, a)) + 1 ≤
        (qConst + 10) * dim * (s + 1) := by
      have hCall' := hCall y
      rw [Nat.add_assoc (qRef (data y)), Nat.add_assoc (qRef (data y))]
      exact budget ((Nat.le_add_left _ _).trans (hqState y)) (by omega)
    change Cref * (reps + 1) *
      (qRef (data y) + 3 * V + amplifierReferenceTime D (data y, (k, a)) + 1) ≤ B
    calc
      _ ≤ Cref * (reps + 1) * ((qConst + 10) * dim * (s + 1)) := Nat.mul_le_mul_left _ hB
      _ = _ := by dsimp only [B, total]; ring)
  have hsmall : dim * (s + 1) ≤ total := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have htopWork : 5 * (Ctop * (qTop (data o) + V + 1)) ≤ 5 * Ctop * (qConst + 4) * total := by
    calc
      _ ≤ 5 * (Ctop * ((qConst + 4) * dim * (s + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTop)
      _ = 5 * Ctop * (qConst + 4) * (dim * (s + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall
  change t (data o, (k, a)) ≤ C * dim * (reps + 1) * (s + 1)
  calc
    _ ≤ 5 * (Ctop * (qTop (data o) + V + 1)) + B + 9 := hbound
    _ ≤ 5 * Ctop * (qConst + 4) * total + B + 9 * total :=
      Nat.add_le_add (Nat.add_le_add_right htopWork B) (Nat.le_mul_of_pos_right _ htotal)
    _ = _ := by dsimp only [B, C, total]; ring

end LevelledHE.Lib.AmpSizeAlt

end
