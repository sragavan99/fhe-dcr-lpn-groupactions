module

public import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTime
import LevelledHE.Lib.AmpSizeAlt.MainClockBounds

/-! The decoded amplifier data fits the input-length bound used by the preparation clock. -/

public section

namespace LevelledHE.Lib.AmpSizeAlt

/-- The typed preparation data has polynomial length in the unary security parameter. -/
theorem length_encAmplifierPreparationData_words_le
    {r n reps trials threshold cutoff : ℕ} [NeZero r]
    (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20) (htrials : trials.size ≤ n + 5)
    (hthreshold : threshold.size ≤ 4 * n + 20) (hcutoff : cutoff < 2 ^ n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    (encAmplifierPreparationData (amplifierDataWords r n reps trials threshold cutoff A o)).length ≤
      10000 * (n + 1) ^ 10 :=
  (length_encAmplifierSmallInput_le hr hreps htrials hthreshold hcutoff A o).trans
    (Nat.mul_le_mul_right _ (by decide))

end LevelledHE.Lib.AmpSizeAlt

end
