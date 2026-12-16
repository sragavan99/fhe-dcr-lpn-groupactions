module

public import LevelledHE.Lib.AmpSizeAlt.TrialPrepTime

/-! Exact agreement of the prepared trial and the streaming amplifier. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability
open LevelledHE.Lib.AmpSize
open scoped Matrix

/-- The field-valued trial matrix and labels, together with the randomized basis and its label
product. -/
abbrev TrialPrepResult (r n : ℕ) :=
  (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r) × (Fin (4 * n + 1) → ZMod r)) ×
    (Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r) × (Fin (3 * n + 1) → ZMod r))

/-- Take the binary least representatives of the prepared trial entries. -/
def trialPrepOutputWords {r n : ℕ} (p : TrialPrepResult r n) : TrialPrepOutput :=
  ((kernelMatrixWords p.1.1, kernelRowWord p.1.2), (kernelMatrixWords p.2.1, kernelRowWord p.2.2))

/-- Prepare the basis and the label product for a weighted trial with full column rank. -/
noncomputable def cappedTrialPreparedRows (r n : ℕ) (basis : AmpTrialBasis r n)
    (At : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (ot : Fin (4 * n + 1) → ZMod r) :
    ProbComp (Option (TrialPrepResult r n)) := by
  classical
  exact if At.rank < n then pure none else
    (fun G => some ((At, ot), (G, G *ᵥ ot))) <$> cappedKernelBasis r n (3 * n + 1) (basis At)

/-- Draw the data used by a streaming trial, up to the call to the support test. -/
noncomputable def cappedTrialPrepared (r n m : ℕ) (hr : 2 ≤ r) (basis : AmpTrialBasis r n)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (oTop : Fin m → ZMod r) :
    ProbComp (Option (TrialPrepResult r n)) :=
  if h : 4 * n + 1 ≤ m then do
    let p ← cappedTrialDraw r n m hr h
    cappedTrialPreparedRows r n basis (trialMatrix A p.1 p.2) (trialLabels oTop p.1 p.2)
  else pure none

private theorem eval_cappedTrialPreparedRowsWords (r n : ℕ) [Fact r.Prime]
    (At : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) (ot : Fin (4 * n + 1) → ZMod r) :
    (cappedTrialPreparedRowsWords r n (kernelMatrixWords At) (kernelRowWord ot)).eval =
      (cappedTrialPreparedRows r n trialLeftKernelBasis At ot).eval.map
        (Option.map trialPrepOutputWords) := by
  let _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  rw [cappedTrialPreparedRowsWords, fullColumnRankWords_eq, cappedTrialPreparedRows]
  by_cases h : At.rank < n
  · have he : At.rank ≠ n := h.ne
    simp only [he, h, decide_false, Bool.false_eq_true, ite_false, ite_true, ProbComp.eval_pure,
      PMF.pure_map, Option.map_none]
  · have he : At.rank = n := le_antisymm At.rank_le_width (Nat.le_of_not_gt h)
    simp only [he, Nat.lt_irrefl, decide_true, ite_true, ite_false, trialLeftKernelBasisWords_eq,
      cappedKernelBasis,
      ProbComp.eval_map, eval_cappedRankMatrixWords, PMF.map_comp, Function.comp_def,
      mulModMatrix_words, mulModVector_words, Option.map_some, trialPrepOutputWords]

/-- The binary program has exactly the prepared trial's law, encoded on its successful results. -/
theorem eval_cappedTrialPreparedWords (r n m : ℕ) [Fact r.Prime] (hr : 2 ≤ r)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (oTop : Fin m → ZMod r) :
    (cappedTrialPreparedWords r n (kernelMatrixWords A) (kernelRowWord oTop)).eval =
      (cappedTrialPrepared r n m hr trialLeftKernelBasis A oTop).eval.map
        (Option.map trialPrepOutputWords) := by
  have hlen : (kernelMatrixWords A).length = m := by simp [kernelMatrixWords]
  by_cases h : 4 * n + 1 ≤ m
  · rw [cappedTrialPreparedWords, hlen, ite_eq_left h, cappedTrialPrepared, dite_eq_left h,
      cappedTrialDraw]
    simp only [ProbComp.eval_bind, PMF.map_bind, eval_cappedEmbeddingWords (4 * n) (4 * n + 1) m h,
      ProbComp.eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    congr 1
    funext idx
    simp only [eval_cappedNonzeroVectorWords r (4 * n + 1) (4 * n) hr, PMF.bind_map, Function.comp_def]
    congr 1
    funext weights
    rw [show (List.ofFn fun i => (weights i).val) = kernelRowWord weights from rfl,
      trialRowsWords_words, trialLabelsWords_words]
    exact eval_cappedTrialPreparedRowsWords r n (trialMatrix A idx weights) (trialLabels oTop idx weights)
  · simp only [cappedTrialPreparedWords, hlen, ite_eq_right h, cappedTrialPrepared,
      dite_eq_right h, ProbComp.eval_pure, PMF.pure_map, Option.map_none]

/-- The streaming trial factors through preparation followed by the support test and solver. -/
theorem streamingTrial_eq_cappedTrialPrepared (r n m reps threshold : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n) (ref : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (oTop : Fin m → ZMod r) :
    streamingTrial r n m reps threshold hr test basis ref A oTop =
      cappedTrialPrepared r n m hr basis A oTop >>= fun
        | none => pure none
        | some ((At, ot), (G, y)) =>
          trialCandidate At ot <$> streamingSupportTest r n reps threshold test ref G y := by
  by_cases h : 4 * n + 1 ≤ m
  · simp only [streamingTrial, cappedTrialPrepared, dite_eq_left h, bind_assoc]
    apply congrArg (cappedTrialDraw r n m hr h >>= ·)
    funext p
    by_cases hRank : (trialMatrix A p.1 p.2).rank < n
    · simp only [cappedTrialPreparedRows, hRank, ite_true, pure_bind]
    · simp only [cappedTrialPreparedRows, hRank, ite_false, bind_map_left]
  · simp only [streamingTrial, cappedTrialPrepared, dite_eq_right h, pure_bind]

end LevelledHE.Lib.AmpSizeAlt

end
