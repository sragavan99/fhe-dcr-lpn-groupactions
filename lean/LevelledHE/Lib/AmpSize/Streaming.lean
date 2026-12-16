module

public import LevelledHE.Lib.AmpSize.Program
public import CslibFrontier.Languages.Probabilistic.Iteration

/-! Streaming state for the capped amplifier. The loops retain binary counts and one
validation bit across their runs. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open scoped Matrix

private theorem iterate_map_pi {α σ : Type} (draw : ProbComp α) (update : σ → α → σ)
    (count : ℕ) (initial : σ) :
    OracleComp.iterate count (fun state => update state <$> draw) initial =
      (fun outcomes : Fin count → α => (List.ofFn outcomes).foldl update initial) <$>
        OracleComp.pi (fun _ : Fin count => draw) := by
  induction count generalizing initial with
  | zero => simp
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.pi_succ, bind_map_left, map_bind]
    apply congrArg (draw >>= ·)
    funext first
    simpa only [Functor.map_map, Function.comp_def, List.ofFn_succ, List.foldl_cons,
      Fin.cons_zero, Fin.cons_succ] using ih (update initial first)

/-- Update the success count by one exactly when the latest output is true. -/
def addSuccess (count : ℕ) (outcome : Bool) : ℕ :=
  count + if outcome = true then 1 else 0

/-- Count the successes of independent experiments while retaining only the count. -/
def countSuccesses (reps : ℕ) (run : ProbComp Bool) : ProbComp ℕ :=
  OracleComp.iterate reps (fun count => addSuccess count <$> run) 0

private theorem foldl_addSuccess {reps : ℕ} (ref : Fin reps → Bool) (initial : ℕ) :
    (List.ofFn ref).foldl addSuccess initial =
      initial + (Finset.univ.filter fun j => ref j = true).card := by
  induction reps generalizing initial with
  | zero => simp
  | succ reps ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, Fin.card_filter_univ_succ']
    simp only [addSuccess, Nat.add_assoc]

/-- The streaming counter returns the same count as counting the recorded Boolean array. -/
theorem countSuccesses_eq_map_pi (reps : ℕ) (run : ProbComp Bool) :
    countSuccesses reps run =
      (fun ref => (Finset.univ.filter fun j => ref j = true).card) <$>
        OracleComp.pi (fun _ : Fin reps => run) := by
  rw [countSuccesses, iterate_map_pi]
  simp only [foldl_addSuccess, Nat.zero_add]

/-- The support test using success counts as its inputs. -/
def supportFromNatCounts {d : ℕ} (threshold ref : ℕ) (counts : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => counts i ≤ ref + threshold ∧ ref ≤ counts i + threshold

private theorem supportFromNatCounts_eq {d reps : ℕ} (threshold : ℕ) (ref : Fin reps → Bool)
    (o : Fin d → Fin reps → Bool) :
    supportFromNatCounts threshold (Finset.univ.filter fun j => ref j = true).card
      (fun i => (Finset.univ.filter fun j => o i j = true).card) =
      supportFromCounts threshold ref o := by
  ext i
  simp only [supportFromNatCounts, supportFromCounts, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Count the experiments for each coordinate and decode from those counts. -/
noncomputable def streamingSupportTest (r n reps threshold : ℕ) (test : AmpProgramTest r n)
    (ref : ℕ) (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) : ProbComp (Option (Fin (4 * n + 1) → ZMod r)) :=
  (fun counts => supportTestDecode G y (supportFromNatCounts threshold ref counts)) <$>
    OracleComp.pi (fun i => countSuccesses reps (cappedSupportRun r n test G y i))

private theorem eval_streamingSupportTest (r n reps threshold : ℕ) (test : AmpProgramTest r n)
    (ref : Fin reps → Bool) (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) :
    (streamingSupportTest r n reps threshold test
      (Finset.univ.filter fun j => ref j = true).card G y).eval =
      (cappedSupportTest r n reps threshold test ref G y).eval := by
  simp only [streamingSupportTest, cappedSupportTest, countSuccesses_eq_map_pi, ProbComp.eval_map]
  rw [ProbComp.eval_pi_map, PMF.map_comp]
  simp only [Function.comp_def, supportFromNatCounts_eq]

/-- One trial using the retained reference count and streaming support counts. -/
noncomputable def streamingTrial (r n m reps threshold : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n) (ref : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (o' : Fin m → ZMod r) :
    ProbComp (Option (Fin n → ZMod r)) := by
  classical
  exact if h : 4 * n + 1 ≤ m then do
    let p ← cappedTrialDraw r n m hr h
    let At := trialMatrix A p.1 p.2
    let ot := trialLabels o' p.1 p.2
    if At.rank < n then pure none else do
      let G ← cappedKernelBasis r n (3 * n + 1) (basis At)
      trialCandidate At ot <$> streamingSupportTest r n reps threshold test ref G (G *ᵥ ot)
  else pure none

private theorem eval_streamingTrial (r n m reps threshold : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n) (ref : Fin reps → Bool)
    (A : Matrix (Fin m) (Fin n) (ZMod r)) (o' : Fin m → ZMod r) :
    (streamingTrial r n m reps threshold hr test basis (Finset.univ.filter fun j => ref j = true).card
      A o').eval = (cappedTrial r n m reps threshold hr test basis ref A o').eval := by
  by_cases hm : 4 * n + 1 ≤ m
  · simp only [streamingTrial, cappedTrial, dite_eq_left hm, ProbComp.eval_bind]
    congr 1
    funext p
    by_cases hRank : (trialMatrix A p.1 p.2).rank < n <;>
      simp only [hRank, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, eval_streamingSupportTest]
  · simp only [streamingTrial, cappedTrial, dite_eq_right hm]

/-- Decide whether a trial yielded a candidate agreeing on at least half of the labels. -/
def validateTrial {r m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r))
    (o' : Fin m → ZMod r) (result : Option (Fin n → ZMod r)) : Bool :=
  match result with
  | none => false
  | some s => decide (m ≤ 2 * (Finset.univ.filter fun i => A i ⬝ᵥ s = o' i).card)

theorem validateTrial_eq_true_iff {r m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r))
    (o' : Fin m → ZMod r) (result : Option (Fin n → ZMod r)) :
    validateTrial A o' result = true ↔ ∃ s, result = some s ∧ IsValidCandidate A o' s := by
  cases result with
  | none => simp [validateTrial]
  | some s =>
    simp only [validateTrial, decide_eq_true_eq, Option.some.injEq, exists_eq_left',
      IsValidCandidate]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast (Iff.rfl : _)

private theorem foldl_or_eq_true {α : Type} (accept : α → Bool) (outcomes : List α)
    (initial : Bool) :
    outcomes.foldl (fun state a => state || accept a) initial = true ↔
      initial = true ∨ ∃ a ∈ outcomes, accept a = true := by
  induction outcomes generalizing initial with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hi | hh) | ⟨a, ha, haccept⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨head, Or.inl rfl, hh⟩
      · exact Or.inr ⟨a, Or.inr ha, haccept⟩
    · rintro (hi | ⟨a, rfl | ha, haccept⟩)
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr haccept)
      · exact Or.inr ⟨a, ha, haccept⟩

/-- Run each trial and retain its validation bit using Boolean disjunction. -/
def anyTrial {α : Type} (trials : ℕ) (draw : ProbComp α) (accept : α → Bool) : ProbComp Bool :=
  OracleComp.iterate trials (fun state => (fun a => state || accept a) <$> draw) false

theorem anyTrial_eq_map_pi {α : Type} (trials : ℕ) (draw : ProbComp α) (accept : α → Bool) :
    anyTrial trials draw accept =
      (fun outcomes => decide (∃ j : Fin trials, accept (outcomes j) = true)) <$>
        OracleComp.pi (fun _ : Fin trials => draw) := by
  classical
  rw [anyTrial, iterate_map_pi]
  apply congrArg (· <$> _)
  funext outcomes
  rw [Bool.eq_iff_iff]
  simp only [foldl_or_eq_true, Bool.false_eq_true, false_or, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨outcomes j, ⟨j, rfl⟩, hj⟩

/-- The capped amplifier with one retained reference count and one retained validation bit. -/
noncomputable def streamingAmplifier (r n reps trials threshold cutoff : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    ProbComp Bool := do
  let e ← cappedTopUpVector r n cutoff (ampSamples n)
  let ref ← countSuccesses reps (cappedReferenceRun r n test)
  let o' := o + e
  anyTrial trials (streamingTrial r n (ampSamples n) reps threshold hr test basis ref A o')
    (validateTrial A o')

/-- Streaming the reference and coordinate counts and validating trials immediately preserves the
pointwise output law of the capped amplifier. -/
theorem eval_streamingAmplifier (r n reps trials threshold cutoff : ℕ) (hr : 2 ≤ r)
    (test : AmpProgramTest r n) (basis : AmpTrialBasis r n)
    (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)) (o : Fin (ampSamples n) → ZMod r) :
    (streamingAmplifier r n reps trials threshold cutoff hr test basis A o).eval =
      (cappedAmplifier r n reps trials threshold cutoff hr test basis A o).eval := by
  classical
  simp only [streamingAmplifier, cappedAmplifier, countSuccesses_eq_map_pi, anyTrial_eq_map_pi,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1
  funext e
  congr 1
  funext ref
  rw [ProbComp.eval_pi_congr (fun _ => eval_streamingTrial r n (ampSamples n) reps threshold hr
    test basis ref A (o + e))]
  congr 1
  funext cands
  simp only [validateTrial_eq_true_iff]

end LevelledHE.Lib.AmpSize

end
