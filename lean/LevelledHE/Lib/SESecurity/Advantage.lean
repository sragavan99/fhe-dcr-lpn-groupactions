module

public import LevelledHE.Defs.SE.ChainSimulator
public import LevelledHE.Statements.lem_se_ideal
public import LevelledHE.Lib.SESecurity.RangeLaws
import LevelledHE.Lib.SECycle.ExactView
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Crypto Cslib.Probability SE

theorem circuitAdvantage_comm {w : ℕ} (D : BinaryBooleanCircuit w 1)
    (P Q : PMF (List Bool)) : circuitAdvantage D P Q = circuitAdvantage D Q P := by
  exact abs_sub_comm _ _

theorem circuitAdvantage_triangle {w : ℕ} (D : BinaryBooleanCircuit w 1)
    (P Q S : PMF (List Bool)) :
    circuitAdvantage D P S ≤ circuitAdvantage D P Q + circuitAdvantage D Q S :=
  abs_sub_le _ _ _

theorem circuitAdvantage_nonneg {w : ℕ} (D : BinaryBooleanCircuit w 1)
    (P Q : PMF (List Bool)) : 0 ≤ circuitAdvantage D P Q := abs_nonneg _

theorem circuitAdvantage_le_closeTo {w : ℕ} (D : BinaryBooleanCircuit w 1)
    {P Q : PMF (List Bool)} {err : ℝ} (herr : 0 ≤ err) (h : CloseTo P Q (ENNReal.ofReal err)) :
    circuitAdvantage D P Q ≤ err := by
  simpa only [circuitAdvantage, PMF.toOuterMeasure_apply_singleton] using
    (h.map (fun word => evalBooleanWord D word 0)).abs_toReal_sub_le herr {true}

/-- The real acceptance gap agrees when the advised test implements the circuit
at every supported word. -/
theorem advisedAdvantage_eq_circuitAdvantage {A : AdvisedTest} {ell n : ℕ} {advice : List Bool}
    (D : BinaryBooleanCircuit n 1) (P Q : PMF (List Bool))
    (h : ∀ word ∈ P.support ∪ Q.support,
      ProbComp.eval (A.atSize ell advice word) = PMF.pure (evalBooleanWord D word 0)) :
    (A.advantage ell advice P Q : ℝ) = circuitAdvantage D P Q := by
  have hgame (law : PMF (List Bool)) (hs : law.support ⊆ P.support ∪ Q.support) :
      distinguishingGame law (A.atSize ell advice) =
        law.map (fun word => evalBooleanWord D word 0) := by
    rw [distinguishingGame_eq_bind]
    change (law.bind fun word => ProbComp.eval (A.atSize ell advice word)) =
      law.bind (fun word => PMF.pure (evalBooleanWord D word 0))
    exact PMF.bind_congr_on_support _ _ _ (fun word hw => h word (hs hw))
  rw [AdvisedTest.advantage, hgame P (fun _ hw => Or.inl hw), hgame Q (fun _ hw => Or.inr hw),
    Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  rfl

theorem length_of_mem_seddhSupport {P : PrimeSampler} {tOf : ℕ → ℕ} {ell : ℕ} {word : List Bool}
    (h : word ∈ (seddhReal P tOf ell).support ∪ (seddhRandom P tOf ell).support) :
    word.length = 20 * tOf ell := by
  rcases h with h | h
  · rw [seddhReal, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, -, hword⟩ := h
    rw [PMF.mem_support_map_iff] at hword
    obtain ⟨⟨A, B⟩, -, rfl⟩ := hword
    exact SECycle.length_encSEDDHInput _ _
  · rw [seddhRandom, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨N, g, x⟩, -, hword⟩ := h
    rw [PMF.mem_support_map_iff] at hword
    obtain ⟨⟨A, B⟩, -, rfl⟩ := hword
    exact SECycle.length_encSEDDHInput _ _

/-- The triangle bound along one path of hybrids, following Part I's
`LevelledHE.Lib.Security.advantage_le_mul_of_step_le`. -/
theorem circuitAdvantage_le_mul_of_step_le {w : ℕ} (D : BinaryBooleanCircuit w 1)
    (H : ℕ → PMF (List Bool)) (m : ℕ) (err : ℝ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → circuitAdvantage D (H j) (H (j - 1)) ≤ err) :
    circuitAdvantage D (H m) (H 0) ≤ m * err := by
  induction m with
  | zero => simp [circuitAdvantage]
  | succ m ih =>
    have h₁ := h (m + 1) (by omega) le_rfl
    have h₂ := ih (fun j hj hjm => h j hj (by omega))
    have h₃ := circuitAdvantage_triangle D (H (m + 1)) (H m) (H 0)
    simp only [Nat.add_sub_cancel] at h₁
    push_cast
    linarith only [h₁, h₂, h₃]

/-- Each real view is first replaced by the ideal view. The resulting two
paths each take `U` steps to the common zero hybrid. -/
theorem levelledAdvantage_two_paths (hIdeal : LevelledHE.Statements.lem_se_ideal)
    (P : PrimeSampler) (lam L : ℕ) (ht : SE.SetupTests lam) (htP : (SE.params lam).t ∈ P.lengths)
    (D : BinaryBooleanCircuit (levelledViewWidth (SE.params lam) L) 1) (stepLoss : ℝ)
    (hstep : ∀ (b : Bool) (j : ℕ), 1 ≤ j → j ≤ (SE.params lam).U L →
      circuitAdvantage D (levelledHybridLaw P lam L b j) (levelledHybridLaw P lam L b (j - 1)) ≤
        stepLoss) :
    let p := SE.params lam
    let U := p.U L
    circuitAdvantage D (levelledViewLaw P lam L false) (levelledViewLaw P lam L true) ≤
      2 * (setupError P p.t + U * rangeDrawError p.t) + 2 * U * stepLoss := by
  let p := SE.params lam
  let U := p.U L
  let err := setupError P p.t + (U : ℝ) * rangeDrawError p.t
  have herr : 0 ≤ err := add_nonneg (setupError_nonneg P htP)
    (mul_nonneg (by positivity) (rangeDrawError_nonneg _))
  obtain ⟨hzero, hDist⟩ := hIdeal P lam L ht htP
  have hpath (b : Bool) :
      circuitAdvantage D (levelledViewLaw P lam L b) (levelledHybridLaw P lam L b 0) ≤
        err + U * stepLoss := by
    have h₁ := circuitAdvantage_le_closeTo D herr (hDist b).2
    have h₂ := circuitAdvantage_le_mul_of_step_le D (levelledHybridLaw P lam L b) U stepLoss (hstep b)
    have h₃ := circuitAdvantage_triangle D (levelledViewLaw P lam L b)
      (idealLevelledView P lam L b) (levelledHybridLaw P lam L b 0)
    change circuitAdvantage D (idealLevelledView P lam L b) (levelledHybridLaw P lam L b 0) ≤ _ at h₂
    linarith only [h₁, h₂, h₃]
  have hfalse := hpath false
  have htrue := hpath true
  rw [← hzero, circuitAdvantage_comm] at htrue
  have htri := circuitAdvantage_triangle D (levelledViewLaw P lam L false)
    (levelledHybridLaw P lam L false 0) (levelledViewLaw P lam L true)
  change circuitAdvantage D (levelledViewLaw P lam L false) (levelledViewLaw P lam L true) ≤
      2 * err + 2 * U * stepLoss
  linarith only [hfalse, htrue, htri]

end LevelledHE.Lib.SESecurity

end
