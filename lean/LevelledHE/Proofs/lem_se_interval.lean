module

public import LevelledHE.Statements.lem_se_interval
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.SEPairs.ReadTails

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.SEPairs

private theorem se_interval_of_width (p : SE.SchemeParams)
    (ha : p.toTransitionParams.Admissible)
    (hwidth : ∀ r ∈ p.toTransitionParams.R, ((r : ℝ) - 1) / 2 < p.W r ∧
      SE.readFailureBound p.toTransitionParams r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
      2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ)) :
    let π := p.toTransitionParams
    let cappedBound : ℝ := 2 / (p.Xi : ℝ) + (π.ell : ℝ) * (1 / (2 : ℝ) ^ (π.t ^ 2))
    ∀ N : ℕ, SE.IsKeyModulus π N →
      (∀ (x : ℕ), x < 2 ^ π.ell → ∀ c : SE.Pair, SE.PairInRange N c →
        ∀ P ∈ π.P, ∀ r ∈ π.R,
          let Y := SE.liftedRead (π := π) r (SE.checksumWeights π N c P)
          let bad : Set (SE.ReadCoins π r) := {coins | ¬ SE.IntervalEvent x r (Y coins)}
          Pr[SE.DrawComp.exactEval (SE.drawReadCoins π r), bad] ≤
            SE.readFailureBound π r ∧
          SE.readFailureBound π r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
          2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ) ∧
          Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)), bad] ≤ cappedBound) ∧
      (∀ (m : ℕ) (x : Fin m → ℕ), (∀ k, x k < 2 ^ π.ell) →
        ∀ S : SE.ReadStrategy π N m,
          (ProbComp.eval (SE.DrawComp.run (S.fails x)) true).toReal ≤ (m : ℝ) * cappedBound) := by
  intro π β N _
  have hsingle (x : ℕ) (c : SE.Pair) (P r : ℕ) (hr : r ∈ π.R) :=
    exact_read_failure_le ha.ell_pos (ha.oddPrime_R r hr).1 (ha.oddPrime_R r hr).2
      (hwidth r hr).1 x (SE.checksumWeights π N c P)
  have hcap (x : ℕ) (c : SE.Pair) (P r : ℕ) (hr : r ∈ π.R) :
      Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
        {u | ¬ SE.IntervalEvent x r (SE.liftedRead r (SE.checksumWeights π N c P) u)}] ≤ β :=
    capped_read_failure_le ha.t_ge (ha.oddPrime_R r hr).1 _ _
      ((hsingle x c P r hr).trans ((hwidth r hr).2.1.trans (hwidth r hr).2.2))
  refine ⟨fun x _ c _ P _ r hr => ⟨hsingle x c P r hr, (hwidth r hr).2.1,
    (hwidth r hr).2.2, hcap x c P r hr⟩, ?_⟩
  intro m x _ S
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  exact readStrategy_failure_le S x β hβ (fun k c _ P r => hcap (x k) c P r r.property)

theorem lem_se_interval : Statements.lem_se_interval := by
  intro lam tests
  have ha := ((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1
  exact se_interval_of_width (SE.params lam) ha fun r hr =>
    read_width_and_tail lam tests ha.ell_pos (ha.oddPrime_R r hr).1 (ha.oddPrime_R r hr).2 hr

end LevelledHE

end
