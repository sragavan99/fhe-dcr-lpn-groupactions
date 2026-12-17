module

public import LevelledHE.Defs.SE.Cycle
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Crypto Asymptotics Filter

open Classical in
/-- `rem:se-cycle-range`, short-exponent write-up s11_closed.tex at a7d4e8d8.
At a defined parameter, the factoring circuit reads `N` alone. Its success probability `π`
gives cycle advantage at least `π(1 - 1/N_*)`. The size charges the input wires of the
whole cycle and the additional gates for the quotient, factor check and test. The bare
cycle assumption implies factoring hardness for the unguarded modulus family under
fourth-power coverage. The bit length of the product is `2t-1` or `2t`. The arithmetic
compares the quoted costs for moduli without special structure to the polynomial scale in `λ`. -/
def rem_se_cycle_range : Prop :=
  (∃ overhead : Polynomial ℕ, ∀ (P : SE.PrimeSampler) (lam : ℕ), SE.KeyCycleDefined P lam →
    let p := SE.params lam
    let real := SE.keyCycleGame P lam false
    let random := SE.keyCycleGame P lam true
    ∀ F : SE.ModulusFactoringCircuit p.t,
      ∃ D : Circuit Boolean.signature (SE.keyCycleViewWidth p.t p.J) 1,
        D.size ≤ F.size + overhead.eval p.t ∧
        (∀ word ∈ real.support ∪ random.support,
          SE.cycleCircuitTest D word = pure (SE.factoringChallengeTest p.t F word)) ∧
        (SE.factoringCircuitSuccess P p.t F : ℝ) * (1 - 1 / (p.Nstar : ℝ)) ≤
          (SE.keyCycleAdvantage P lam (SE.cycleCircuitTest D) : ℝ)) ∧
  (∀ (P : SE.PrimeSampler) (F : (lam : ℕ) → SE.ModulusFactoringCircuit (SE.params lam).t),
    PolynomiallyBounded (fun lam => 4 * (SE.params lam).t + (F lam).size) →
    let success := fun lam => SE.factoringCircuitSuccess P (SE.params lam).t (F lam)
    (¬ Negligible (fun lam => if SE.KeyCycleDefined P lam then success lam else 0) →
      ¬ SE.KeyCycleAssumption P) ∧
    ((∃ t₁, P.CoversFourthPowersFrom t₁) → SE.KeyCycleAssumption P → Negligible success)) ∧
  (∀ lam, SE.SetupTests lam → ∀ N, IsModulus (SE.params lam).t N →
    N.size = 2 * (SE.params lam).t - 1 ∨ N.size = 2 * (SE.params lam).t) ∧
  (∀ N : ℕ → ℕ, (∀ᶠ lam : ℕ in atTop, IsModulus (SE.params lam).t (N lam)) →
    (fun lam => Real.sqrt (Real.log (N lam) * Real.log (Real.log (N lam)))) =Θ[atTop]
      (fun lam => ((SE.params lam).v : ℝ) ^ 2 * Real.sqrt (Real.log (SE.params lam).v))) ∧
  (∀ u : ℕ → ℝ, Tendsto u atTop (nhds 0) →
    Tendsto (fun v : ℕ => (v : ℝ) ^ ((4 : ℝ) / 3 + u v) / (v : ℝ)) atTop atTop) ∧
  (∀ lam, let p := SE.params lam;
    (2 : ℝ) ^ (((p.v : ℝ) ^ ((3 : ℝ) / 2)) / 2) ≤ (2 : ℝ) ^ ((p.ell : ℝ) / 2)) ∧
  ((fun lam : ℕ => Real.logb 2 lam) =Θ[atTop] fun lam => ((SE.params lam).v : ℝ))

end LevelledHE.Statements

end
