module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Template
public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Crypto Cslib.Circuits Filter

/-- `thm:levelled-correct`, paper-v2 p1_levelled.tex at f8b6d4a6. Fix a template `(α, θ, δ')`.
The scheme of `cons:levelled` satisfies
conditions (i)–(iii) of `def:lhe`, in the strict form. More precisely, for every `L`, every circuit
`C` with `ℓ` inputs and depth at most `L`, and all `μ ∈ {0,1}^ℓ`:
(i) over all coins, `Pr[Dec(sk, Eval(evk, C, Enc(pk, μ_1), …, Enc(pk, μ_ℓ))) ≠ C(μ)]` is at most
`(L+1) Δ_cor(λ)` for a function `Δ_cor(λ) = 2^{-Ω(log² λ)}` that depends only on the template, not
on `L`, `C`, `ℓ` or `μ` (the proof gives `Δ_cor(λ) = (2Γ+4) e^{-8⌈log(λ+2)⌉²}`), and it is `0` on
the clear branch;
(ii) every output of `Eval` has exactly `4tν` bits, or one bit on the clear branch;
(iii) the running times are those of `lem:efficiency`.
The bound in (i) is negligible in `λ` for every polynomial `L`, `4tν = O(log^{θ+2} λ)`, and by
`lem:param-asymptotics` the clear branch occurs for only finitely many `λ`.

Lean uses the lane-circuit generators of L10′. The statement gives the proof's explicit
`Δ_cor(λ) = (2Γ+4) exp(-8v²)` with `v = ⌈log₂(λ+2)⌉`. L34 fixes the eventual upper bounds
`Δ_cor(λ) ≤ 2^{-(log₂ λ)²}` and `4tν ≤ 65536 · (log₂ λ)^{θ+2}`. The thresholds may depend on
the template. Negligibility ranges over polynomially bounded depth families, with arbitrary
circuit arity.

The width guarantee holds for every input list at an allowed depth, including when the ordinary
branch uses a dummy key. Clear-branch correctness has error zero, width one and empty secret key.
Dec's type is uniform in `L`. The secret key is two factors below `2^t` on the ordinary branch
(zeros for a dummy key). D2 encodes the structured key for machines with a tag and binary factors.
The wrapper for `thm:p1-levelled` uses fixed `t`-bit factors. The time claim is `EfficiencyBounds`
for one polynomial, with the tape input domain and prefix equivalence of `lem:efficiency`.
The setup tests hold eventually. -/
def thm_levelled_correct : Prop :=
  ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
  ∀ S : LevelledSetup, IsTemplate εD δ εL S.alpha S.theta S.delta' →
    IsLaneCircuitGenerator S.nandGen S.identGen →
  let Δcor : ℕ → ℝ := fun lam => (2 * (S.prm lam).Gamma + 4) * Real.exp (-8 * (logLam lam : ℝ) ^ 2)
  -- (i)
  ((∀ (lam L : ℕ) (C : Σ ℓ, Circuit nandSignature ℓ 1) (μ : Fin C.1 → Bool), C.2.depth ≤ L →
      ((S.correctnessError lam L C μ).succProbability : ℝ) ≤ (L + 1) * Δcor lam) ∧
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, Δcor lam ≤ (2 : ℝ) ^ (-(Real.logb 2 lam ^ 2))) ∧
  (∀ lam : ℕ, ¬ S.Tests lam → ∀ (L : ℕ) (C : Σ ℓ, Circuit nandSignature ℓ 1)
      (μ : Fin C.1 → Bool), C.2.depth ≤ L → (S.correctnessError lam L C μ).succProbability = 0) ∧
  (∀ L : ℕ → ℕ, PolynomiallyBounded L →
    ∀ (C : ℕ → Σ ℓ, Circuit nandSignature ℓ 1) (μ : ∀ lam, Fin (C lam).1 → Bool),
      (∀ lam, (C lam).2.depth ≤ L lam) →
      Negligible fun lam => (S.correctnessError lam (L lam) (C lam) (μ lam)).succProbability) ∧
  -- (ii)
  (∀ lam L : ℕ, ∀ keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support,
    ∀ C : Σ ℓ, Circuit nandSignature ℓ 1, C.2.depth ≤ L → ∀ cs : List (List Bool),
    ∀ c' ∈ (ProbComp.eval (DrawComp.run (S.eval lam keys.evk C cs))).support,
      (S.Tests lam → c'.length = 4 * (S.prm lam).t * (S.prm lam).nu) ∧
        (¬ S.Tests lam → c'.length = 1)) ∧
  (∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
    ((4 * (S.prm lam).t * (S.prm lam).nu : ℕ) : ℝ) ≤
      65536 * Real.logb 2 lam ^ ((S.theta : ℝ) + 2)) ∧
  -- strict form
  (∀ lam L : ℕ, ∀ keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support,
    (¬ S.Tests lam → keys.sk = .empty) ∧
    (S.Tests lam → ∃ p q : ℕ,
      keys.sk = .factors p q ∧ p < 2 ^ (S.prm lam).t ∧ q < 2 ^ (S.prm lam).t)) ∧
  -- (iii)
  (∃ p : Polynomial ℕ, S.EfficiencyBounds p) ∧
  -- the clear branch occurs for only finitely many `λ`
  (∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam)

end LevelledHE.Statements

end
