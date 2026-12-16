module

public import LevelledHE.Defs.G.Params
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace LevelledHE.Statements

open G Filter Asymptotics

/-- `lem:g-sizes`, paper-v3 g_read.tex at 42f397fa. The finite bounds hold on the grids
at every positive bit length. Part (b) uses `H = 1 + 2 · ϖ_r · j` for the exponent and
degree formulas. The asymptotics refer to the scheme's parameter functions. -/
def lem_g_sizes : Prop :=
  (∀ (p : Grid), 1 ≤ p.b →
    -- (a)
    p.r ≤ 14 + p.j ∧ p.lastPrime ≤ 32 * p.r ^ 2 ∧ p.primes.sum ≤ 32 * p.r ^ 3 ∧
    p.Q < 2 ^ 14 * p.b * p.lastPrime ∧
    4096 * Real.sqrt p.r ≤ (p.U : ℝ) ∧ (p.U : ℝ) < 8192 * Real.sqrt p.r ∧
    -- (b)
    (let z := 1 + 2 * p.lastPrime * p.j
     ∀ i, 1 ≤ i → i ≤ p.c * p.U →
       p.kappa i = (p.E + 1) * z ^ (i - 1) ∧ p.j * p.degree i = (p.E + 1) * (z ^ i - 1)) ∧
    Real.logb 2 p.J ≤ (p.j * p.g : ℕ) ∧
    -- (c)
    (24 ≤ p.b → (p.primes.sum : ℝ) / (2 : ℝ) ^ (p.b ^ 2) ≤ 1 / 1000)) ∧
  -- (d)
  let v : ℕ → ℝ := fun lam => (G.params lam).v
  let logv : ℕ → ℝ := fun lam => Real.logb 2 (v lam)
  let j : ℕ → ℝ := fun lam => (G.params lam).j
  let jg : ℕ → ℝ := fun lam => ((G.params lam).j * (G.params lam).g : ℕ)
  let logjg : ℕ → ℝ := fun lam => Real.logb 2 (jg lam)
  let expSmall := fun (f : ℕ → ℝ) => (fun lam => Real.logb 2 (f lam)) =o[atTop] v
  (j =Θ[atTop] fun lam => logv lam ^ (3 / 2 : ℝ)) ∧
  ((fun lam => ((G.params lam).W : ℝ)) =O[atTop] fun lam => j lam * Real.logb 2 (j lam)) ∧
  (logjg =O[atTop] fun lam => Real.sqrt (j lam) * Real.logb 2 (j lam)) ∧
  (logjg =O[atTop] fun lam => logv lam ^ (3 / 4 : ℝ) * Real.logb 2 (logv lam)) ∧
  (logjg =o[atTop] logv) ∧
  (∀ ε : ℝ, 0 < ε → jg =o[atTop] fun lam => v lam ^ ε) ∧
  expSmall (fun lam => (2 : ℝ) ^ (G.params lam).W) ∧ expSmall (fun lam => (G.params lam).J) ∧
  expSmall (fun lam => (G.params lam).b) ∧ expSmall (fun lam => (G.params lam).Q) ∧
  expSmall (fun lam => (G.params lam).U) ∧ expSmall (fun lam => (G.params lam).lastPrime) ∧
  expSmall (fun lam => let p := G.params lam; p.kappa (p.c * p.U)) ∧
  expSmall (fun lam => (G.params lam).g)

end LevelledHE.Statements
