module

public import LevelledHE.Defs.Prefix
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# `lem:syndrome`: the syndrome form

`lem:syndrome`, paper-v2 p1_security.tex at f8b6d4a6.

The lemma takes every prime `r` and dimension `n ≥ 1`, with `d = 4n+1`.
`Ã` is a `d × n` matrix. "Uniform conditioned on
`rank Ã = n`" is the uniform law on the `d × n` matrices of rank `n` (`uniformRankMatrix`); a
"uniformly random ordered basis of the left kernel" is `leftKernelBasisLaw` (the rows of `G` are
the basis). Statistical distance is cslib-frontier's `CloseTo` (all events, the total variation
distance), with the real bound mapped to `ℝ≥0∞` by `ENNReal.ofReal`.

In (d) the independent uniform vectors form a uniform family
`Fin k → Fin k' → ZMod r`.
-/

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Probability LevelledHE
open scoped Matrix

/-- `lem:syndrome`, paper-v2 p1_security.tex at f8b6d4a6. Let `r` be prime and `n ≥ 1`, with
`d = 4n+1`. Let `Ã` be uniform in `𝔽_r^{d×n}`, and let `s ∈ 𝔽_r^n` and `f ∈ 𝔽_r^d` be fixed.
(a) `Pr[rank Ã < n] ≤ r^{-3n}`.
(b) Conditional on `rank Ã = n`, let `G ∈ 𝔽_r^{(3n+1)×d}` be a uniformly random ordered basis of
the left kernel `{g ∈ 𝔽_r^{1×d} : g Ã = 0}`. Then `G` is uniform among the `(3n+1) × d` matrices of
rank `3n+1`, and `G(Ã s + f) = G f`.
(c) For `k ≤ d`, a uniform `k × d` matrix of rank `k` is within statistical distance
`r^{k-d}/(r-1)` of a uniform `k × d` matrix.
(d) For positive integers `k ≤ k'`, `k` independent uniform vectors in `𝔽_r^{k'}` are linearly
dependent with probability at most `r^{k-k'}/(r-1)`.

In (b), the first claim is about the law of `G` (with `Ã` drawn conditionally on `rank Ã = n`):
it is the law `uniformRankMatrix r (3n+1) d (3n+1)`. The identity holds for every `Ã` of rank `n`
and every `G` that the procedure can output (the support of `leftKernelBasisLaw`), for all `s`
and `f`. -/
def lem_syndrome : Prop :=
  ∀ (r : ℕ) [Fact r.Prime] (n : ℕ), 1 ≤ n →
    -- (a)
    Pr[PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)), {A | A.rank < n}] ≤
        (r : ℝ) ^ (-(3 * (n : ℤ))) ∧
    -- (b)
    ((uniformRankMatrix r (4 * n + 1) n n).bind (fun A => leftKernelBasisLaw r (3 * n + 1) A) =
        uniformRankMatrix r (3 * n + 1) (4 * n + 1) (3 * n + 1) ∧
      ∀ (s : Fin n → ZMod r) (f : Fin (4 * n + 1) → ZMod r)
        (A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)), A.rank = n →
        ∀ G ∈ (leftKernelBasisLaw r (3 * n + 1) A).support, G *ᵥ (A *ᵥ s + f) = G *ᵥ f) ∧
    -- (c)
    (∀ k : ℕ, k ≤ 4 * n + 1 →
      CloseTo (uniformRankMatrix r k (4 * n + 1) k)
        (PMF.uniformOfFintype (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)))
        (ENNReal.ofReal ((r : ℝ) ^ ((k : ℤ) - (4 * (n : ℤ) + 1)) / ((r : ℝ) - 1)))) ∧
    -- (d)
    ∀ k k' : ℕ, 0 < k → k ≤ k' →
      Pr[PMF.uniformOfFintype (Fin k → Fin k' → ZMod r),
          {v | ¬ LinearIndependent (ZMod r) v}] ≤
        (r : ℝ) ^ ((k : ℤ) - k') / ((r : ℝ) - 1)

end LevelledHE.Statements

end
