module

public import LevelledHE.Defs.Adversary
public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The two assumptions of `thm:p1-levelled`

`asm:dcr`, `asm:lpn` and `def:replacement-noise` are from paper-v2 prelims.tex at f8b6d4a6.

Both assumptions bound one adversary at a time, of size exponential in a power of the instance
size. The adversary is an `AdvisedTest` (`Defs/Adversary.lean`, decision L1): one fixed machine
with an advice word. Each assumption quantifies over the test first, then states the bound for
all sufficiently large sizes, with the threshold depending on the test (a machine chosen per size
could decide every instance by a table, and the assumptions would be false). Two things are
distinct here. The *threshold order* ("for every test there is `t₀`") is the reading of "for all
sufficiently large `t`, every circuit of size at most ..." for one fixed adversary. The *cost of
simulation* between the models is polynomial and goes both ways with a loss: a machine of `S`
steps unrolls to a circuit of about `S²` gates, and a circuit of size `S` needs about `S log S` bits
of advice to describe. So at a fixed exponent neither form of an assumption implies the other;
each implies the other with its exponent decreased by any positive amount (the polynomial loss is
absorbed by `x^{ε'} ≪ x^{ε}` for `ε' < ε`). Every exponent condition of `thm:p1-levelled` is strict, so the
theorem families resting on the two forms are equivalent (`CORRESPONDENCE.md`, D1). This
comparison is not proved in Lean.

The DCR experiments are cslib-frontier's: moduli are `BalancedModulus.Desc`, and the two input
laws are those of `dcrRealExperiment` and `dcrRandomExperiment` (a uniform `N`-th residue modulo
`N²`, against a uniform unit modulo `N²`). The LPN advantage is cslib-frontier's decision-LWE
advantage `LWE.advantage` over `ZMod r`, with a uniform secret and the noise law of `asm:lpn`.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### DCR with exponent `ε` (`asm:dcr`) -/

/-- Validity of a balanced-modulus description is decidable: it is a conjunction of decidable
conditions on the two factors. -/
instance (d : ℕ × ℕ) : Decidable (BalancedModulus.Valid d) :=
  decidable_of_iff
    (d.1.Prime ∧ d.2.Prime ∧ d.1 ≠ d.2 ∧ 2 < d.1 ∧ 2 < d.2 ∧ d.1.size = d.2.size)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- The ordered pairs `(p, q)` of distinct primes in `[2^(t-1), 2^t)`, as balanced-modulus
descriptions. cslib-frontier's `BalancedModulus.Valid` also asks that both primes be greater than
`2` (so odd) and of the same bit length; for `t ≥ 3` this holds for every pair of distinct primes
in the interval (`Sanity/Assumptions.lean`). At `t = 2` the interval `[2, 4)` has the distinct
primes `2, 3` but no valid pair, since `2` is excluded; the set is empty for `t ≤ 2`. -/
def dcrPairs (t : ℕ) : Finset BalancedModulus.Desc :=
  ((Finset.Ico (2 ^ (t - 1)) (2 ^ t)) ×ˢ (Finset.Ico (2 ^ (t - 1)) (2 ^ t))).subtype
    BalancedModulus.Valid

/-- A fixed valid description, `(5, 7)`, used only where `dcrPairs t` is empty (`t ≤ 2`). -/
def defaultDesc : BalancedModulus.Desc :=
  ⟨(5, 7), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The law of the modulus in `asm:dcr`**: `p` and `q` uniform and independent among the primes
in `[2^(t-1), 2^t)`, conditioned on `p ≠ q`; that is, `(p, q)` uniform among the ordered pairs of
distinct primes in the interval (for `t ≥ 3`). Where no valid balanced pair exists (`t ≤ 2`; at
`t = 2` the primes `2, 3` form no valid pair) the law is a fixed point, `(5, 7)`. Two primes exist
in the interval for every `t ≥ 3`, which is not proved here; for `t ≥ 64` it follows from
`lem:prime-counts`(a), and `asm:dcr` only speaks about all sufficiently large `t`, so the fixed
point never matters. -/
noncomputable def dcrModulusLaw (t : ℕ) : PMF BalancedModulus.Desc :=
  if h : (dcrPairs t).Nonempty then PMF.uniformOfFinset (dcrPairs t) h else PMF.pure defaultDesc

/-- The encoding of a DCR instance `(N, y)`: both numbers in binary (`encNat`). -/
abbrev encDCRInput : ℕ × ℕ ↪ List Bool := encProd encNat encNat

/-- The real input law of `asm:dcr`: `(N, [ρ^N]_{N²})` with `N = p q` from `dcrModulusLaw t` and
`ρ` uniform in `(ℤ/N²)ˣ`. These are the inputs of cslib-frontier's `dcrRealExperiment N`. -/
noncomputable def dcrReal (t : ℕ) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun ρ : (ZMod (d.modulus ^ 2))ˣ =>
      encDCRInput (d.modulus, ZMod.val ((ρ ^ d.modulus : (ZMod (d.modulus ^ 2))ˣ) :
        ZMod (d.modulus ^ 2)))

/-- The random input law of `asm:dcr`: `(N, ρ')` with `N` as in `dcrReal` and `ρ'` uniform in
`(ℤ/N²)ˣ`. These are the inputs of cslib-frontier's `dcrRandomExperiment N`. -/
noncomputable def dcrRandom (t : ℕ) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun d =>
    (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map fun ρ : (ZMod (d.modulus ^ 2))ˣ =>
      encDCRInput (d.modulus, ZMod.val (ρ : ZMod (d.modulus ^ 2)))

/-- The size and advantage exponent of `asm:dcr` at `t`: `(2t - 2)^{ε_D}`. The assumption bounds
tests of size at most `2^((2t-2)^{ε_D})` by the advantage `2^(-(2t-2)^{ε_D})`. -/
noncomputable def dcrExponent (εD : ℝ) (t : ℕ) : ℝ := (2 * (t : ℝ) - 2) ^ εD

/-- `asm:dcr` (paper-v2 prelims.tex at f8b6d4a6). For every advised test there is `t₀` such that for all
`t ≥ t₀` (and `t ≥ 3`) and every advice word: if the test has size at most `2^((2t-2)^{ε_D})` on the
inputs of the two experiments (advice and steps, `AdvisedTest.SizeAtMostOn`), then its advantage
between `dcrReal t` and `dcrRandom t` is at most `2^(-(2t-2)^{ε_D})`.

Paper: "For all sufficiently large `t`, every circuit `𝒜` of size at most `2^((2t-2)^{ε_D})`
satisfies `|Pr[𝒜(N, [ρ^N]_{N²}) = 1] - Pr[𝒜(N, ρ') = 1]| ≤ 2^(-(2t-2)^{ε_D})`." (The paper's
notation `ε_D` is its decision O29; earlier drafts wrote `ε`.) Circuits of size
`S` are read as one machine within `S` steps with at most `S` bits of advice (decision L1). -/
def DCRAssumption (εD : ℝ) : Prop :=
  ∀ D : AdvisedTest, ∃ t₀ : ℕ, ∀ t ≥ t₀, 3 ≤ t → ∀ a : List Bool,
    D.SizeAtMostOn t a ((dcrReal t).support ∪ (dcrRandom t).support)
        ((2 : ℝ) ^ dcrExponent εD t) →
      (D.advantage t a (dcrReal t) (dcrRandom t) : ℝ) ≤ (2 : ℝ) ^ (-dcrExponent εD t)

/-! ### Noise laws over `𝔽_r` -/

/-- The uniform law on the non-zero elements of `ZMod r` (a point mass at `0` if there are none,
which happens only for `r = 1`). -/
noncomputable def uniformNonzero (r : ℕ) [NeZero r] : PMF (ZMod r) :=
  if h : (Finset.univ.erase (0 : ZMod r)).Nonempty then PMF.uniformOfFinset _ h else PMF.pure 0

/-- A rate in `ℝ`, read as a probability: clamped to `[0, 1]`. -/
noncomputable def rate (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

/-- **One coordinate of the noise of `asm:lpn`** at rate `η`: `0` with probability `1 - η`, and
uniform in `𝔽_r ∖ {0}` otherwise (cslib-frontier's biased coin `PMF.coin`; rates outside
`[0, 1]` are clamped). -/
noncomputable def lpnNoise (r : ℕ) [NeZero r] (η : ℝ) : PMF (ZMod r) :=
  (PMF.coin (rate η)).bind fun nonzero =>
    if nonzero then uniformNonzero r else PMF.pure 0

/-- `def:replacement-noise` (paper-v2 prelims.tex at f8b6d4a6). The law `𝒟_τ` on `𝔽_r` is `0`
with probability `1 - τ` and uniform in
`𝔽_r`, zero included, with probability `τ` (rates outside `[0, 1]` are clamped). The vector law
`𝒟_τ^d` is `PMF.pi fun _ : Fin d => replacementNoise r τ`. The paper's identity "whenever
`η ≤ 1 - 1/r`, the noise of `asm:lpn` has law `𝒟_τ` with `τ = rη/(r-1) ≤ 1`" is proved in
`Lib/Assumptions/Noise.lean` for `r ≥ 2` and `0 ≤ η ≤ 1 - 1/r` (that is, `rη/(r-1) ≤ 1`).
At `r = 3` and `η = 1`, `τ = 3/2` is clamped to `1`, and `𝒟_1` has mass
`1/3` at `0`, while the noise of `asm:lpn` has mass `0` there. -/
noncomputable def replacementNoise (r : ℕ) [NeZero r] (τ : ℝ) : PMF (ZMod r) :=
  (PMF.coin (rate τ)).bind fun replaced =>
    if replaced then PMF.uniformOfFintype (ZMod r) else PMF.pure 0

/-! ### Dense low-noise LPN over small prime fields (`asm:lpn`) -/

/-- The encoding of an LPN instance `(A, b)` with `A ∈ 𝔽_r^{m×n}` and `b ∈ 𝔽_r^m`: the matrix row
by row and then the vector, every entry as its least representative in binary
(cslib-frontier's `encZModMatrix` and `encZModVec`). The prime `r` is not part of the word. -/
abbrev encLPNInput (r m n : ℕ) : Matrix (Fin m) (Fin n) (ZMod r) × (Fin m → ZMod r) ↪ List Bool :=
  encProd (encZModMatrix m n r) (encZModVec m r)

/-- `asm:lpn` (paper-v2 prelims.tex at f8b6d4a6). For every advised test and every polynomial
`m` with natural coefficients
(`Polynomial ℕ`) there is `n₀` such that for all `n ≥ n₀`,
every odd prime `r ≤ log² n` and every advice word: if the test has size at most `2^(n^{ε_L})` on the
encoded instances `(A, b) ∈ 𝔽_r^{m(n)×n} × 𝔽_r^{m(n)}`, then its advantage in telling
`(A, A s + e)` from `(A, u)` is at most `1/2`. Here `A`, `s`, `u` are uniform and `e` has
independent coordinates of law `lpnNoise r (n^(-δ))`; the advantage is cslib-frontier's
decision-LWE advantage `LWE.advantage` over `ZMod r`.

Paper: "For every polynomial `m = m(n)` and all sufficiently large `n`, for every odd prime
`r ≤ log² n`, every circuit `𝒜` of size at most `2^(n^{ε_L})` satisfies
`|Pr[𝒜(A, A s + e) = 1] - Pr[𝒜(A, u) = 1]| ≤ 1/2`." The quantifier order "for every
polynomial `m` there is `n₀`" is the paper's decision C1; circuits are read as advised tests
(decision L1). The paper does not say which coefficients its polynomial `m` has; here they are
natural numbers, which covers every sample count the proof uses (`(2n)^8`). A natural-valued sample
function of polynomial growth, such as `n(n-1)/2`, is not of this form, but it is dominated by one
that is, and a test can be given the smaller row count as advice and discard the extra rows, at a
polynomial cost absorbed by any slack in the exponent. The paper's notation `ε_L` (decision O29)
was `c` in earlier drafts.

No claim is made that the conjunction of `asm:dcr` and `asm:lpn` is consistent for every choice of
exponents: for some choices each is false (gate 1a external audit, group 1, note 11, gives exclusions
for `ε_D ≥ 1` and for `ε_L > 1 - δ`); `thm:p1-levelled` is conditional on both. -/
def LPNAssumption (εL δ : ℝ) : Prop :=
  ∀ D : AdvisedTest, ∀ m : Polynomial ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (r : ℕ) [NeZero r], r.Prime → r ≠ 2 → (r : ℝ) ≤ Real.logb 2 n ^ 2 →
    ∀ a : List Bool,
      D.SizeAtMostOn n a (Set.range (encLPNInput r (m.eval n) n)) ((2 : ℝ) ^ ((n : ℝ) ^ εL)) →
      (LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod r))
          (PMF.pi fun _ : Fin (m.eval n) => lpnNoise r ((n : ℝ) ^ (-δ)))
          (fun A b => D.run ((n, a), encLPNInput r (m.eval n) n (A, b))) : ℝ) ≤ 1 / 2

end LevelledHE

end
