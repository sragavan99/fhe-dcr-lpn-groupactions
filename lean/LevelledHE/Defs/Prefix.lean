module

public import LevelledHE.Defs.Assumptions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The prefix experiment, random matrices of full rank, and the support test

The prefix experiment and `lem:column-test`, `lem:support-test`,
`lem:compression-variance`, and `lem:batch-reuse` are in paper-v2
app_amplification.tex at f8b6d4a6. The syndrome form `lem:syndrome` and
the nonzero probability `τ̄` are in paper-v2 p1_security.tex at f8b6d4a6.
`def:replacement-noise` is in paper-v2 prelims.tex at f8b6d4a6.

Over `𝔽_r = ZMod r`, the security proof works with the following objects; each is defined below.

- `replacementNoiseVec r τ d`: the law `𝒟_τ^d` of `def:replacement-noise` on `𝔽_r^d`, and
  `tauBar r τ = (1 - 1/r) τ`, the probability that a coordinate of law `𝒟_τ` is non-zero when
  `0 ≤ τ ≤ 1` (the paper's domain; the noise clamps other rates to `[0, 1]`, `tauBar` does not).
- `uniformRankMatrix r a b k`: the uniform law on the `a × b` matrices of rank `k` (the paper's
  "uniform among the `k × k'` matrices of rank `k`", and "uniform conditioned on rank `k`").
- `leftKernel A`, `IsLeftKernelBasis G A` and `leftKernelBasisLaw r k A`: the left kernel
  `{g : g A = 0}` of a matrix, the ordered bases of it written as the rows of a matrix `G`, and the
  uniform law on these ordered bases (`lem:syndrome`(b)).
- `PrefixTest r d₀ d`: "a circuit with random coins that maps `𝔽_r^{d₀×d} × 𝔽_r^{d₀}` to `{0,1}`",
  as a Markov kernel to `Bool`; `accStar`, `acc`, `gap`, `IsRevealing`, `IsLight`, `replaceCol` (the
  matrix `X^{(i)}`) and `accCol` (`acc_i`) of the prefix experiment.
- `supportTest`: the procedure of `lem:support-test`, as a probabilistic program with output in
  `Option (𝔽_r^d)`, `none` standing for `⊥`.
- `reusedWord r d m e`: the law of the word `f = (ϖ_𝔦 e_{i_𝔦})_𝔦` of `lem:batch-reuse`.

The paper fixes `d₀ = 2n+1` and `d = 4n+1`; the definitions take general dimensions, and the
statements in `LevelledHE/Statements/` instantiate them.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open scoped Matrix

/-! ### Replacement noise on vectors -/

/-- **The law `𝒟_τ^d`** (`def:replacement-noise`, prelims.tex): a vector in `𝔽_r^d` with
independent coordinates of law `𝒟_τ` (`replacementNoise`). -/
noncomputable def replacementNoiseVec (r : ℕ) [NeZero r] (τ : ℝ) (d : ℕ) : PMF (Fin d → ZMod r) :=
  PMF.pi fun _ : Fin d => replacementNoise r τ

/-- **`τ̄ = (1 - 1/r) τ`** (p1_security.tex, "Replacement noise"): for a legal rate
`0 ≤ τ ≤ 1` (`prelims.tex`, `def:replacement-noise`), the probability that a coordinate of law `𝒟_τ`
is non-zero. It is the bare formula for every real `τ`: `replacementNoise` clamps its rate to
`[0, 1]`, so outside that interval the two disagree (at `r = 3`, `τ = 2`: `τ̄ = 4/3`, while the
noise is non-zero with probability `2/3`). The statements that use `tauBar` use legal rates. -/
noncomputable def tauBar (r : ℕ) (τ : ℝ) : ℝ := (1 - 1 / (r : ℝ)) * τ

/-! ### Uniform matrices of a given rank -/

/-- **The uniform law on the `a × b` matrices of rank `k`** over `𝔽_r` (`lem:syndrome` and
`lem:compression-variance`). It is also the
law of a uniform `a × b` matrix conditioned on having rank `k` (`uniformRankMatrix_eq_filter` in
`Sanity/Prefix.lean`). When there is no such matrix (for prime `r`, when `k > min a b`) it is the
point mass at `0`; the statements only use it when such matrices exist. -/
noncomputable def uniformRankMatrix (r : ℕ) [NeZero r] (a b k : ℕ) :
    PMF (Matrix (Fin a) (Fin b) (ZMod r)) :=
  if h : (Finset.univ.filter fun M : Matrix (Fin a) (Fin b) (ZMod r) => M.rank = k).Nonempty then
    PMF.uniformOfFinset _ h
  else PMF.pure 0

/-! ### Left kernels and their ordered bases -/

/-- **The left kernel** `{g ∈ 𝔽_r^{1×d} : g A = 0}` of a `d × n` matrix `A` (`lem:syndrome`),
with row vectors written as `Fin d → ZMod r` and `g A` as `Matrix.vecMul g A`. -/
noncomputable def leftKernel {r d n : ℕ} (A : Matrix (Fin d) (Fin n) (ZMod r)) :
    Submodule (ZMod r) (Fin d → ZMod r) :=
  LinearMap.ker A.vecMulLinear

/-- The rows `G 0, …, G (k-1)` of a `k × d` matrix `G` form an **ordered basis of the left kernel**
of `A`: they are linearly independent and span `leftKernel A`. -/
def IsLeftKernelBasis {r k d n : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (A : Matrix (Fin d) (Fin n) (ZMod r)) : Prop :=
  LinearIndependent (ZMod r) (fun i => G i) ∧
    Submodule.span (ZMod r) (Set.range fun i => G i) = leftKernel A

open Classical in
/-- **A uniformly random ordered basis of the left kernel** of `A`, as a `k × d` matrix whose rows
are the basis (`lem:syndrome`(b), with `k = 3n+1`): the uniform law on the matrices `G`
with `IsLeftKernelBasis G A`. When there is none (the left kernel does not have dimension `k`) it
is the point mass at `0`; `lem:syndrome`(b) only uses it when `rank A = n`, so that the dimension
is `d - n = k`. -/
noncomputable def leftKernelBasisLaw (r : ℕ) [NeZero r] (k : ℕ) {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) (ZMod r)) : PMF (Matrix (Fin k) (Fin d) (ZMod r)) :=
  if h : (Finset.univ.filter fun G : Matrix (Fin k) (Fin d) (ZMod r) =>
      IsLeftKernelBasis G A).Nonempty then
    PMF.uniformOfFinset _ h
  else PMF.pure 0

/-! ### The prefix experiment -/

/-- **A test in the prefix experiment** (app_amplification.tex, "The prefix experiment"): "a
circuit `𝒜` with random coins that maps `𝔽_r^{d₀×d} × 𝔽_r^{d₀}` to `{0,1}`". The lemmas that use it
are information-theoretic, so it is an arbitrary randomized map: for each input `(B, y)`, the law
`A B y` of its output, with `true` for `1`. Each application is a run with fresh coins. -/
abbrev PrefixTest (r d₀ d : ℕ) : Type :=
  Matrix (Fin d₀) (Fin d) (ZMod r) → (Fin d₀ → ZMod r) → PMF Bool

/-- A word `f ∈ 𝔽_r^d` is **light** if `wt(f) ≤ d/4`, where `wt(f)` (Mathlib's `hammingNorm`) is
the number of non-zero coordinates ("The prefix experiment"). -/
def IsLight {r d : ℕ} (f : Fin d → ZMod r) : Prop :=
  (hammingNorm f : ℝ) ≤ (d : ℝ) / 4

variable {r d₀ d : ℕ} [NeZero r]

/-- **`acc_* = Pr[𝒜(B, u) = 1]`**, with `B` uniform in `𝔽_r^{d₀×d}` and `u` uniform in `𝔽_r^{d₀}`,
independent, over `B`, `u` and the coins of `𝒜` ("The prefix experiment"). -/
noncomputable def accStar (A : PrefixTest r d₀ d) : ℝ :=
  (((PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
    (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind fun u => A B u) true).toReal

/-- **`acc(f) = Pr[𝒜(B, B f) = 1]`** for a fixed word `f ∈ 𝔽_r^d`, with `B` uniform in
`𝔽_r^{d₀×d}`, over `B` and the coins of `𝒜` ("The prefix experiment"). -/
noncomputable def acc (A : PrefixTest r d₀ d) (f : Fin d → ZMod r) : ℝ :=
  (((PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
    A B (B *ᵥ f)) true).toReal

/-- **The gap of `𝒜`** in the prefix experiment with noise rate `τ`:
`|E_{f ∼ 𝒟_τ^d} acc(f) - acc_*|`, the expectation written as a sum over `𝔽_r^d`. -/
noncomputable def gap (A : PrefixTest r d₀ d) (τ : ℝ) : ℝ :=
  |∑ f, (replacementNoiseVec r τ d f).toReal * acc A f - accStar A|

/-- A word `f ∈ 𝔽_r^d` is **revealing** at `γ` if `|acc(f) - acc_*| ≥ γ/2`
("The prefix experiment"). -/
def IsRevealing (A : PrefixTest r d₀ d) (γ : ℝ) (f : Fin d → ZMod r) : Prop :=
  γ / 2 ≤ |acc A f - accStar A|

/-- **The law of `X^{(i)}`**: the matrix `X` with its `i`-th column replaced by an independent
uniform column ("The prefix experiment"; Mathlib's `Matrix.updateCol`). -/
noncomputable def replaceCol {a : ℕ} (X : Matrix (Fin a) (Fin d) (ZMod r)) (i : Fin d) :
    PMF (Matrix (Fin a) (Fin d) (ZMod r)) :=
  (PMF.uniformOfFintype (Fin a → ZMod r)).map fun c => X.updateCol i c

/-- **`acc_i(f) = Pr[𝒜(B^{(i)}, B f) = 1]`** ("The prefix experiment"), with `B` uniform in
`𝔽_r^{d₀×d}`, over `B`, the new column of `B^{(i)}` and the coins of `𝒜`. -/
noncomputable def accCol (A : PrefixTest r d₀ d) (i : Fin d) (f : Fin d → ZMod r) : ℝ :=
  (((PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
    (replaceCol B i).bind fun B' => A B' (B *ᵥ f)) true).toReal

/-! ### The support test (`lem:support-test`) -/

/-- **One experiment of the support test for the coordinate `i`**, on the input `(G, y)` with
`G ∈ 𝔽_r^{k×d}` and `y ∈ 𝔽_r^k` (in the lemma `k = 3n+1` and `y = G f`): draw `M` uniform among the
`d₀ × k` matrices of rank `d₀` and run `𝒜` on `((M G)^{(i)}, M y)`. The law of its output. When
`d₀ > k` there is no such `M` and `M` is the zero matrix (`uniformRankMatrix`); the lemma has
`d₀ = 2n+1 ≤ 3n+1 = k`. -/
noncomputable def supportTestExperiment {k : ℕ} (A : PrefixTest r d₀ d)
    (G : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) (i : Fin d) : PMF Bool :=
  (uniformRankMatrix r d₀ k d₀).bind fun M =>
    (replaceCol (M * G) i).bind fun X => A X (M *ᵥ y)

/-- The **fraction of runs that output `1`** among `κ` recorded outputs (`0` when `κ = 0`, by
division by zero; the lemma has `κ ≥ 1`). -/
noncomputable def fractionTrue {κ : ℕ} (o : Fin κ → Bool) : ℝ :=
  ((Finset.univ.filter fun j => o j = true).card : ℝ) / κ

/-- **The set `Ŝ = {i : |â_i - â_*| ≤ γ/4}`** of the support test, from the recorded outputs
`o i j` of the `j`-th experiment for the coordinate `i`, with `â_i = fractionTrue (o i)`. -/
noncomputable def supportEstimate {κ : ℕ} (γ aStar : ℝ) (o : Fin d → Fin κ → Bool) :
    Finset (Fin d) :=
  Finset.univ.filter fun i => |fractionTrue (o i) - aStar| ≤ γ / 4

open Classical in
/-- **The last step of the support test**: if `|Ŝ| ≤ d/4`, the columns of `G` indexed by `Ŝ` are
linearly independent, and `y` lies in their span, output the unique `f'` supported on `Ŝ` with
`G f' = y` (as `some f'`); otherwise output `⊥` (as `none`). Under the three conditions such an `f'`
exists and is unique, so `Classical.epsilon` picks it. -/
noncomputable def supportTestDecode {k : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (S : Finset (Fin d)) : Option (Fin d → ZMod r) :=
  if (S.card : ℝ) ≤ (d : ℝ) / 4 ∧
      LinearIndependent (ZMod r) (fun j : S => fun a => G a j) ∧
      y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) then
    some (Classical.epsilon fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
  else none

/-- **The support test** of `lem:support-test`, with parameters `𝒜`, `κ` and `γ`, on the input
`(G, y, â_*)` (the lemma runs it on `y = G f`). For each `i ∈ [d]`, run `κ` independent experiments
(`supportTestExperiment`: a fresh `M` of rank `d₀`, a fresh replacement column and fresh coins of
`𝒜` each); let `â_i` be the fraction of them that output `1`, let `Ŝ = {i : |â_i - â_*| ≤ γ/4}`, and
finish with `supportTestDecode`. The law of the output, `none` standing for `⊥`. -/
noncomputable def supportTest {k : ℕ} (A : PrefixTest r d₀ d) (κ : ℕ) (γ aStar : ℝ)
    (G : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) : PMF (Option (Fin d → ZMod r)) :=
  (PMF.pi fun i : Fin d => PMF.pi fun _ : Fin κ => supportTestExperiment A G y i).map fun o =>
    supportTestDecode G y (supportEstimate γ aStar o)

/-! ### Reuse of one batch (`lem:batch-reuse`) -/

/-- **The word seen by one trial** of the amplifier, for a fixed noise vector `e ∈ 𝔽_r^m`
(`lem:batch-reuse`): "draw an ordered tuple `(i_1, …, i_d)` of distinct indices
in `{1, …, m}`, uniform among all such tuples, and `ϖ_1, …, ϖ_d` uniform in `𝔽_r ∖ {0}`, such that
the tuple, as one random variable, and the `d` multipliers `ϖ_𝔦` are mutually independent; let
`f = (ϖ_𝔦 e_{i_𝔦})_{1 ≤ 𝔦 ≤ d}`": a uniform embedding `Fin d ↪ Fin m` (the ordered tuple), then a
product of `d` laws `uniformNonzero` (the multipliers, written `ξ` below), so that the tuple and the
`d` multipliers are mutually independent. When `d > m` there are no distinct indices, and the law
is the point mass at `0`; the lemma's hypotheses give `d ≤ m`. -/
noncomputable def reusedWord (r : ℕ) [NeZero r] (d m : ℕ) (e : Fin m → ZMod r) :
    PMF (Fin d → ZMod r) :=
  if h : d ≤ m then
    haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
    (PMF.uniformOfFintype (Fin d ↪ Fin m)).bind fun idx =>
      (PMF.pi fun _ : Fin d => uniformNonzero r).map fun ξ l => ξ l * e (idx l)
  else PMF.pure 0

end LevelledHE

end
