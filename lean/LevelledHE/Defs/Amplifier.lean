module

public import LevelledHE.Defs.Prefix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The amplifier (`cons:amplifier`) and the prefix experiment on encoded inputs

`cons:amplifier` and `lem:amplification`, paper-v2 app_amplification.tex at f8b6d4a6.
The implemented-draw estimate uses `app:sampling`, paper-v2 app_primes.tex at f8b6d4a6.

**The amplifier as a probabilistic program.** `amplifier r n τ_η τ γ 𝒜` is the circuit `ℬ` of
`cons:amplifier`, step by step, with **exact draws and coins**: its output law on the input
`(A, o)`, with the test `𝒜` of the prefix experiment given as a randomized map (`PrefixTest`, a
function argument, run with fresh coins at every call). The paper analyses every reduction with
exact draws and coins and adds the cost of the implemented ones at the end ("Sampling in
reductions"; `lem:amplifier-size`: "on every input, each acceptance probability of `ℬ` is within
`2|ℬ|2^{-n}` of its value with exact draws and coins"); the machine that realises `ℬ` with fair
coins is the object of `lem:amplifier-size` and `lem:amplification`, which ask exactly this
closeness of it, pointwise on every input.

The steps, as the paper gives them (`d = 4n+1`, `d₀ = 2n+1`, `m = (2n)^8`, `𝖳 = ⌈16/γ⌉`):
- **Top-up** (`topUpRate`): "add to every entry of `o` independent noise of law
  `𝒟_{(τ-τ_η)/(1-τ_η)}`, implemented as a coin with the last hardwired integer as its cutoff (its
  bias rounded down to a multiple of `2^{-n}`, as in the paragraph on sampling in reductions) and,
  if it comes up `1`, a uniform element of `𝔽_r`". The result is `o'`. The program uses the exact
  bias `(τ-τ_η)/(1-τ_η)`. The implemented coin compares `n` fair bits with the cutoff
  `⌊2^n (τ-τ_η)/(1-τ_η)⌋` (`ampTopUpCutoff`), so its bias is the exact one rounded down to a
  multiple of `2^{-n}` (`ampTopUpCutoff_spec` in `Sanity/Amplifier.lean`).
- **Reference** (`referenceRun`, `referenceEstimate`): run `𝒜` on `𝖪` independent uniform pairs
  `(B, u)`; `â_*` is the fraction of runs that output `1`.
- **Trials** (`amplifierTrial`, `trialDraw`, `trialCandidate`): `𝖳` trials, each with fresh coins:
  independent given the input matrix `A`, the topped-up labels `o'` and the shared estimate
  `â_*`. A trial draws "an
  ordered tuple `(i_1, …, i_d)` of distinct indices in `{1, …, m}`, uniform among all such tuples
  (its `𝔦`-th entry as a uniform element of the `m-𝔦+1` indices not drawn before), and
  `ϖ_1, …, ϖ_d` uniform in `𝔽_r ∖ {0}`, the tuple and the multipliers independent" (`trialDraw`, the
  draw of `reusedWord`, so that the trial's noise word has law `reusedWord`); forms `Ã` (rows
  `ϖ_𝔦 a_{i_𝔦}^⊤`) and `õ` (entries `ϖ_𝔦 o'_{i_𝔦}`); ends if `rank Ã < n`; otherwise draws a
  uniformly random ordered basis `G` of the left kernel of `Ã` (`leftKernelBasisLaw`), runs the
  support test (`supportTest`, with `𝖪` experiments for each coordinate) on `(G, G õ, â_*)`, and
  records the solution `s'` of `Ã s' = õ - f'` as a candidate if the test outputs a word `f'` and
  the system has a solution. For planted labels `o' = A s + e'` the support test sees only the
  syndrome `G õ = G f` of the trial's noise word (`G Ã = 0`: the secret cancels), while the solve
  and the validation still use the labels themselves.
- **Validation** (`IsValidCandidate`): output `1` if some candidate agrees with at least `m/2`
  labels `o'_i`, and `0` otherwise.

**The hardwired integers.** The paper's circuit `ℬ` "has hardwired `r`, `n`, the circuit `𝒜`,
and the integers `m`, `𝖪`, `𝖳`, `⌊𝖪γ/4⌋` and `⌊2^n(τ-τ_η)/(1-τ_η)⌋`; the real numbers `τ_η`, `τ`
and `γ` enter it only through these integers": `ampSamples n`, `ampReps n γ`, `ampTrials γ`,
`ampThreshold n γ` and `ampTopUpCutoff n τ_η τ`. The program is the same law: `𝖪 â_i` and `𝖪 â_*`
are integers, so the support test's comparison `|â_i - â_*| ≤ γ/4` is the integer comparison
`|𝖪 â_i - 𝖪 â_*| ≤ ⌊𝖪γ/4⌋` (`supportEstimate_eq_threshold` in `Sanity/Amplifier.lean`); the
top-up uses the exact coin, as the paper's analysis does. The advice for the machine `ℬ` in
`lem:amplifier-size` and `lem:amplification` depends on `τ_η`, `τ` and `γ` through the named
integer repetitions, trials, threshold and cutoff. The sample count is determined by `n`.

**The ordered basis.** The paper "computes a basis of the left kernel of `Ã` by Gaussian
elimination and multiplies it on the left by a uniform invertible `(3n+1)×(3n+1)` matrix, which
gives a uniformly random ordered basis". The program draws `G` from the uniform law on the ordered
bases of the left kernel (`leftKernelBasisLaw`), which is the law of that product: the invertible
matrices act simply transitively on the ordered bases of a fixed subspace, so the product of any
fixed basis with a uniform invertible matrix is uniform among them. Which basis the elimination
computes is not observable in the law. A machine realising `ℬ` computes a basis and multiplies it
by an (implemented) uniform invertible matrix.

**The ordered tuple.** The program draws the tuple as a uniform embedding `Fin d ↪ Fin m` (uniform
among all ordered tuples of distinct indices), independent of the multipliers; the paper's
sequential description (each entry uniform among the indices not drawn before) gives this law
(`seqTwoIndices_eq` in `Sanity/Amplifier.lean`, at `d = 2`, `m = 3`).

**The prefix experiment on encoded inputs.** The tests of the security lemmas are machines with
advice (decision L1). `AdvisedTest.prefixTest` reads an advised test at size `k` with advice `a`
as a test of the prefix experiment (`PrefixTest`), on inputs encoded by `encPrefixInput` (the
layout of an LPN instance). `prefixRealWord` and `prefixRandomWord` are the laws of the encoded
inputs `(B, B f)` with `f ∼ 𝒟_τ^d` and `(B, u)`; a test's advantage between them is the gap of
its prefix test (`advantage_prefixWords_eq_gap` in `Sanity/Amplifier.lean`).
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped Matrix

/-! ### The prefix experiment on encoded inputs -/

/-- The encoding of an input `(B, y)` of the prefix experiment, `B ∈ 𝔽_r^{d₀×d}` and `y ∈ 𝔽_r^{d₀}`:
the layout of an LPN instance (`encLPNInput`), the matrix row by row and then the vector, every
entry as its least representative in binary. The prime `r` is not part of the word. -/
abbrev encPrefixInput (r d₀ d : ℕ) :
    Matrix (Fin d₀) (Fin d) (ZMod r) × (Fin d₀ → ZMod r) ↪ List Bool :=
  encLPNInput r d₀ d

/-- **An advised test as a test of the prefix experiment** (paper-v2 app_amplification.tex,
`app:amp-prefix`). The output law of `D` at size `k` with advice `a` (decision L1) on the encoded
input `(B, y)` represents the paper's randomized map from `𝔽_r^{d₀×d} × 𝔽_r^{d₀}` to `{0,1}`. -/
noncomputable def AdvisedTest.prefixTest (D : AdvisedTest) (k : ℕ) (a : List Bool) (r d₀ d : ℕ) :
    PrefixTest r d₀ d :=
  fun B y => ProbComp.eval (D.atSize k a (encPrefixInput r d₀ d (B, y)))

/-- **The real input law of the prefix experiment**, encoded (paper-v2 app_amplification.tex,
`app:amp-prefix`). The input is `(B, B f)` with `B` uniform in `𝔽_r^{(2n+1)×(4n+1)}` and independent
of `f` of law `𝒟_τ^{4n+1}`. -/
noncomputable def prefixRealWord (r n : ℕ) [NeZero r] (τ : ℝ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r))).bind fun B =>
    (replacementNoiseVec r τ (4 * n + 1)).map fun f =>
      encPrefixInput r (2 * n + 1) (4 * n + 1) (B, B *ᵥ f)

/-- **The uniform input law of the prefix experiment**, encoded: `(B, u)` with `B` uniform in
`𝔽_r^{(2n+1)×(4n+1)}` and `u` uniform in `𝔽_r^{2n+1}`, independent. -/
noncomputable def prefixRandomWord (r n : ℕ) [NeZero r] : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r))).bind fun B =>
    (PMF.uniformOfFintype (Fin (2 * n + 1) → ZMod r)).map fun u =>
      encPrefixInput r (2 * n + 1) (4 * n + 1) (B, u)

/-! ### The parameters of the amplifier and its hardwired integers -/

/-- **`m = (2n)^8`**, the number of LPN samples that the amplifier reads (`cons:amplifier`); one of
the hardwired integers of `ℬ`. -/
def ampSamples (n : ℕ) : ℕ := (2 * n) ^ 8

/-- **The number of trials `𝖳 = ⌈16/γ⌉`** (`cons:amplifier`: "Let ... `𝖳 = ⌈16/γ⌉`"; "Run `𝖳`
trials"); one of the hardwired integers of `ℬ`. -/
noncomputable def ampTrials (γ : ℝ) : ℕ := ⌈16 / γ⌉₊

/-- **`𝖪 = ⌈128 γ^{-2} ln(64(d+1)𝖳)⌉`** with `d = 4n+1` and `𝖳 = ⌈16/γ⌉` (`cons:amplifier`): the
number of reference runs, and of experiments for each coordinate in each support test; one of the
hardwired integers of `ℬ`. -/
noncomputable def ampReps (n : ℕ) (γ : ℝ) : ℕ :=
  ⌈128 * γ⁻¹ ^ 2 * Real.log (64 * ((4 * n + 1 : ℕ) + 1 : ℝ) * (ampTrials γ : ℝ))⌉₊

/-- **The top-up rate `(τ - τ_η)/(1 - τ_η)`** (`cons:amplifier`, "Top-up"): adding independent
noise of this law to noise of law `𝒟_{τ_η}` gives noise of law `𝒟_τ` (p1_security.tex,
"Replacement noise"). -/
noncomputable def topUpRate (τη τ : ℝ) : ℝ := (τ - τη) / (1 - τη)

/-- **The hardwired threshold `⌊𝖪γ/4⌋`** (`cons:amplifier`, "Trials": "`𝖪 â_i` and `𝖪 â_*` are
integers, so the test `|â_i - â_*| ≤ γ/4` is the comparison `|𝖪 â_i - 𝖪 â_*| ≤ ⌊𝖪γ/4⌋` of
integers"). The program `amplifier` keeps the comparison of the fractions, which is the same test
(`supportEstimate_eq_threshold` in `Sanity/Amplifier.lean`); this name is for the circuit's
advice. -/
noncomputable def ampThreshold (n : ℕ) (γ : ℝ) : ℕ := ⌊(ampReps n γ : ℝ) * γ / 4⌋₊

/-- **The hardwired top-up cutoff `⌊2^n (τ - τ_η)/(1 - τ_η)⌋`** (`cons:amplifier`, "Top-up": "a coin
with the last hardwired integer as its cutoff"; `app:sampling`: "a
biased coin compares `n` fair bits, read as an integer, with an integer cutoff below `2^n` ...; its
bias is the exact one rounded down to a multiple of `2^{-n}`"). The program `amplifier` uses the
exact coin, of bias `topUpRate τ_η τ`, as the paper's analysis does; the implemented coin, of bias
`ampTopUpCutoff n τ_η τ / 2^n`, is within `2^{-n}` of it (`ampTopUpCutoff_spec` in
`Sanity/Amplifier.lean`), a cost that `lem:amplifier-size` charges. -/
noncomputable def ampTopUpCutoff (n : ℕ) (τη τ : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * topUpRate τη τ⌋₊

/-- **`Δ_amp = 2e^{-n^5/75} + 1105 d r^{-n} γ^{-3} + e^{-n^8} + 4 S 2^{-n}`**, with `d = 4n+1`, the
error term of `lem:amplification` ("`Pr[ℬ(A, A s + e) = 1] - Pr[ℬ(A, u) = 1] ≥ 0.95 - Δ_amp`,
where `Δ_amp = 2e^{-n^5/75} + 1105 d r^{-n} γ^{-3} + e^{-n^8} + 4|ℬ| 2^{-n}`"), with a size bound
`S` of `ℬ` in place of `|ℬ|` (decision L1). -/
noncomputable def ampDelta (r n : ℕ) (γ S : ℝ) : ℝ :=
  2 * Real.exp (-((n : ℝ) ^ 5 / 75)) +
    1105 * ((4 * n + 1 : ℕ) : ℝ) * (r : ℝ) ^ (-(n : ℤ)) * γ⁻¹ ^ 3 +
    Real.exp (-((n : ℝ) ^ 8)) + 4 * S * (2 : ℝ) ^ (-(n : ℤ))

/-! ### Reference -/

variable {r d₀ d : ℕ}

/-- **One reference run** (`cons:amplifier`, "Reference"): run `𝒜` on a uniform pair `(B, u)`,
`B ∈ 𝔽_r^{d₀×d}` and `u ∈ 𝔽_r^{d₀}`, drawn by the amplifier. The law of its output; its mass at
`true` is `acc_*` (`accStar`). -/
noncomputable def referenceRun [NeZero r] (𝒜 : PrefixTest r d₀ d) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
    (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind fun u => 𝒜 B u

/-- **The reference estimate `â_*`** (`cons:amplifier`, "Reference"): the fraction of `κ`
independent reference runs that output `1`. -/
noncomputable def referenceEstimate [NeZero r] (𝒜 : PrefixTest r d₀ d) (κ : ℕ) : PMF ℝ :=
  (PMF.pi fun _ : Fin κ => referenceRun 𝒜).map fractionTrue

/-! ### Trials -/

/-- **The draw of one trial** (`cons:amplifier`, "Trials"): "an ordered tuple `(i_1, …, i_d)` of
distinct indices in `{1, …, m}`, uniform among all such tuples (its `𝔦`-th entry as a uniform element
of the `m-𝔦+1` indices not drawn before), and `ϖ_1, …, ϖ_d` uniform in `𝔽_r ∖ {0}`, the tuple and the
multipliers independent": a uniform embedding `Fin d ↪ Fin m` and, independently, `d` independent
draws of `uniformNonzero`. The sequential description gives the uniform law on the embeddings
(`seqTwoIndices_eq` in `Sanity/Amplifier.lean`, at `d = 2`, `m = 3`). This is the draw of
`reusedWord` (`lem:batch-reuse`): the trial's noise word `(ϖ_𝔦 e_{i_𝔦})_𝔦` has law
`reusedWord r d m e` (checked in `Sanity/Amplifier.lean`). It needs `d ≤ m`. -/
noncomputable def trialDraw (r d m : ℕ) [NeZero r] (h : d ≤ m) :
    PMF ((Fin d ↪ Fin m) × (Fin d → ZMod r)) :=
  haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
  (PMF.uniformOfFintype (Fin d ↪ Fin m)).bind fun idx =>
    (PMF.pi fun _ : Fin d => uniformNonzero r).map fun ϖ => (idx, ϖ)

open Classical in
/-- **The candidate of a trial** (`cons:amplifier`, "Trials"): if the support test outputs a word
`f'` (`some f'`) and the system `Ã s' = õ - f'` has a solution, the solution `s'` (as `some s'`);
otherwise no candidate (`none`). When `rank Ã = n` (the only case in which the trial runs the
support test) the solution is unique if it exists, so the choice is determined. -/
noncomputable def trialCandidate {n : ℕ} (At : Matrix (Fin d) (Fin n) (ZMod r))
    (ot : Fin d → ZMod r) (res : Option (Fin d → ZMod r)) : Option (Fin n → ZMod r) :=
  res.bind fun f' => if h : ∃ s' : Fin n → ZMod r, At *ᵥ s' = ot - f' then some h.choose else none

/-- **The rows `ϖ_l a_{i_l}^⊤` of `Ã`** (`cons:amplifier`, "Trials"), from the rows `a_i^⊤ = A i` of
the input matrix. -/
def trialMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r)) (idx : Fin d ↪ Fin m)
    (ϖ : Fin d → ZMod r) : Matrix (Fin d) (Fin n) (ZMod r) :=
  Matrix.of fun l j => ϖ l * A (idx l) j

/-- **The entries `ϖ_l o'_{i_l}` of `õ`** (`cons:amplifier`, "Trials"). -/
def trialLabels {m : ℕ} (o' : Fin m → ZMod r) (idx : Fin d ↪ Fin m) (ϖ : Fin d → ZMod r) :
    Fin d → ZMod r :=
  fun l => ϖ l * o' (idx l)

/-- **One trial of the amplifier** (`cons:amplifier`, "Trials"), on the matrix `A ∈ 𝔽_r^{m×n}`, the
topped-up labels `o' ∈ 𝔽_r^m` and the reference estimate `â_*`, with `𝖪 = κ` experiments for each
coordinate in the support test and threshold `γ`; `d = 4n+1`. Draw the tuple and the multipliers
(`trialDraw`), form `Ã` and `õ`; if `rank Ã < n` the trial ends with no candidate; otherwise draw a
uniformly random ordered basis `G ∈ 𝔽_r^{(3n+1)×d}` of the left kernel of `Ã` (the law of a basis
computed by Gaussian elimination multiplied on the left by a uniform invertible `(3n+1)×(3n+1)`
matrix), run the support test on `(G, G õ, â_*)`, and record the candidate (`trialCandidate`). The law of the candidate, `none`
for no candidate. If `d > m` (only for `n = 0` when `m = (2n)^8`) there are no distinct indices and
the trial records nothing. -/
noncomputable def amplifierTrial (r n m : ℕ) [NeZero r] (γ : ℝ)
    (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1)) (κ : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod r))
    (o' : Fin m → ZMod r) (aStar : ℝ) : PMF (Option (Fin n → ZMod r)) :=
  if h : 4 * n + 1 ≤ m then
    (trialDraw r (4 * n + 1) m h).bind fun p =>
      if (trialMatrix A p.1 p.2).rank < n then PMF.pure none
      else
        (leftKernelBasisLaw r (3 * n + 1) (trialMatrix A p.1 p.2)).bind fun G =>
          (supportTest 𝒜 κ γ aStar G (G *ᵥ trialLabels o' p.1 p.2)).map
            (trialCandidate (trialMatrix A p.1 p.2) (trialLabels o' p.1 p.2))
  else PMF.pure none

/-! ### Validation and the whole amplifier -/

/-- **A candidate passes the validation** (`cons:amplifier`, "Validation"): `s'` satisfies
`⟨a_i, s'⟩ = o'_i` for at least `m/2` indices `i`, where `a_i^⊤ = A i` is the `i`-th row of `A`. -/
def IsValidCandidate {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod r)) (o' : Fin m → ZMod r)
    (s' : Fin n → ZMod r) : Prop :=
  (m : ℝ) / 2 ≤ ((Finset.univ.filter fun i => A i ⬝ᵥ s' = o' i).card : ℝ)

open Classical in
/-- **The amplifier `ℬ`** of `cons:amplifier`, with exact draws and coins: the law of its output on
the input `(A, o)`, `A ∈ 𝔽_r^{m×n}` and `o ∈ 𝔽_r^m` with `m = (2n)^8`, for the prime `r`, dimension
`n`, replacement rates `τ_η ≤ τ < 1`, number `γ ∈ (0, 1]` and test `𝒜` of the prefix experiment
(with `d₀ = 2n+1`, `d = 4n+1`). The definition is total in the parameters; the statements assume the
construction's hypotheses (`r` an odd prime, `n ≥ 16`, `0 ≤ τ_η ≤ τ < 1`, `0 < γ ≤ 1`).
1. Top-up: `o' = o + e` with `e` of law `𝒟_{(τ-τ_η)/(1-τ_η)}^m` (the exact coin; the circuit's coin
   has the cutoff `ampTopUpCutoff n τ_η τ`).
2. Reference: `â_*` from `𝖪` runs of `𝒜` on fresh uniform pairs (`referenceEstimate`); it does not
   read the labels.
3. Trials: `𝖳 = ⌈16/γ⌉` trials (`amplifierTrial`), each with fresh coins, all on the same labels `o'` and
   the same estimate `â_*`, independent given `(A, o', â_*)`. With `A` fixed, the product
   `PMF.pi` sits inside the two binds for the labels and estimate.
4. Validation: output `1` (`true`) if some candidate passes the validation (`IsValidCandidate`),
   and `0` otherwise. -/
noncomputable def amplifier (r n : ℕ) [NeZero r] (τη τ γ : ℝ)
    (𝒜 : PrefixTest r (2 * n + 1) (4 * n + 1)) (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
    (o : Fin (ampSamples n) → ZMod r) : PMF Bool :=
  (replacementNoiseVec r (topUpRate τη τ) (ampSamples n)).bind fun e =>
    (referenceEstimate 𝒜 (ampReps n γ)).bind fun aStar =>
      (PMF.pi fun _ : Fin (ampTrials γ) =>
          amplifierTrial r n (ampSamples n) γ 𝒜 (ampReps n γ) A (o + e) aStar).map fun cands =>
        decide (∃ (j : Fin (ampTrials γ)) (s' : Fin n → ZMod r),
          cands j = some s' ∧ IsValidCandidate A (o + e) s')

end LevelledHE

end
