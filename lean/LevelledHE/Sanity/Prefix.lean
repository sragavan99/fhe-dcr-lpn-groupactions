module

public import LevelledHE.Defs.Prefix
public import LevelledHE.Sanity.Assumptions
public import LevelledHE.Statements.lem_syndrome
public import LevelledHE.Statements.lem_compression_variance
public import LevelledHE.Statements.lem_support_test
public import LevelledHE.Statements.lem_column_test
public import LevelledHE.Statements.lem_validation
public import LevelledHE.Statements.lem_batch_reuse
public import LevelledHE.Statements.lem_hoeffding

/-!
# Sanity checks for `Defs/Prefix.lean`

Each definition of `Defs/Prefix.lean` is checked on a small instance, with a negative control that
a plausible wrong definition fails:

- `tauBar`, `replacementNoiseVec`: the mass of `𝒟_τ` at `0` is `1 - τ̄`; at `r = 3`, `τ = 1/2`,
  `d = 2` the zero vector has mass `4/9`, against `5/9` for one shared replacement coin.
- `uniformRankMatrix`: equal to the uniform law conditioned on the rank (in general); at `1 × 1`
  over `𝔽_2` it is the point mass at `1`, against mass `1/2` at `0` for the uniform law; the
  fallback when no matrix has the rank.
- `leftKernel`, `IsLeftKernelBasis`, `leftKernelBasisLaw`: for `A = (1, 0)ᵀ` over `𝔽_2` the law is
  the point mass at `(0 1)`; the zero matrix, whose rows lie in the left kernel, has mass `0`; over
  `𝔽_3` the left kernel of `(1, 0)ᵀ` has the two ordered bases `(0 1)` and `(0 2)`, each of mass
  `1/2`, against mass `0` at `(0 2)` for a law that always picks the basis `(0 1)`.
- `accStar`, `acc`, `accCol`, `gap`, `IsRevealing`: a test that ignores its input has gap `0` and no
  revealing word; the test `[y = 0]` has `acc(0) = 1`, `acc_* = r^{-d₀}` and gap `1 - r^{-d₀}` at
  `τ = 0`, with the zero word revealing on the boundary; the test `[y ≠ 0]` has `acc(0) = 0` and gap
  `1 - r^{-d₀}`, against a negative signed gap (for `r ≥ 2`, `d₀ ≥ 1`); the test `[y = B e_i]` has
  `acc_i(e_i) = r^{-d₀}`, against `1` if the label were computed from `B^{(i)}`. These controls are
  at `τ = 0`, where the noise is a point mass; at `r = 3`, `d = d₀ = 1`, `τ = 1` the test
  `[B ≠ 0 ∧ y = 0]` has gap `0` while the average of `|acc(f) - acc_*|` is `8/27` (the absolute value
  is taken after averaging), and at its zero coefficient `acc_i(0) = acc(0) = 2/3`, against `2/9` for
  a fresh label.
- `IsLight`: weights `1` and `2` at `d = 5`; `≤` rather than `<` at `d = 4`.
- `replaceCol`: the other columns are kept, and the new column is uniform.
- `fractionTrue`, `supportEstimate`, `supportTestExperiment`, `supportTestDecode`, `supportTest`:
  small instances; the tie `|â_i - â_*| = γ/4` is in `Ŝ`; the size test, the independence test and
  the span test each reject an input that passes the other two, where the variant without that
  test accepts (the size test also against a cutoff `d/2`); one experiment with the test
  `[y = B e_i]` on `(G, G e_i)` outputs `1` with probability `r^{-d₀}`, against `1` without the
  column replacement. A test of the compressed label sees acceptance `1` with a full-rank scalar
  compressor over `𝔽₂`, against `1/2` with an unrestricted compressor. The full procedure with two
  fair draws for one coordinate rejects with probability `1/2`, against `0` with a shared draw.
- `reusedWord`: the fallback for `d > m`; with distinct indices the zero word has mass `0` for
  `e = (1, 0)`, while independent indices give it positive mass; the words `(0, 1)` (indices in
  either order) and `(2, 0)` (scalars) occur, against variants with indices in order or without
  scalars; for `e = (1, 1)` the word `(1, 2)` occurs (not one scalar), against one scalar shared by
  all coordinates. These are support facts; the joint law of the tuple and the multipliers (mutual
  independence) is checked by point masses in `Sanity/Amplifier.lean` (`trialDraw_apply`).

The last section checks the statements on instances where all their hypotheses hold, with a gap
threshold `γ = 1/2` that a test can reach (`γ ≤ gap ≤ 1 - r^{-d₀} < 1`): from `lem:support-test`,
`lem:column-test`(b), `lem:validation` and `lem:batch-reuse` themselves (as hypotheses), the bound
each gives at that instance is non-trivial (a probability below `1`, or a positive lower bound).
Over `𝔽_2`, the syndrome law yields a unique sampled column for every full-rank `4 × 5` matrix,
the zero-matrix indicator under `1 × 2` compression has mean `1/2` and variance at most `1/8`,
and a batch with 16 nonzero entries out of 256 gives the pointwise lower bound `3/64` for the
one-coordinate word `[1]`.
It also checks `lem:hoeffding` with the hypotheses `𝗄 ≥ 1` and `𝖫 > 0` that the paper added at
`252fd8d2`, at a use of the form the paper makes (`𝗄 = 50` fair indicators, `𝖫 = 1`): its two-sided
bound `2e^{-25}` is below `1`. At `m = 0`, which `lem:validation` allows, the event has probability
`1` and the bound is `r^n ≥ 1` (`lem_validation_zero`): the instance holds trivially, and a proof
through `lem:hoeffding` (at least one variable) must take it separately (gate 1 delta external
audit, group 2, finding F7).
-/

@[expose] public section

namespace LevelledHE.Sanity.Prefix

open Cslib Cslib.Probability LevelledHE
open scoped BigOperators Matrix

/-! ### `tauBar` and `replacementNoiseVec` -/

/-- A rate in `[0, 1]` is unchanged by `rate`. -/
theorem coe_rate {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ((rate τ : unitInterval) : ℝ) = τ := by
  rw [rate, Set.projIcc_of_mem _ ⟨h0, h1⟩]

/-- The mass of `𝒟_τ` at `0` is `1 - τ + τ/r`. -/
theorem replacementNoise_apply_zero (r : ℕ) [NeZero r] {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (replacementNoise r τ 0).toReal = 1 - τ + τ / r := by
  have hrate := coe_rate h0 h1
  rw [replacementNoise, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, PMF.pure_apply, PMF.uniformOfFintype_apply,
    ZMod.card, PMF.coin_apply]
  have hr : ((r : ENNReal))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [NeZero.ne r])
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [hrate, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
  ring

/-- `τ̄` is the probability that a coordinate of law `𝒟_τ` is non-zero: its mass at `0` is
`1 - τ̄`. -/
theorem replacementNoise_apply_zero_eq (r : ℕ) [NeZero r] {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (replacementNoise r τ 0).toReal = 1 - tauBar r τ := by
  rw [replacementNoise_apply_zero r h0 h1, tauBar]
  ring

/-- Small instance: `r = 3`, `τ = 1/2` gives `τ̄ = 1/3`. -/
example : tauBar 3 (1 / 2) = 1 / 3 := by norm_num [tauBar]

/-- Negative control: `τ̄` is not the replacement rate `τ` (a replaced coordinate can be `0`). -/
example : tauBar 3 (1 / 2) ≠ 1 / 2 := by norm_num [tauBar]

/-- Small instance of `𝒟_τ^d`: for `r = 3`, `τ = 1/2`, `d = 2`, the zero vector has mass
`(2/3)² = 4/9`, the product of the coordinate masses. -/
theorem replacementNoiseVec_three_half_two_zero :
    (replacementNoiseVec 3 (1 / 2) 2 0).toReal = 4 / 9 := by
  rw [replacementNoiseVec, PMF.pi_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
  simp only [Pi.zero_apply]
  rw [replacementNoise_apply_zero 3 (by norm_num) (by norm_num)]
  norm_num

/-- A plausible wrong `𝒟_τ^d`: one coin decides whether the whole vector is replaced by a uniform
vector. -/
noncomputable def sharedCoinVec (r : ℕ) [NeZero r] (τ : ℝ) (d : ℕ) : PMF (Fin d → ZMod r) :=
  (PMF.coin (rate τ)).bind fun replaced =>
    if replaced then PMF.uniformOfFintype (Fin d → ZMod r) else PMF.pure 0

/-- Negative control: the shared-coin law gives the zero vector mass `1/2 + 1/18 = 5/9`, not the
`4/9` of `replacementNoiseVec`. -/
theorem sharedCoinVec_three_half_two_zero :
    (sharedCoinVec 3 (1 / 2) 2 0).toReal = 5 / 9 := by
  have hrate := coe_rate (τ := 1 / 2) (by norm_num) (by norm_num)
  rw [sharedCoinVec, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, PMF.pure_apply, PMF.uniformOfFintype_apply,
    PMF.coin_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, hrate,
    ENNReal.toReal_ofReal (by norm_num), mul_one, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

example : (sharedCoinVec 3 (1 / 2) 2 0).toReal ≠ (replacementNoiseVec 3 (1 / 2) 2 0).toReal := by
  rw [sharedCoinVec_three_half_two_zero, replacementNoiseVec_three_half_two_zero]
  norm_num

/-! ### `uniformRankMatrix` -/

/-- Every `1 × 1` matrix over `𝔽_2` is `0` or `1`. -/
theorem matrix_fin_one_zmod_two (M : Matrix (Fin 1) (Fin 1) (ZMod 2)) : M = 0 ∨ M = 1 := by
  have h : M 0 0 = 0 ∨ M 0 0 = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _
  rcases h with h | h
  · left
    ext i j
    fin_cases i; fin_cases j
    simpa using h
  · right
    ext i j
    fin_cases i; fin_cases j
    simpa using h

/-- Small instance: the only `1 × 1` matrix of rank `1` over `𝔽_2` is `1`, so
`uniformRankMatrix 2 1 1 1` is the point mass at `1`. -/
theorem uniformRankMatrix_two_one_one_one : uniformRankMatrix 2 1 1 1 = PMF.pure 1 := by
  have hset : (Finset.univ.filter fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M.rank = 1) =
      {1} := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rcases matrix_fin_one_zmod_two M with rfl | rfl
      · simp [Matrix.rank_zero] at h
      · rfl
    · rintro rfl
      simp [Matrix.rank_one]
  have hne : (Finset.univ.filter fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M.rank = 1).Nonempty := by
    rw [hset]
    exact Finset.singleton_nonempty 1
  rw [uniformRankMatrix, dite_eq_left hne]
  ext M
  rw [PMF.uniformOfFinset_apply, hset, PMF.pure_apply]
  simp

/-- Negative control: the uniform law on all `1 × 1` matrices over `𝔽_2` (the plausible wrong
reading that forgets the rank condition) gives the zero matrix mass `1/2`; `uniformRankMatrix`
gives it mass `0`. -/
example : PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 = 2⁻¹ ∧
    uniformRankMatrix 2 1 1 1 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PMF.uniformOfFintype_apply]
    rfl
  · rw [uniformRankMatrix_two_one_one_one, PMF.pure_apply]
    simp

/-- Boundary: there is no `1 × 1` matrix of rank `2`, and the law falls back to the point mass at
`0`. -/
example : uniformRankMatrix 2 1 1 2 = PMF.pure 0 := by
  rw [uniformRankMatrix, dite_eq_right]
  rintro ⟨M, hM⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
  have := Matrix.rank_le_card_height M
  simp at this
  omega

open Classical in
/-- In general, "uniform among the `a × b` matrices of rank `k`" is the uniform law on all
matrices conditioned on rank `k` (Mathlib's `PMF.filter`), as `lem:syndrome`(b) reads it
("conditional on `rank Ã = n`"). -/
theorem uniformRankMatrix_eq_filter (r a b k : ℕ) [NeZero r]
    (h : ∃ M ∈ {M : Matrix (Fin a) (Fin b) (ZMod r) | M.rank = k},
      M ∈ (PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r))).support) :
    uniformRankMatrix r a b k =
      (PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r))).filter {M | M.rank = k} h := by
  set S := Finset.univ.filter fun M : Matrix (Fin a) (Fin b) (ZMod r) => M.rank = k with hS
  have hne : S.Nonempty := by
    obtain ⟨M, hM, -⟩ := h
    exact ⟨M, by simpa [S] using hM⟩
  set N : ENNReal := (Fintype.card (Matrix (Fin a) (Fin b) (ZMod r)) : ENNReal) with hN
  have hN0 : N ≠ 0 := by simp [N]
  have hNt : N ≠ ⊤ := by simp [N]
  have hS0 : (S.card : ENNReal) ≠ 0 := by simpa using hne.ne_empty
  have hsum : ∑' M, ({M | M.rank = k} : Set (Matrix (Fin a) (Fin b) (ZMod r))).indicator
      (PMF.uniformOfFintype (Matrix (Fin a) (Fin b) (ZMod r))) M = S.card * N⁻¹ := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [uniformRankMatrix, dite_eq_left hne]
  ext M
  rw [PMF.uniformOfFinset_apply, PMF.filter_apply, hsum]
  by_cases hM : M.rank = k
  · have hMS : M ∈ S := by simp [S, hM]
    rw [ite_eq_left hMS, Set.indicator_of_mem (show M ∈ {M : Matrix (Fin a) (Fin b) (ZMod r) |
      M.rank = k} from hM), PMF.uniformOfFintype_apply, ← hN,
      ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_comm,
      mul_assoc, ENNReal.mul_inv_cancel hN0 hNt, mul_one]
  · have hMS : M ∉ S := by simp [S, hM]
    rw [ite_eq_right hMS, Set.indicator_of_notMem (show M ∉ {M : Matrix (Fin a) (Fin b) (ZMod r) |
      M.rank = k} from hM), zero_mul]

/-! ### `leftKernel`, `IsLeftKernelBasis` and `leftKernelBasisLaw` -/

/-- The `2 × 1` matrix `(1, 0)ᵀ` over `𝔽_2`; its left kernel is `{g : g₀ = 0}`. -/
def colA : Matrix (Fin 2) (Fin 1) (ZMod 2) := !![1; 0]

/-- The `1 × 2` matrix `(0 1)`, the only ordered basis of the left kernel of `colA`. -/
def rowG : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![0, 1]

theorem mem_leftKernel_colA (g : Fin 2 → ZMod 2) : g ∈ leftKernel colA ↔ g 0 = 0 := by
  simp [leftKernel, colA, Matrix.vecHead]

theorem isLeftKernelBasis_colA_iff (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    IsLeftKernelBasis G colA ↔ G = rowG := by
  constructor
  · rintro ⟨hli, hspan⟩
    have hmem : G 0 ∈ leftKernel colA := by
      rw [← hspan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [mem_leftKernel_colA] at hmem
    have hne : G 0 ≠ 0 := (linearIndependent_subsingleton_index_iff _).mp hli 0
    have h1 : G 0 1 ≠ 0 := by
      intro h1
      apply hne
      funext j
      fin_cases j
      · exact hmem
      · exact h1
    have h1' : G 0 1 = 1 :=
      ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (G 0 1)).resolve_left h1
    ext i j
    fin_cases i; fin_cases j
    · simpa [rowG] using hmem
    · simpa [rowG] using h1'
  · rintro rfl
    refine ⟨(linearIndependent_subsingleton_index_iff _).mpr fun i => ?_, ?_⟩
    · fin_cases i
      intro h
      have := congrFun h 1
      simp [rowG] at this
    · ext g
      rw [mem_leftKernel_colA, Set.range_unique, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        simp [rowG]
      · intro hg
        refine ⟨g 1, ?_⟩
        funext j
        fin_cases j
        · simp [rowG, hg]
        · simp [rowG]

open Classical in
/-- Small instance: the uniformly random ordered basis of the left kernel of `(1, 0)ᵀ` (one
vector, `k = 1`) is the point mass at `(0 1)`. -/
theorem leftKernelBasisLaw_colA : leftKernelBasisLaw 2 1 colA = PMF.pure rowG := by
  have hset : (Finset.univ.filter fun G : Matrix (Fin 1) (Fin 2) (ZMod 2) =>
      IsLeftKernelBasis G colA) = {rowG} := by
    ext G
    simp [isLeftKernelBasis_colA_iff]
  have hne : (Finset.univ.filter fun G : Matrix (Fin 1) (Fin 2) (ZMod 2) =>
      IsLeftKernelBasis G colA).Nonempty := by
    rw [hset]
    exact Finset.singleton_nonempty _
  rw [leftKernelBasisLaw, dite_eq_left hne]
  ext G
  rw [PMF.uniformOfFinset_apply, hset, PMF.pure_apply]
  simp

/-- Negative control: the zero matrix has its rows in the left kernel (`0 · colA = 0`), the
plausible wrong reading "rows in the left kernel" without independence and spanning; it is not an
ordered basis and has mass `0`. -/
example : (0 : Matrix (Fin 1) (Fin 2) (ZMod 2)) * colA = 0 ∧
    leftKernelBasisLaw 2 1 colA 0 = 0 := by
  refine ⟨Matrix.zero_mul _, ?_⟩
  rw [leftKernelBasisLaw_colA, PMF.pure_apply, ite_eq_right]
  intro h
  have := congrFun (congrFun h 0) 1
  simp [rowG] at this

/-- The `2 × 1` matrix `(1, 0)ᵀ` over `𝔽_3`; its left kernel is `{g : g₀ = 0}`. -/
def colA3 : Matrix (Fin 2) (Fin 1) (ZMod 3) := !![1; 0]

/-- The ordered bases `(0 1)` and `(0 2)` of the left kernel of `colA3`. -/
def rowG31 : Matrix (Fin 1) (Fin 2) (ZMod 3) := !![0, 1]
def rowG32 : Matrix (Fin 1) (Fin 2) (ZMod 3) := !![0, 2]

theorem mem_leftKernel_colA3 (g : Fin 2 → ZMod 3) : g ∈ leftKernel colA3 ↔ g 0 = 0 := by
  simp [leftKernel, colA3, Matrix.vecHead]

/-- Over `𝔽_3` the left kernel of `(1, 0)ᵀ` has exactly two ordered bases (of one vector),
`(0 1)` and `(0 2)`. -/
theorem isLeftKernelBasis_colA3_iff (G : Matrix (Fin 1) (Fin 2) (ZMod 3)) :
    IsLeftKernelBasis G colA3 ↔ G = rowG31 ∨ G = rowG32 := by
  constructor
  · rintro ⟨hli, hspan⟩
    have hmem : G 0 ∈ leftKernel colA3 := by
      rw [← hspan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [mem_leftKernel_colA3] at hmem
    have hne : G 0 ≠ 0 := (linearIndependent_subsingleton_index_iff _).mp hli 0
    have h1 : G 0 1 ≠ 0 := by
      intro h1
      apply hne
      funext j
      fin_cases j
      · exact hmem
      · exact h1
    rcases ((by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2) (G 0 1) h1) with h | h
    · left
      ext i j
      fin_cases i; fin_cases j
      · simpa [rowG31] using hmem
      · simpa [rowG31] using h
    · right
      ext i j
      fin_cases i; fin_cases j
      · simpa [rowG32] using hmem
      · simpa [rowG32] using h
  · have hbasis (G : Matrix (Fin 1) (Fin 2) (ZMod 3)) (h0 : G 0 0 = 0)
        (hu : G 0 1 = 1 ∨ G 0 1 = 2) : IsLeftKernelBasis G colA3 := by
      refine ⟨(linearIndependent_subsingleton_index_iff _).mpr fun i => ?_, ?_⟩
      · fin_cases i
        intro h
        have := congrFun h 1
        have h' : G 0 1 = 0 := by simpa using this
        rcases hu with hu | hu <;> rw [hu] at h' <;> revert h' <;> decide
      · ext g
        rw [mem_leftKernel_colA3, Set.range_unique, Submodule.mem_span_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          simp [h0]
        · intro hg
          have hinv : ∀ x : ZMod 3, x = 1 ∨ x = 2 → x * x = 1 := by decide
          refine ⟨g 1 * G 0 1, ?_⟩
          funext j
          fin_cases j
          · simp [h0, hg]
          · simp only [Pi.smul_apply, smul_eq_mul]
            show g 1 * G 0 1 * G 0 1 = g 1
            rw [mul_assoc, hinv _ hu, mul_one]
    rintro (rfl | rfl)
    · exact hbasis _ (by decide) (Or.inl (by decide))
    · exact hbasis _ (by decide) (Or.inr (by decide))

open Classical in
/-- **A left kernel with two ordered bases**: over `𝔽_3`, `leftKernelBasisLaw 3 1 (1, 0)ᵀ` gives each
of `(0 1)` and `(0 2)` mass `1/2`. (Over `𝔽_2` the basis is unique, so the check above cannot tell
the uniform law on bases from a law that picks one basis.) -/
theorem leftKernelBasisLaw_colA3 :
    leftKernelBasisLaw 3 1 colA3 rowG31 = 2⁻¹ ∧ leftKernelBasisLaw 3 1 colA3 rowG32 = 2⁻¹ := by
  have hset : (Finset.univ.filter fun G : Matrix (Fin 1) (Fin 2) (ZMod 3) =>
      IsLeftKernelBasis G colA3) = {rowG31, rowG32} := by
    ext G
    simp [isLeftKernelBasis_colA3_iff]
  have hne : (Finset.univ.filter fun G : Matrix (Fin 1) (Fin 2) (ZMod 3) =>
      IsLeftKernelBasis G colA3).Nonempty := by
    rw [hset]
    exact Finset.insert_nonempty _ _
  have hcard : ({rowG31, rowG32} : Finset (Matrix (Fin 1) (Fin 2) (ZMod 3))).card = 2 := by
    decide
  rw [leftKernelBasisLaw, dite_eq_left hne]
  refine ⟨?_, ?_⟩ <;>
  · rw [PMF.uniformOfFinset_apply, hset, hcard]
    simp

/-- Negative control: a law that always picks one basis (the point mass at `(0 1)`, a "canonical"
basis in place of a uniformly random one) gives `(0 2)` mass `0`, not `1/2`. -/
theorem mutant_canonicalBasis :
    (PMF.pure rowG31 : PMF (Matrix (Fin 1) (Fin 2) (ZMod 3))) rowG32 = 0 ∧
      leftKernelBasisLaw 3 1 colA3 rowG32 = 2⁻¹ := by
  refine ⟨?_, leftKernelBasisLaw_colA3.2⟩
  rw [PMF.pure_apply, ite_eq_right]
  intro h
  have := congrFun (congrFun h 0) 1
  revert this; decide

/-! ### The prefix experiment: `accStar`, `acc`, `gap`, `IsRevealing`, `IsLight`, `replaceCol`,
`accCol` -/

/-- If every continuation gives `b` the same mass `c`, so does the bind. -/
theorem bind_apply_of_const {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β) (c : ENNReal)
    (h : ∀ a, f a b = c) : (p.bind f) b = c := by
  rw [PMF.bind_apply]
  simp only [h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The test that ignores its input and answers with law `q`. -/
def constTest {r d₀ d : ℕ} (q : PMF Bool) : PrefixTest r d₀ d := fun _ _ => q

/-- The test `𝒜(B, y) = [y = 0]`. -/
noncomputable def zeroTest {r d₀ d : ℕ} : PrefixTest r d₀ d := fun _ y => PMF.pure (decide (y = 0))

section

variable {r d₀ d : ℕ} [NeZero r]

theorem accStar_constTest (q : PMF Bool) : accStar (constTest (r := r) (d₀ := d₀) (d := d) q) =
    (q true).toReal := by
  simp [accStar, constTest, PMF.bind_const]

theorem acc_constTest (q : PMF Bool) (f : Fin d → ZMod r) :
    acc (constTest (r := r) (d₀ := d₀) q) f = (q true).toReal := by
  simp [acc, constTest, PMF.bind_const]

theorem accCol_constTest (q : PMF Bool) (i : Fin d) (f : Fin d → ZMod r) :
    accCol (constTest (r := r) (d₀ := d₀) q) i f = (q true).toReal := by
  simp [accCol, constTest, PMF.bind_const]

/-- A test that ignores its input has gap `0`, for every noise rate. -/
theorem gap_constTest (q : PMF Bool) (τ : ℝ) :
    gap (constTest (r := r) (d₀ := d₀) (d := d) q) τ = 0 := by
  rw [gap, accStar_constTest]
  simp only [acc_constTest, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
    sub_self, abs_zero]

/-- ... and no revealing word, for any `γ > 0`. -/
theorem not_isRevealing_constTest (q : PMF Bool) {γ : ℝ} (hγ : 0 < γ) (f : Fin d → ZMod r) :
    ¬ IsRevealing (constTest (r := r) (d₀ := d₀) q) γ f := by
  rw [IsRevealing, acc_constTest, accStar_constTest, sub_self, abs_zero]
  linarith

/-- For the test `[y = 0]`, `acc_* = Pr[u = 0] = r^{-d₀}`: the label `u` is uniform. -/
theorem accStar_zeroTest :
    accStar (zeroTest (r := r) (d₀ := d₀) (d := d)) = ((r : ℝ) ^ d₀)⁻¹ := by
  simp only [accStar, zeroTest, PMF.bind_const]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, decide_eq_true_eq, eq_comm (a := true), mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin d₀ → ZMod r)]
  simp

/-- For the test `[y = 0]`, `acc(0) = 1`: the label `B 0` is `0`. -/
theorem acc_zeroTest_zero : acc (zeroTest (r := r) (d₀ := d₀) (d := d)) 0 = 1 := by
  simp [acc, zeroTest, Matrix.mulVec_zero, PMF.bind_const]

/-- With `τ = 0` the word is `0`: `𝒟_0^d` is the point mass at `0`. -/
theorem replacementNoiseVec_zero (τ0 : ℝ) (h : τ0 = 0) :
    replacementNoiseVec r τ0 d = PMF.pure 0 := by
  subst h
  have hcoin : PMF.coin (rate 0) = PMF.pure false := by
    ext b
    cases b <;> simp [PMF.coin_apply, coe_rate (le_refl (0 : ℝ)) zero_le_one, PMF.pure_apply]
  have h1 : replacementNoise r 0 = PMF.pure 0 := by
    rw [replacementNoise, hcoin, PMF.pure_bind]
    rfl
  ext f
  rw [replacementNoiseVec, PMF.pi_apply, PMF.pure_apply]
  simp only [h1, PMF.pure_apply]
  split_ifs with hf
  · subst hf
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Gap of a non-trivial test: with `τ = 0` the word is `0` (`replacementNoiseVec_zero`), so the
test `[y = 0]` has gap `1 - r^{-d₀}`. -/
theorem gap_zeroTest_zero :
    gap (zeroTest (r := r) (d₀ := d₀) (d := d)) 0 = 1 - ((r : ℝ) ^ d₀)⁻¹ := by
  rw [gap, replacementNoiseVec_zero 0 rfl, accStar_zeroTest,
    Finset.sum_eq_single (0 : Fin d → ZMod r)]
  · rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul, acc_zeroTest_zero]
    have : ((r : ℝ) ^ d₀)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
    rw [abs_of_nonneg (by linarith)]
  · intro f _ hf
    rw [PMF.pure_apply, ite_eq_right hf, ENNReal.toReal_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

/-- Negative control for `acc` against `acc_*`: at `r = 2`, `d₀ = d = 1`, the test `[y = 0]` has
`acc(0) = 1` and `acc_* = 1/2`, so a definition of `acc` that fed `𝒜` a fresh uniform label would
be wrong; the zero word is revealing for `γ = 1`, on the boundary `|acc(0) - acc_*| = γ/2`. -/
example : acc (zeroTest (r := 2) (d₀ := 1) (d := 1)) 0 = 1 ∧
    accStar (zeroTest (r := 2) (d₀ := 1) (d := 1)) = 1 / 2 ∧
    IsRevealing (zeroTest (r := 2) (d₀ := 1) (d := 1)) 1 0 := by
  refine ⟨acc_zeroTest_zero, by rw [accStar_zeroTest]; norm_num, ?_⟩
  rw [IsRevealing, acc_zeroTest_zero, accStar_zeroTest]
  norm_num [abs_of_nonneg]

section

variable {r d₀ d : ℕ} [NeZero r]

/-- The test `𝒜(B, y) = [y ≠ 0]`. -/
noncomputable def nonzeroTest : PrefixTest r d₀ d := fun _ y => PMF.pure (decide (y ≠ 0))

/-- For the test `[y ≠ 0]`, `acc(0) = 0`: the label `B 0` is `0`. -/
theorem acc_nonzeroTest_zero : acc (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 = 0 := by
  simp [acc, nonzeroTest, Matrix.mulVec_zero, PMF.bind_const]

omit [NeZero r] in
/-- Negating the output of a Bernoulli law: `Pr[¬b = 1] = 1 - Pr[b = 1]`. -/
theorem map_not_apply_true (p : PMF Bool) : ((p.map not) true).toReal = 1 - (p true).toReal := by
  have h1 : (p.map not) true = p false := by
    rw [PMF.map_apply, tsum_bool]; simp
  have h2 : p false + p true = 1 := by
    rw [← tsum_bool]; exact PMF.tsum_coe p
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h3
  rw [h1]; linarith

/-- For the test `[y ≠ 0]`, `acc_* = Pr[u ≠ 0] = 1 - r^{-d₀}`. -/
theorem accStar_nonzeroTest :
    accStar (nonzeroTest (r := r) (d₀ := d₀) (d := d)) = 1 - ((r : ℝ) ^ d₀)⁻¹ := by
  have h : (nonzeroTest : PrefixTest r d₀ d) = fun B y => (zeroTest B y).map not := by
    funext B y
    simp [nonzeroTest, zeroTest, PMF.pure_map]
  rw [← accStar_zeroTest (r := r) (d₀ := d₀) (d := d), h, accStar, accStar, ← map_not_apply_true]
  congr 2
  simp only [PMF.map_bind]

/-- **A test whose mean over the noise is below `acc_*`**: at `τ = 0` the test `[y ≠ 0]` has
`E acc - acc_* = 0 - (1 - r^{-d₀}) ≤ 0` (strictly when `r ≥ 2` and `d₀ ≥ 1`, `mutant_signedGap`),
and its gap is the absolute value `1 - r^{-d₀}`. (For the test `[y = 0]` above the difference is
nonnegative, so that check cannot tell `gap` from a signed gap.) -/
theorem gap_nonzeroTest_zero :
    gap (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 = 1 - ((r : ℝ) ^ d₀)⁻¹ := by
  rw [gap, replacementNoiseVec_zero 0 rfl, accStar_nonzeroTest,
    Finset.sum_eq_single (0 : Fin d → ZMod r)]
  · rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul, acc_nonzeroTest_zero]
    have : ((r : ℝ) ^ d₀)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
    rw [abs_of_nonpos (by linarith)]
    ring
  · intro f _ hf
    rw [PMF.pure_apply, ite_eq_right hf, ENNReal.toReal_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Mutant: the gap without the absolute value, `E_{f ∼ 𝒟_τ^d} acc(f) - acc_*`. -/
noncomputable def signedGap (A : PrefixTest r d₀ d) (τ : ℝ) : ℝ :=
  ∑ f, (replacementNoiseVec r τ d f).toReal * acc A f - accStar A

/-- Negative control: for `[y ≠ 0]` at `τ = 0` (`r ≥ 2`, `d₀ ≥ 1`) the signed gap is
`r^{-d₀} - 1 < 0`, so it differs from `gap`. -/
theorem mutant_signedGap (hr : 2 ≤ r) (hd₀ : 1 ≤ d₀) :
    signedGap (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 = ((r : ℝ) ^ d₀)⁻¹ - 1 ∧
      signedGap (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 ≠
        gap (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 := by
  have hs : signedGap (nonzeroTest (r := r) (d₀ := d₀) (d := d)) 0 = ((r : ℝ) ^ d₀)⁻¹ - 1 := by
    rw [signedGap, replacementNoiseVec_zero 0 rfl, accStar_nonzeroTest,
      Finset.sum_eq_single (0 : Fin d → ZMod r)]
    · rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul, acc_nonzeroTest_zero]
      ring
    · intro f _ hf
      rw [PMF.pure_apply, ite_eq_right hf, ENNReal.toReal_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨hs, ?_⟩
  rw [hs, gap_nonzeroTest_zero]
  have h1 : (1 : ℝ) < (r : ℝ) ^ d₀ := one_lt_pow₀ (by exact_mod_cast hr) (by omega)
  have h2 : ((r : ℝ) ^ d₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  intro h; linarith

end

/-- Small instance of `IsLight` (`d = 5`, `d/4 = 5/4`): a word of weight `1` is light, a word of
weight `2` is not. -/
example : IsLight (![1, 0, 0, 0, 0] : Fin 5 → ZMod 3) ∧ ¬ IsLight (![1, 2, 0, 0, 0] : Fin 5 → ZMod 3) := by
  have h1 : hammingNorm (![1, 0, 0, 0, 0] : Fin 5 → ZMod 3) = 1 := by decide
  have h2 : hammingNorm (![1, 2, 0, 0, 0] : Fin 5 → ZMod 3) = 2 := by decide
  simp only [IsLight, h1, h2]
  norm_num

/-- Negative control: `IsLight` is `wt ≤ d/4`, not `wt < d/4`; at `d = 4` a word of weight `1` is
light. -/
example : IsLight (![1, 0, 0, 0] : Fin 4 → ZMod 3) ∧
    ¬ ((hammingNorm (![1, 0, 0, 0] : Fin 4 → ZMod 3) : ℝ) < (4 : ℝ) / 4) := by
  have h1 : hammingNorm (![1, 0, 0, 0] : Fin 4 → ZMod 3) = 1 := by decide
  simp only [IsLight, h1]
  norm_num

section

variable {r a d : ℕ} [NeZero r]

/-- `X^{(i)}` agrees with `X` outside the column `i`. -/
theorem replaceCol_support {X X' : Matrix (Fin a) (Fin d) (ZMod r)} {i : Fin d}
    (h : X' ∈ (replaceCol X i).support) (j : Fin d) (hj : j ≠ i) (u : Fin a) :
    X' u j = X u j := by
  rw [replaceCol, PMF.support_map] at h
  obtain ⟨c, -, rfl⟩ := h
  exact Matrix.updateCol_ne hj

/-- The new column of `X^{(i)}` is uniform: each matrix `X` with column `i` replaced by `c` has mass
`r^{-a}`. In particular `X` itself (`c` its own column `i`) has mass `r^{-a}`, against mass `1` for
the plausible wrong reading "no replacement"; the two differ when `r ≥ 2` and `a ≥ 1` (with `a = 0`
rows the column is empty and both give `1`). -/
theorem replaceCol_apply_updateCol (X : Matrix (Fin a) (Fin d) (ZMod r)) (i : Fin d)
    (c : Fin a → ZMod r) :
    replaceCol X i (X.updateCol i c) = ((r : ENNReal) ^ a)⁻¹ := by
  rw [replaceCol, PMF.map_apply, tsum_eq_single c]
  · simp
  · intro c' hc'
    refine ite_eq_right fun h => ?_
    apply hc'
    funext u
    have := congrFun (congrFun h u) i
    simpa using this.symm

/-- The test `𝒜(B, y) = [y = B e_{i₀}]`: does the label equal the column `i₀` of the matrix? -/
noncomputable def colTest (i₀ : Fin d) : PrefixTest r a d :=
  fun B y => PMF.pure (decide (y = B *ᵥ Pi.single i₀ 1))

/-- `acc_i` labels with the *original* matrix: for the test `[y = B e_i]` and `f = e_i`,
`acc_i(e_i) = Pr[B e_i = c] = r^{-d₀}` for the new uniform column `c`. The plausible wrong reading
`Pr[𝒜(B^{(i)}, B^{(i)} f) = 1]` would give `1`, like `acc(e_i)`. -/
theorem accCol_colTest (i : Fin d) :
    accCol (colTest (r := r) (a := a) i) i (Pi.single i 1) = ((r : ℝ) ^ a)⁻¹ := by
  rw [accCol]
  rw [bind_apply_of_const _ _ true ((r : ENNReal) ^ a)⁻¹]
  · simp
  · intro B
    rw [replaceCol, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, colTest, Matrix.mulVec_single_one, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcol (c : Fin a → ZMod r) : (B.updateCol i c).col i = c := by
      funext u
      simp
    simp only [hcol, decide_eq_true_eq, eq_comm (a := true), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (B.col i)]
    simp

theorem acc_colTest (i : Fin d) :
    acc (colTest (r := r) (a := a) i) (Pi.single i 1) = 1 := by
  simp [acc, colTest, PMF.bind_const]

end

/-! ### Averaging before the absolute value, and `acc_i` at a zero coefficient

Gate 1a external audit, group 3, example A2: at `r = 3`, `d₀ = d = 1` (`n = 0`), `τ = 1` (uniform
noise), the test `𝒜(B, y) = [B ≠ 0 ∧ y = 0]`. -/

/-- The test `[B ≠ 0 ∧ y = 0]`. -/
noncomputable def nzZeroTest {r d₀ d : ℕ} : PrefixTest r d₀ d :=
  fun B y => PMF.pure (decide (B ≠ 0 ∧ y = 0))

/-- `acc` of a test with deterministic output `p B y`: the fraction of matrices `B` with
`p B (B f)`. -/
theorem acc_pure {r d₀ d : ℕ} [NeZero r] (p : Matrix (Fin d₀) (Fin d) (ZMod r) → (Fin d₀ → ZMod r) → Bool)
    (f : Fin d → ZMod r) :
    acc (fun B y => PMF.pure (p B y)) f =
      ((Finset.univ.filter fun B : Matrix (Fin d₀) (Fin d) (ZMod r) => p B (B *ᵥ f) = true).card : ℝ) /
        (Fintype.card (Matrix (Fin d₀) (Fin d) (ZMod r)) : ℝ) := by
  rw [acc, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [eq_comm (a := true)]
  ring

example : True := trivial

/-- `acc_*` of a test with deterministic output `p B y`: the fraction of pairs `(B, u)` with
`p B u`. -/
theorem accStar_pure {r d₀ d : ℕ} [NeZero r]
    (p : Matrix (Fin d₀) (Fin d) (ZMod r) → (Fin d₀ → ZMod r) → Bool) :
    accStar (fun B y => PMF.pure (p B y)) =
      ((∑ B : Matrix (Fin d₀) (Fin d) (ZMod r),
          (Finset.univ.filter fun u : Fin d₀ → ZMod r => p B u = true).card : ℕ) : ℝ) /
        ((Fintype.card (Matrix (Fin d₀) (Fin d) (ZMod r)) : ℝ) *
          (Fintype.card (Fin d₀ → ZMod r) : ℝ)) := by
  rw [accStar, PMF.bind_apply, tsum_fintype]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite,
    mul_one, mul_zero]
  have hin : ∀ B : Matrix (Fin d₀) (Fin d) (ZMod r),
      (∑ u : Fin d₀ → ZMod r, if true = p B u then (Fintype.card (Fin d₀ → ZMod r) : ENNReal)⁻¹
        else 0) = (Fintype.card (Fin d₀ → ZMod r) : ENNReal)⁻¹ *
          ((Finset.univ.filter fun u : Fin d₀ → ZMod r => p B u = true).card : ENNReal) := by
    intro B
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [eq_comm (a := true)]
  simp only [hin, ← mul_assoc, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← Nat.cast_sum, ENNReal.toReal_natCast]
  field_simp

/-- The `1 × 1` matrices over `𝔽_3`. -/
theorem card_mat_3 : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 3)) = 3 := by
  decide

/-- The vectors of `𝔽_3^1`. -/
theorem card_vec_3 : Fintype.card (Fin 1 → ZMod 3) = 3 := by
  decide

/-- At `r = 3`, `d₀ = d = 1`: `acc(0) = Pr[B ≠ 0] = 2/3`, and `acc(f) = 0` for `f ≠ 0` (then
`B f = 0` forces `B = 0`). -/
theorem acc_nzZeroTest (f : Fin 1 → ZMod 3) :
    acc (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) f = if f = 0 then 2 / 3 else 0 := by
  unfold nzZeroTest
  rw [acc_pure, card_mat_3]
  have key : ∀ f : Fin 1 → ZMod 3,
      (Finset.univ.filter fun B : Matrix (Fin 1) (Fin 1) (ZMod 3) =>
        decide (B ≠ 0 ∧ B *ᵥ f = 0) = true).card = if f = 0 then 2 else 0 := by decide
  rw [key f]
  split_ifs <;> norm_num

/-- `acc_* = Pr[B ≠ 0] Pr[u = 0] = 2/9`. -/
theorem accStar_nzZeroTest : accStar (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) = 2 / 9 := by
  unfold nzZeroTest
  rw [accStar_pure, card_mat_3, card_vec_3]
  have key : (∑ B : Matrix (Fin 1) (Fin 1) (ZMod 3),
      (Finset.univ.filter fun u : Fin 1 → ZMod 3 => decide (B ≠ 0 ∧ u = 0) = true).card) = 2 := by
    decide
  rw [key]; norm_num

/-- `𝒟_1^1` over `𝔽_3` is uniform: each word has mass `1/3`. -/
theorem replacementNoiseVec_3_1_1 (f : Fin 1 → ZMod 3) :
    (replacementNoiseVec 3 1 1 f).toReal = 1 / 3 := by
  rw [replacementNoiseVec, Sanity.Assumptions.replacementNoise_one, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_apply, card_vec_3]
  simp

/-- **The absolute value is taken after averaging**: at `τ = 1` the test `[B ≠ 0 ∧ y = 0]` has
`E acc = (1/3)(2/3) = 2/9 = acc_*`, so its gap is `0`, although `acc(f) ≠ acc_*` for every `f`. -/
theorem gap_nzZeroTest : gap (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) 1 = 0 := by
  rw [gap, accStar_nzZeroTest]
  simp only [replacementNoiseVec_3_1_1, acc_nzZeroTest, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 1 → ZMod 3)]
  norm_num

/-- Mutant: the gap with the absolute value inside the average,
`E_{f ∼ 𝒟_τ^d} |acc(f) - acc_*|`. -/
noncomputable def gapAbsInside {r d₀ d : ℕ} [NeZero r] (A : PrefixTest r d₀ d) (τ : ℝ) : ℝ :=
  ∑ f, (replacementNoiseVec r τ d f).toReal * |acc A f - accStar A|

/-- **The mutant is told apart**: on the same test it gives `(1/3)(4/9 + 2/9 + 2/9) = 8/27`, not
`0`. (The controls at `τ = 0`, where the noise is a point mass, cannot tell the two apart.) -/
theorem mutant_gapAbsInside : gapAbsInside (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) 1 = 8 / 27 := by
  rw [gapAbsInside, accStar_nzZeroTest]
  have h : ∀ f : Fin 1 → ZMod 3, (1 / 3 : ℝ) * |(if f = 0 then 2 / 3 else 0) - 2 / 9| =
      2 / 27 + (if f = 0 then 2 / 27 else 0) := by
    intro f; split_ifs <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  simp only [replacementNoiseVec_3_1_1, acc_nzZeroTest, h, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card_vec_3]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 1 → ZMod 3)]
  norm_num


/-- **`acc_i` at a zero coefficient**: for `f = 0` and `i = 0`, the label `B f = 0` is kept and the
test sees the refreshed matrix, which is non-zero with probability `2/3`: `acc_0(0) = 2/3 = acc(0)`,
as `lem:column-test`(a) states. -/
theorem accCol_nzZeroTest_zero : accCol (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) 0 0 = 2 / 3 := by
  rw [accCol, bind_apply_of_const _ _ true (2 / 3)]
  · rw [ENNReal.toReal_div]; norm_num
  · intro B
    rw [replaceCol, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, nzZeroTest, Matrix.mulVec_zero, PMF.pure_apply,
      PMF.uniformOfFintype_apply, card_vec_3, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have key : ∀ B : Matrix (Fin 1) (Fin 1) (ZMod 3),
        (Finset.univ.filter fun c : Fin 1 → ZMod 3 =>
          true = decide (B.updateCol 0 c ≠ 0 ∧ True)).card = 2 := by decide
    rw [key B, ENNReal.div_eq_inv_mul, mul_comm]
    norm_num

/-- Mutant: `acc_i` with an independent uniform label in place of the old label `B f`. -/
noncomputable def accColFresh {r d₀ d : ℕ} [NeZero r] (A : PrefixTest r d₀ d) (i : Fin d)
    (_f : Fin d → ZMod r) : ℝ :=
  (((PMF.uniformOfFintype (Matrix (Fin d₀) (Fin d) (ZMod r))).bind fun B =>
    (replaceCol B i).bind fun B' =>
      (PMF.uniformOfFintype (Fin d₀ → ZMod r)).bind fun u => A B' u) true).toReal

/-- **The mutant is told apart at the zero coefficient**: with a fresh label the test accepts with
probability `2/9`, not `2/3`. (The control `accCol_colTest` has `f_i ≠ 0`, where the two agree.) -/
theorem mutant_accColFresh : accColFresh (nzZeroTest (r := 3) (d₀ := 1) (d := 1)) 0 0 = 2 / 9 := by
  rw [accColFresh, bind_apply_of_const _ _ true (2 / 9)]
  · rw [ENNReal.toReal_div]; norm_num
  · intro B
    rw [replaceCol, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, nzZeroTest, PMF.bind_apply, tsum_fintype, PMF.pure_apply,
      PMF.uniformOfFintype_apply, card_vec_3, mul_ite, mul_one, mul_zero]
    have hin : ∀ c : Fin 1 → ZMod 3, (∑ u : Fin 1 → ZMod 3,
        if true = decide (B.updateCol 0 c ≠ 0 ∧ u = 0) then ((3 : ℕ) : ENNReal)⁻¹ else 0) =
        ((Finset.univ.filter fun u : Fin 1 → ZMod 3 =>
          true = decide (B.updateCol 0 c ≠ 0 ∧ u = 0)).card : ENNReal) * ((3 : ℕ) : ENNReal)⁻¹ := by
      intro c
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [hin, ← mul_assoc, ← Finset.sum_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    have key : ∀ B : Matrix (Fin 1) (Fin 1) (ZMod 3), (∑ c : Fin 1 → ZMod 3,
        (Finset.univ.filter fun u : Fin 1 → ZMod 3 =>
          true = decide (B.updateCol 0 c ≠ 0 ∧ u = 0)).card) = 2 := by decide
    rw [key B]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div]
    norm_num

/-! ### The support test: `supportTestExperiment`, `fractionTrue`, `supportEstimate`,
`supportTestDecode`, `supportTest` -/

/-- Independent point masses form a point mass. -/
theorem pi_pure {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (x : ∀ i, α i) : PMF.pi (fun i => PMF.pure (x i)) = PMF.pure x := by
  ext y
  rw [PMF.pi_apply, PMF.pure_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [PMF.pure_apply]; exact ite_eq_right hi)

/-- Small instance of `fractionTrue`: three of four runs output `1`. -/
example : fractionTrue ![true, false, true, true] = 3 / 4 := by
  have h : (Finset.univ.filter fun j => (![true, false, true, true] : Fin 4 → Bool) j = true).card
      = 3 := by decide
  rw [fractionTrue, h]
  norm_num

/-- Small instance of `supportEstimate`: with `γ = 1` and `â_* = 1`, the coordinate whose two runs
both output `1` (`â_0 = 1`) is in `Ŝ`, the other (`â_1 = 0`) is not. -/
example : supportEstimate (d := 2) 1 1 ![![true, true], ![false, false]] = {0} := by
  have h0 : fractionTrue ![true, true] = 1 := by
    have : (Finset.univ.filter fun j => (![true, true] : Fin 2 → Bool) j = true).card = 2 := by
      decide
    rw [fractionTrue, this]
    norm_num
  have h1 : fractionTrue ![false, false] = 0 := by
    have : (Finset.univ.filter fun j => (![false, false] : Fin 2 → Bool) j = true).card = 0 := by
      decide
    rw [fractionTrue, this]
    norm_num
  ext i
  fin_cases i
  · simp [supportEstimate, h0]
  · simp [supportEstimate, h1]
    norm_num

/-- **Ties are in `Ŝ`** (`|â_i - â_*| ≤ γ/4` is inclusive): with `γ = 1`, `â_* = 1/2` and the
frequencies `0, 1/4, 1/2, 3/4, 1` of four runs, `Ŝ = {1, 2, 3}`; the coordinates `1` and `3` are at
distance exactly `γ/4`. A strict comparison would give `{2}`. -/
example : supportEstimate (d := 5) (κ := 4) 1 (1 / 2)
    ![![false, false, false, false], ![true, false, false, false], ![true, true, false, false],
      ![true, true, true, false], ![true, true, true, true]] = {1, 2, 3} := by
  have hf : ∀ (o : Fin 4 → Bool) (k : ℕ), (Finset.univ.filter fun j => o j = true).card = k →
      fractionTrue o = k / 4 := by
    intro o k h; rw [fractionTrue, h]; norm_num
  have h0 := hf ![false, false, false, false] 0 (by decide)
  have h1 := hf ![true, false, false, false] 1 (by decide)
  have h2 := hf ![true, true, false, false] 2 (by decide)
  have h3 := hf ![true, true, true, false] 3 (by decide)
  have h4 := hf ![true, true, true, true] 4 (by decide)
  ext i
  fin_cases i <;> simp [supportEstimate, h0, h1, h2, h3, h4, abs_le] <;> norm_num

section

variable {r d₀ d k : ℕ} [NeZero r]

theorem supportTestExperiment_constTest (q : PMF Bool) (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (i : Fin d) :
    supportTestExperiment (constTest (r := r) (d₀ := d₀) q) G y i = q := by
  simp [supportTestExperiment, constTest, PMF.bind_const]

/-- **One experiment of the support test on a test that reads its input**: the test `[y = B e_i]`
on `(G, G e_i)` outputs `1` with probability `r^{-d₀}`, whatever the matrix `M`: the label `M G e_i`
is the old column `i` of `M G`, and the test sees the new uniform column. Since this holds for every
`M`, the check does not test the law of `M` (uniform of rank `d₀`): it would survive an
unrestricted compressor. -/
theorem supportTestExperiment_colTest (G : Matrix (Fin k) (Fin d) (ZMod r)) (i : Fin d) :
    (supportTestExperiment (colTest (r := r) (a := d₀) i) G (G *ᵥ Pi.single i 1) i true).toReal =
      ((r : ℝ) ^ d₀)⁻¹ := by
  rw [supportTestExperiment, bind_apply_of_const _ _ true ((r : ENNReal) ^ d₀)⁻¹]
  · simp
  · intro M
    rw [replaceCol, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [Function.comp_apply, colTest, Matrix.mulVec_single_one, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcol (c : Fin d₀ → ZMod r) : ((M * G).updateCol i c).col i = c := by
      funext u
      simp
    simp only [hcol, decide_eq_true_eq, eq_comm (a := true), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ]
    simp

/-- A plausible wrong experiment: the test is run on `(M G, M y)`, without replacing the column `i`. -/
noncomputable def experimentNoReplace (A : PrefixTest r d₀ d)
    (G : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) (_i : Fin d) : PMF Bool :=
  (uniformRankMatrix r d₀ k d₀).bind fun M => A (M * G) (M *ᵥ y)

/-- Negative control: without the column replacement the test `[y = B e_i]` on `(G, G e_i)` always
outputs `1` (the experiment is the point mass at `true`); the check above gives `r^{-d₀}`, which is
`< 1` when `r ≥ 2` and `d₀ ≥ 1` (`mutant_experimentNoReplace`). (With a test that ignores its input,
as in `supportTestExperiment_constTest`, the two agree.) -/
theorem experimentNoReplace_colTest (G : Matrix (Fin k) (Fin d) (ZMod r)) (i : Fin d) :
    experimentNoReplace (colTest (r := r) (a := d₀) i) G (G *ᵥ Pi.single i 1) i = PMF.pure true := by
  simp only [experimentNoReplace, colTest, Matrix.mulVec_mulVec, decide_true, PMF.bind_const]

theorem mutant_experimentNoReplace (hr : 2 ≤ r) (hd₀ : 1 ≤ d₀) (G : Matrix (Fin k) (Fin d) (ZMod r))
    (i : Fin d) :
    (experimentNoReplace (colTest (r := r) (a := d₀) i) G (G *ᵥ Pi.single i 1) i true).toReal ≠
      (supportTestExperiment (colTest (r := r) (a := d₀) i) G (G *ᵥ Pi.single i 1) i true).toReal := by
  rw [experimentNoReplace_colTest, supportTestExperiment_colTest, PMF.pure_apply, ite_eq_left rfl,
    ENNReal.toReal_one]
  have h1 : (1 : ℝ) < (r : ℝ) ^ d₀ := one_lt_pow₀ (by exact_mod_cast hr) (by omega)
  exact (inv_lt_one_of_one_lt₀ h1).ne'

theorem fractionTrue_false (κ : ℕ) : fractionTrue (fun _ : Fin κ => false) = 0 := by
  simp [fractionTrue]

omit [NeZero r] in
/-- `Ŝ = ∅` gives the zero word when `y = 0`: no condition fails, and the only word supported on
`∅` is `0`. -/
theorem supportTestDecode_empty_zero (G : Matrix (Fin k) (Fin d) (ZMod r)) :
    supportTestDecode G 0 ∅ = some 0 := by
  rw [supportTestDecode, ite_eq_left]
  · congr 1
    have h := Classical.epsilon_spec
      (p := fun f' : Fin d → ZMod r => (∀ j, j ∉ (∅ : Finset (Fin d)) → f' j = 0) ∧ G *ᵥ f' = 0)
      ⟨0, by simp⟩
    funext j
    exact h.1 j (by simp)
  · refine ⟨by simp; positivity, linearIndependent_empty_type, Submodule.zero_mem _⟩

/-- Small instance of `supportTest`: a test that always outputs `0`, with `γ = 1` and `â_* = 1`,
gives `â_i = 0` and `|â_i - â_*| = 1 > γ/4` for every `i`, so `Ŝ = ∅`; on `y = 0` the procedure
outputs the zero word. -/
theorem supportTest_constFalse (κ : ℕ) (G : Matrix (Fin k) (Fin d) (ZMod r)) :
    supportTest (constTest (r := r) (d₀ := d₀) (PMF.pure false)) κ 1 1 G 0 =
      PMF.pure (some 0) := by
  have hS : supportEstimate (d := d) 1 1 (fun _ _ => false : Fin d → Fin κ → Bool) = ∅ := by
    ext i
    simp only [supportEstimate, fractionTrue_false, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    norm_num
  simp only [supportTest, supportTestExperiment_constTest]
  rw [pi_pure (fun _ : Fin κ => false), pi_pure (fun _ : Fin d => fun _ : Fin κ => false),
    PMF.pure_map, hS, supportTestDecode_empty_zero]

/-- Negative control for the size test `|Ŝ| ≤ d/4`: with `â_* = 0` instead, every coordinate is
in `Ŝ`; at `d = 1`, `|Ŝ| = 1 > 1/4` and the output is `⊥`, for every `G` and `y`. (At some inputs the
other two tests reject as well; at `G = (1)`, `y = 0` they pass, and only the size test rejects:
`decodeNoSize_control`.) -/
theorem supportTest_constFalse_bot (κ : ℕ) (G : Matrix (Fin k) (Fin 1) (ZMod r))
    (y : Fin k → ZMod r) :
    supportTest (constTest (r := r) (d₀ := d₀) (PMF.pure false)) κ 1 0 G y = PMF.pure none := by
  have hS : supportEstimate (d := 1) 1 0 (fun _ _ => false : Fin 1 → Fin κ → Bool) = {0} := by
    ext i
    fin_cases i
    simp only [supportEstimate, fractionTrue_false, Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num
  simp only [supportTest, supportTestExperiment_constTest]
  rw [pi_pure (fun _ : Fin κ => false), pi_pure (fun _ : Fin 1 => fun _ : Fin κ => false),
    PMF.pure_map, hS, supportTestDecode, ite_eq_right]
  intro h
  have := h.1
  norm_num at this

end

/-- A scalar compressor of rank one over `𝔽₂` preserves the label `1`. An unrestricted compressor
would also draw `0` with probability `1/2`, and then the test would reject. -/
theorem supportTestExperiment_full_rank :
    (supportTestExperiment (r := 2) (d₀ := 1) (fun _ y => PMF.pure (decide (y 0 = 1)))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0) true = 1 := by
  simp [supportTestExperiment, uniformRankMatrix_two_one_one_one, PMF.bind_const]

private theorem supportEstimate_two (a b : Bool) :
    supportEstimate (d := 1) 1 (1 / 2) (fun _ => ![a, b]) = if a ≠ b then {0} else ∅ := by
  have hcard : (Finset.univ.filter fun j => (![a, b] : Fin 2 → Bool) j = true).card =
      (if a then 1 else 0) + (if b then 1 else 0) := by
    cases a <;> cases b <;> decide
  ext i
  fin_cases i
  simp only [supportEstimate, Finset.mem_filter, Finset.mem_univ, true_and, fractionTrue, hcard]
  cases a <;> cases b <;> norm_num

/-- Two fresh fair outputs disagree with probability `1/2`. Exactly then the estimate selects the
only coordinate and exceeds the size bound `1/4`. Reusing one output would never reject. -/
theorem supportTest_independent_repetitions :
    (supportTest (constTest (r := 2) (d₀ := 1) (PMF.uniformOfFintype Bool)) 2 1 (1 / 2)
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0) none = 2⁻¹ := by
  have hreject (o : Fin 1 → Fin 2 → Bool) :
      none = supportTestDecode (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0
        (supportEstimate 1 (1 / 2) o) ↔ o 0 0 ≠ o 0 1 := by
    have ho : o = fun _ => ![o 0 0, o 0 1] := by
      funext i j
      fin_cases i
      fin_cases j <;> rfl
    conv_lhs => rw [ho, supportEstimate_two]
    by_cases h : o 0 0 = o 0 1
    · simp [h, supportTestDecode_empty_zero]
    · simp only [h, ne_eq, not_false_eq_true, ite_true, iff_true]
      rw [supportTestDecode, ite_eq_right]
      intro hsize
      have := hsize.1
      norm_num at this
  simp only [supportTest, supportTestExperiment_constTest]
  rw [PMF.pi_uniformOfFintype, PMF.pi_uniformOfFintype, PMF.map_apply, tsum_fintype]
  simp_rw [hreject, PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun o : Fin 1 → Fin 2 → Bool => o 0 0 ≠ o 0 1).card = 2 by decide,
    show Fintype.card (Fin 1 → Fin 2 → Bool) = 4 by decide]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- The `1 × 4` matrix `(1 1 0 0)` over `𝔽_2`. -/
def rowG4 : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 1, 0, 0]

instance subsingleton_singleton_coe {α : Type*} (a : α) : Subsingleton ↥({a} : Finset α) :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ =>
    Subtype.ext ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)⟩

/-- Small instance of `supportTestDecode`: `Ŝ = {0}`, the column `0` of `(1 1 0 0)` is `(1)`, and
`y = (1)`; the output is the word `e_0`. -/
theorem supportTestDecode_rowG4 :
    supportTestDecode rowG4 ![1] {0} = some (Pi.single 0 1) := by
  have hspec : (∀ j, j ∉ ({0} : Finset (Fin 4)) → (Pi.single 0 1 : Fin 4 → ZMod 2) j = 0) ∧
      rowG4 *ᵥ Pi.single 0 1 = ![1] := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hj
      simp [hj]
    · funext a
      fin_cases a
      simp [rowG4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [supportTestDecode, ite_eq_left]
  · congr 1
    obtain ⟨h0, h1⟩ := Classical.epsilon_spec (p := fun f' : Fin 4 → ZMod 2 =>
      (∀ j, j ∉ ({0} : Finset (Fin 4)) → f' j = 0) ∧ rowG4 *ᵥ f' = ![1]) ⟨_, hspec⟩
    set f' := Classical.epsilon fun f' : Fin 4 → ZMod 2 =>
      (∀ j, j ∉ ({0} : Finset (Fin 4)) → f' j = 0) ∧ rowG4 *ᵥ f' = ![1]
    have hj (j : Fin 4) (hj : j ≠ 0) : f' j = 0 := h0 j (by simpa using hj)
    have hsum := congrFun h1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rowG4] at hsum
    simp [hj 1 (by decide), hj 2 (by decide), hj 3 (by decide)] at hsum
    funext j
    fin_cases j
    · simpa using hsum
    · simpa using hj 1 (by decide)
    · simpa using hj 2 (by decide)
    · simpa using hj 3 (by decide)
  · refine ⟨by simp, ?_, ?_⟩
    · rw [linearIndependent_subsingleton_index_iff]
      rintro ⟨j, hj⟩ h
      rw [Finset.mem_singleton] at hj
      subst hj
      have := congrFun h 0
      simp [rowG4] at this
    · apply Submodule.subset_span
      refine ⟨0, by simp, ?_⟩
      funext a
      fin_cases a
      simp [rowG4]

/-- Boundary: `|Ŝ| = 2 > d/4 = 1` gives `⊥`. (Here the two columns are equal, so the independence
test rejects as well; `supportTestDecode_size_control` isolates the size test.) -/
example : supportTestDecode rowG4 ![1] {0, 1} = none := by
  rw [supportTestDecode, ite_eq_right]
  intro h
  have := h.1
  rw [Finset.card_pair (by decide)] at this
  norm_num at this

/-- The plausible wrong last step that forgets the size test. -/
noncomputable def decodeNoSize {r d k : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (S : Finset (Fin d)) : Option (Fin d → ZMod r) :=
  open Classical in
  if LinearIndependent (ZMod r) (fun j : S => fun a => G a j) ∧
      y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) then
    some (Classical.epsilon fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
  else none

/-- **Negative control for the size test**: at `d = 1`, `G = (1)`, `y = 0` and `Ŝ = {0}` the column
`(1)` is independent and `0` lies in its span, so only the size test (`1 > 1/4`) rejects: the support
test outputs `⊥`, the variant without the size test a word. -/
theorem decodeNoSize_control :
    supportTestDecode (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 {0} = none ∧
      decodeNoSize (!![1] : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 {0} ≠ none := by
  refine ⟨?_, ?_⟩
  · rw [supportTestDecode, ite_eq_right]
    intro h
    have := h.1
    norm_num at this
  · rw [decodeNoSize, ite_eq_left]
    · simp
    · refine ⟨?_, Submodule.zero_mem _⟩
      rw [linearIndependent_subsingleton_index_iff]
      rintro ⟨j, hj⟩ h
      have := congrFun h 0
      simp at this

/-- The plausible wrong last step that forgets the independence test. -/
noncomputable def decodeNoIndependence {r d k : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (S : Finset (Fin d)) : Option (Fin d → ZMod r) :=
  open Classical in
  if (S.card : ℝ) ≤ (d : ℝ) / 4 ∧
      y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) then
    some (Classical.epsilon fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
  else none

/-- Negative control: on `Ŝ = {2}`, whose column of `(1 1 0 0)` is zero (so not independent), and
`y = 0`, the support test outputs `⊥`, while the variant without the independence test outputs a
word. -/
example : supportTestDecode rowG4 ![0] {2} = none ∧ decodeNoIndependence rowG4 ![0] {2} ≠ none := by
  refine ⟨?_, ?_⟩
  · rw [supportTestDecode, ite_eq_right]
    rintro ⟨-, hli, -⟩
    rw [linearIndependent_subsingleton_index_iff] at hli
    exact hli ⟨2, by simp⟩ (by funext a; fin_cases a; simp [rowG4])
  · rw [decodeNoIndependence, ite_eq_left]
    · simp
    · refine ⟨by simp, ?_⟩
      have : (![0] : Fin 1 → ZMod 2) = 0 := by funext a; fin_cases a; rfl
      rw [this]
      exact Submodule.zero_mem _

/-- The `2 × 4` matrix over `𝔽_2` with columns `e₀, e₁, 0, 0`. -/
def G24 : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 1, 0, 0]

/-- The plausible wrong last step that forgets the span test. -/
noncomputable def decodeNoSpan {r d k : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (S : Finset (Fin d)) : Option (Fin d → ZMod r) :=
  open Classical in
  if (S.card : ℝ) ≤ (d : ℝ) / 4 ∧ LinearIndependent (ZMod r) (fun j : S => fun a => G a j) then
    some (Classical.epsilon fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
  else none

/-- **Negative control for the span test**: on `Ŝ = {0}` (size `1 ≤ d/4 = 1`, column `e₀`
independent) and `y = e₁`, which is not in the span of `e₀`, the support test outputs `⊥`, while the
variant without the span test outputs a word. (With `d = 2`, as for a `2 × 2` matrix, the size test
would already reject `Ŝ = {0}`; hence the two zero columns.) -/
theorem supportTestDecode_span_control :
    supportTestDecode G24 ![0, 1] {0} = none ∧ decodeNoSpan G24 ![0, 1] {0} ≠ none := by
  have hli : LinearIndependent (ZMod 2) (fun j : ({0} : Finset (Fin 4)) => fun a => G24 a j) := by
    rw [linearIndependent_subsingleton_index_iff]
    rintro ⟨j, hj⟩ h
    rw [Finset.mem_singleton] at hj
    subst hj
    have := congrFun h 0
    simp [G24] at this
  refine ⟨?_, ?_⟩
  · rw [supportTestDecode, ite_eq_right]
    rintro ⟨-, -, hspan⟩
    rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hspan
    obtain ⟨a, ha⟩ := hspan
    have := congrFun ha 1
    simp [G24] at this
  · rw [decodeNoSpan, ite_eq_left]
    · simp
    · exact ⟨by norm_num, hli⟩

/-- The plausible wrong last step with the size cutoff `d/2` in place of `d/4`. -/
noncomputable def decodeHalf {r d k : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod r))
    (y : Fin k → ZMod r) (S : Finset (Fin d)) : Option (Fin d → ZMod r) :=
  open Classical in
  if (S.card : ℝ) ≤ (d : ℝ) / 2 ∧
      LinearIndependent (ZMod r) (fun j : S => fun a => G a j) ∧
      y ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (S : Set (Fin d))) then
    some (Classical.epsilon fun f' : Fin d → ZMod r => (∀ j, j ∉ S → f' j = 0) ∧ G *ᵥ f' = y)
  else none

/-- **The size test alone rejects, at the cutoff `d/4`**: on `Ŝ = {0, 1}` the columns `e₀, e₁` of
`G24` are independent and `y = (1, 1) = e₀ + e₁` lies in their span, but `|Ŝ| = 2 > d/4 = 1`: the
support test outputs `⊥`, while the variant with the cutoff `d/2 = 2` outputs a word. -/
theorem supportTestDecode_size_control :
    supportTestDecode G24 ![1, 1] {0, 1} = none ∧ decodeHalf G24 ![1, 1] {0, 1} ≠ none := by
  have hli : LinearIndependent (ZMod 2)
      (fun j : ({0, 1} : Finset (Fin 4)) => fun a => G24 a j) := by
    have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 4))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩} := by decide
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    rw [huniv, Finset.sum_pair (by decide)] at h0 h1
    simp [G24] at h0 h1
    obtain ⟨i, hi⟩ := i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h0
    · exact h1
  have hspan : (![1, 1] : Fin 2 → ZMod 2) ∈ Submodule.span (ZMod 2)
      ((fun j a => G24 a j) '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4))) := by
    have : (![1, 1] : Fin 2 → ZMod 2) = (fun a => G24 a 0) + (fun a => G24 a 1) := by
      funext a; fin_cases a <;> rfl
    rw [this]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
      (Submodule.subset_span ⟨1, by simp, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [supportTestDecode, ite_eq_right]
    intro h
    have := h.1
    rw [Finset.card_pair (by decide)] at this
    norm_num at this
  · rw [decodeHalf, ite_eq_left]
    · simp
    · refine ⟨?_, hli, hspan⟩
      rw [Finset.card_pair (by decide)]; norm_num

/-! ### `reusedWord` -/

theorem mem_support_uniformNonzero_three (x : ZMod 3) :
    x ∈ (uniformNonzero 3).support ↔ x ≠ 0 := by
  have hne : (Finset.univ.erase (0 : ZMod 3)).Nonempty := ⟨1, by decide⟩
  rw [uniformNonzero, dite_eq_left hne, PMF.mem_support_uniformOfFinset_iff]
  simp

/-- Boundary: with `d > m` there are no distinct indices, and the law is the point mass at `0`. -/
example (e : Fin 1 → ZMod 3) : reusedWord 3 2 1 e = PMF.pure 0 := by
  rw [reusedWord, dite_eq_right (by norm_num)]

/-- Small instance: for `e = (1, 0)` and `d = m = 2`, the word `(1, 0)` can occur (indices in
order, `ξ = (1, 1)`). -/
example : (![1, 0] : Fin 2 → ZMod 3) ∈ (reusedWord 3 2 2 ![1, 0]).support := by
  rw [reusedWord, dite_eq_left (le_refl 2), PMF.mem_support_bind_iff]
  refine ⟨Function.Embedding.refl _, by simp [PMF.mem_support_iff], ?_⟩
  rw [PMF.support_map]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · rw [PMF.mem_support_pi_iff]
    exact fun _ => (mem_support_uniformNonzero_three 1).mpr (by decide)
  · funext l
    fin_cases l <;> simp

/-- **The indices are in random order**: for `e = (1, 0)` and `d = m = 2`, the word `(0, 1)` occurs
(indices `(1, 0)`, `ξ = (1, 1)`). -/
theorem mem_reusedWord_swapped :
    (![0, 1] : Fin 2 → ZMod 3) ∈ (reusedWord 3 2 2 ![1, 0]).support := by
  rw [reusedWord, dite_eq_left (le_refl 2), PMF.mem_support_bind_iff]
  refine ⟨⟨fun l => if l = 0 then 1 else 0, by decide⟩, by simp [PMF.mem_support_iff], ?_⟩
  rw [PMF.support_map]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · rw [PMF.mem_support_pi_iff]
    exact fun _ => (mem_support_uniformNonzero_three 1).mpr (by decide)
  · funext l
    fin_cases l <;> simp

/-- **The scalars are applied**: for `e = (1, 0)` and `d = m = 2`, the word `(2, 0)` occurs (indices in
order, `ξ = (2, 2)`). -/
theorem mem_reusedWord_scaled :
    (![2, 0] : Fin 2 → ZMod 3) ∈ (reusedWord 3 2 2 ![1, 0]).support := by
  rw [reusedWord, dite_eq_left (le_refl 2), PMF.mem_support_bind_iff]
  refine ⟨Function.Embedding.refl _, by simp [PMF.mem_support_iff], ?_⟩
  rw [PMF.support_map]
  refine ⟨fun _ => 2, ?_, ?_⟩
  · rw [PMF.mem_support_pi_iff]
    exact fun _ => (mem_support_uniformNonzero_three 2).mpr (by decide)
  · funext l
    fin_cases l <;> simp

/-- A plausible wrong law with the indices in order: the first `d` positions `0, …, d-1` (for
`d = m`, the only sorted choice of distinct indices). -/
noncomputable def reusedWordInOrder (r : ℕ) [NeZero r] (d m : ℕ) (e : Fin m → ZMod r) :
    PMF (Fin d → ZMod r) :=
  if h : d ≤ m then
    (PMF.pi fun _ : Fin d => uniformNonzero r).map fun ξ l => ξ l * e (Fin.castLE h l)
  else PMF.pure 0

/-- Negative control: with the indices in order the word `(0, 1)` cannot occur (its coordinate `0` is
`ξ₀ e₀ = ξ₀ ≠ 0`). -/
theorem mutant_reusedWordInOrder :
    (![0, 1] : Fin 2 → ZMod 3) ∉ (reusedWordInOrder 3 2 2 ![1, 0]).support := by
  rw [reusedWordInOrder, dite_eq_left (le_refl 2), PMF.support_map]
  rintro ⟨ξ, hξ, h⟩
  rw [PMF.mem_support_pi_iff] at hξ
  have := congrFun h 0
  simp at this
  exact (mem_support_uniformNonzero_three _).mp (hξ 0) this

/-- A plausible wrong law without the scalars: `f = (e_{i_l})_l`. -/
noncomputable def reusedWordNoScalar (r : ℕ) [NeZero r] (d m : ℕ) (e : Fin m → ZMod r) :
    PMF (Fin d → ZMod r) :=
  if h : d ≤ m then
    haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
    (PMF.uniformOfFintype (Fin d ↪ Fin m)).map fun idx l => e (idx l)
  else PMF.pure 0

/-- Negative control: without scalars every coordinate of the word is a coordinate of `e = (1, 0)`, so
`(2, 0)` cannot occur. -/
theorem mutant_reusedWordNoScalar :
    (![2, 0] : Fin 2 → ZMod 3) ∉ (reusedWordNoScalar 3 2 2 ![1, 0]).support := by
  rw [reusedWordNoScalar, dite_eq_left (le_refl 2), PMF.support_map]
  rintro ⟨idx, -, h⟩
  have h0 := congrFun h 0
  have key : ∀ j : Fin 2, (![1, 0] : Fin 2 → ZMod 3) j ≠ 2 := by decide
  exact key (idx 0) (by simpa using h0)

/-- With distinct indices and `e = (1, 0)`, `d = m = 2`, exactly one coordinate of the word is
non-zero, so the zero word has mass `0`. -/
theorem reusedWord_three_two_two_zero : reusedWord 3 2 2 ![1, 0] 0 = 0 := by
  rw [reusedWord, dite_eq_left (le_refl 2), PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
  rintro ⟨idx, -, h⟩
  rw [PMF.support_map] at h
  obtain ⟨ξ, hξ, hzero⟩ := h
  rw [PMF.mem_support_pi_iff] at hξ
  obtain ⟨l, hl⟩ : ∃ l, idx l = 0 := (Finite.injective_iff_surjective.mp idx.injective) 0
  have := congrFun hzero l
  simp only [hl, Pi.zero_apply] at this
  exact (mem_support_uniformNonzero_three _).mp (hξ l) (by simpa using this)

/-- The plausible wrong law with independent (not distinct) indices. -/
noncomputable def iidIndexWord : PMF (Fin 2 → ZMod 3) :=
  (PMF.uniformOfFintype (Fin 2 → Fin 2)).bind fun idx =>
    (PMF.pi fun _ : Fin 2 => uniformNonzero 3).map fun ξ l =>
      ξ l * (![1, 0] : Fin 2 → ZMod 3) (idx l)

/-- Negative control: with independent indices both can hit the zero coordinate of `e`, and the
zero word has positive mass. -/
example : iidIndexWord 0 ≠ 0 ∧ reusedWord 3 2 2 ![1, 0] 0 = 0 := by
  refine ⟨?_, reusedWord_three_two_two_zero⟩
  rw [Ne, PMF.apply_eq_zero_iff, not_not, iidIndexWord, PMF.mem_support_bind_iff]
  refine ⟨fun _ => 1, by simp [PMF.mem_support_iff], ?_⟩
  rw [PMF.support_map]
  refine ⟨fun _ => 1, ?_, ?_⟩
  · rw [PMF.mem_support_pi_iff]
    exact fun _ => (mem_support_uniformNonzero_three 1).mpr (by decide)
  · funext l
    simp

/-- **The scalars are not one shared scalar**: for `e = (1, 1)` and `d = m = 2`, the word `(1, 2)`
occurs (indices in order, `ξ = (1, 2)`): two equal non-zero batch entries give different target
values. This is a support fact; it does not show that the scalars are independent (a dependent pair
can also give unequal values). The joint law of the tuple and the `d` multipliers is checked by its
point masses in `Sanity/Amplifier.lean` (`trialDraw_apply`, against a shared-multiplier and a
pairwise-only draw; gate 1 delta external audit, group 2, finding F4). -/
theorem mem_reusedWord_two_scalars :
    (![1, 2] : Fin 2 → ZMod 3) ∈ (reusedWord 3 2 2 ![1, 1]).support := by
  rw [reusedWord, dite_eq_left (le_refl 2), PMF.mem_support_bind_iff]
  refine ⟨Function.Embedding.refl _, by simp [PMF.mem_support_iff], ?_⟩
  rw [PMF.support_map]
  refine ⟨![1, 2], ?_, ?_⟩
  · rw [PMF.mem_support_pi_iff]
    intro l; fin_cases l
    · exact (mem_support_uniformNonzero_three 1).mpr (by decide)
    · exact (mem_support_uniformNonzero_three 2).mpr (by decide)
  · funext l
    fin_cases l <;> simp

/-- A plausible wrong law with one scalar shared by all coordinates: `f = (ξ e_{i_l})_l`. -/
noncomputable def reusedWordSharedScalar (r : ℕ) [NeZero r] (d m : ℕ) (e : Fin m → ZMod r) :
    PMF (Fin d → ZMod r) :=
  if h : d ≤ m then
    haveI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
    (PMF.uniformOfFintype (Fin d ↪ Fin m)).bind fun idx =>
      (uniformNonzero r).map fun ξ l => ξ * e (idx l)
  else PMF.pure 0

/-- Negative control: with one shared scalar the two coordinates of the word for `e = (1, 1)` are
equal, so `(1, 2)` cannot occur (the gate 1a external audit, group 3, example A4, shows that this
mutant falsifies the domination of `lem:batch-reuse`). -/
theorem mutant_reusedWordSharedScalar :
    (![1, 2] : Fin 2 → ZMod 3) ∉ (reusedWordSharedScalar 3 2 2 ![1, 1]).support := by
  rw [reusedWordSharedScalar, dite_eq_left (le_refl 2), PMF.mem_support_bind_iff]
  rintro ⟨idx, -, h⟩
  rw [PMF.support_map] at h
  obtain ⟨ξ, -, hξ⟩ := h
  have h0 := congrFun hξ 0
  have h1 := congrFun hξ 1
  have key : ∀ j : Fin 2, (![1, 1] : Fin 2 → ZMod 3) j = 1 := by decide
  simp only [key, mul_one] at h0 h1
  rw [h0] at h1
  revert h1; decide

/-! ### Non-vacuity of the statements' hypotheses and bounds -/

/-- The hypotheses of `lem:support-test` hold together: at `r = 3`, `n = 1` (`d₀ = 3`, `d = 5`) and
`τ = 0`, the test `[y = 0]` has gap `1 - 1/27 ≥ γ = 1/2`, and the zero word is revealing and light. -/
example : (1 / 2 : ℝ) ≤ gap (zeroTest (r := 3) (d₀ := 2 * 1 + 1) (d := 4 * 1 + 1)) 0 ∧
    IsRevealing (zeroTest (r := 3) (d₀ := 2 * 1 + 1) (d := 4 * 1 + 1)) (1 / 2) 0 ∧
    IsLight (0 : Fin (4 * 1 + 1) → ZMod 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gap_zeroTest_zero]
    norm_num
  · rw [IsRevealing, acc_zeroTest_zero, accStar_zeroTest]
    norm_num [abs_of_nonneg]
  · rw [IsLight]
    norm_num

private theorem rank_single_column {r a : ℕ} [Fact r.Prime]
    (A : Matrix (Fin a) (Fin 1) (ZMod r)) :
    A.rank = 1 ↔ A.col 0 ≠ 0 := by
  have hrange : Set.range A.col = {A.col 0} :=
    Set.range_eq_singleton fun j => congrArg A.col (Subsingleton.elim j 0)
  rw [← A.finrank_span_range_col, hrange]
  by_cases h : A.col 0 = 0
  · rw [h, Submodule.span_zero_singleton, finrank_bot]
    simp
  · simp [finrank_span_singleton h, h]

private theorem mem_uniformRankMatrix_of_nonempty {r a b k : ℕ} [NeZero r]
    (h : ∃ A : Matrix (Fin a) (Fin b) (ZMod r), A.rank = k)
    (A : Matrix (Fin a) (Fin b) (ZMod r)) :
    A ∈ (uniformRankMatrix r a b k).support ↔ A.rank = k := by
  obtain ⟨B, hB⟩ := h
  have hne : (Finset.univ.filter fun M : Matrix (Fin a) (Fin b) (ZMod r) =>
      M.rank = k).Nonempty := ⟨B, by simp [hB]⟩
  rw [uniformRankMatrix, dite_eq_left hne, PMF.mem_support_uniformOfFinset_iff]
  simp

/-- In `lem:syndrome`(b) at `r = 2` and `n = 1`, each full-rank `G` has exactly one sampled
column `Ã` that can produce it. Its kernel has dimension one and a unique nonzero vector. -/
theorem lem_syndrome_two_one (h : Statements.lem_syndrome) (r : ℕ) [Fact r.Prime] (hr : r = 2)
    (G : Matrix (Fin 4) (Fin 5) (ZMod r)) (hG : G.rank = 4) :
    ∃! A : Matrix (Fin 5) (Fin 1) (ZMod r),
      A ∈ (uniformRankMatrix r 5 1 1).support ∧ G ∈ (leftKernelBasisLaw r 4 A).support := by
  obtain ⟨hlaw, hcancel⟩ := (h r 1 le_rfl).2.1
  have hGmem := (mem_uniformRankMatrix_of_nonempty ⟨G, hG⟩ G).mpr hG
  rw [← hlaw, PMF.mem_support_bind_iff] at hGmem
  obtain ⟨A, hA, hGA⟩ := hGmem
  let K := LinearMap.ker G.mulVecLin
  have hdim : Module.finrank (ZMod r) K = 1 := by
    have hrank := G.mulVecLin.finrank_range_add_finrank_ker
    rw [G.finrank_range_mulVecLin, hG, Module.finrank_fin_fun] at hrank
    change 4 + Module.finrank (ZMod r) K = 5 at hrank
    omega
  let : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card K = 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r), hdim, ZMod.card, hr]
    norm_num
  obtain ⟨v, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hcard
  have hrankSample (B : Matrix (Fin 5) (Fin 1) (ZMod r))
      (hB : B ∈ (uniformRankMatrix r 5 1 1).support) : B.rank = 1 := by
    let C : Matrix (Fin 5) (Fin 1) (ZMod r) := !![1; 0; 0; 0; 0]
    have hC : C.rank = 1 := by
      apply (rank_single_column C).mpr
      intro hzero
      have := congrFun hzero 0
      simp [C, Matrix.col] at this
    exact (mem_uniformRankMatrix_of_nonempty ⟨C, hC⟩ B).mp hB
  have hcol (B : Matrix (Fin 5) (Fin 1) (ZMod r))
      (hB : B ∈ (uniformRankMatrix r 5 1 1).support) (hGB : G ∈ (leftKernelBasisLaw r 4 B).support) :
      B.col 0 = (v : Fin 5 → ZMod r) := by
    have hB := hrankSample B hB
    have hmul : B *ᵥ (fun _ => 1) = B.col 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col]
    have hker : B.col 0 ∈ K := by
      rw [show K = LinearMap.ker G.mulVecLin from rfl, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hc := hcancel (fun _ => 1) 0 B hB G hGB
      change G *ᵥ (B *ᵥ (fun _ => 1) + 0) = G *ᵥ 0 at hc
      simpa only [add_zero, Matrix.mulVec_zero, hmul] using hc
    let u : K := ⟨B.col 0, hker⟩
    have hu : u ≠ 0 := fun he => (rank_single_column B).mp hB (congrArg Subtype.val he)
    exact congrArg Subtype.val (huniq u hu)
  refine ⟨A, ⟨hA, hGA⟩, ?_⟩
  intro B hB
  ext i j
  rw [Subsingleton.elim j 0]
  exact congrFun ((hcol B hB.1 hB.2).trans (hcol A hA hGA).symm) i

/-- The test `[X = 0]` for a `1 × 1` matrix over `𝔽_2`. -/
def compressionZeroTest (X : Matrix (Fin 1) (Fin 1) (ZMod 2)) : ℝ :=
  if X = 0 then 1 else 0

/-- Average of the zero test using full-rank `1 × 2` compressors over `𝔽_2`. -/
noncomputable def compressionZeroAverage (G : Matrix (Fin 2) (Fin 1) (ZMod 2)) : ℝ :=
  ∑ M : Matrix (Fin 1) (Fin 2) (ZMod 2), (uniformRankMatrix 2 1 2 1 M).toReal *
    compressionZeroTest (M * G)

/-- The zero test has mean `1/2` and variance `1/4`. At `r = 2`, `k = d = 1`, `k' = 2`,
`lem:compression-variance` preserves that mean and bounds the compressed variance by `1/8`.
The pointwise average in the conclusion uses the full-rank compressor law. -/
theorem lem_compression_variance_two_one_two (h : Statements.lem_compression_variance) :
    (𝔼 G, compressionZeroAverage G) = 1 / 2 ∧
    (𝔼 G, (compressionZeroAverage G - 1 / 2) ^ 2) ≤ 1 / 8 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have htest : ∀ X, 0 ≤ compressionZeroTest X ∧ compressionZeroTest X ≤ 1 := by
    intro X
    unfold compressionZeroTest
    split <;> norm_num
  have hmean : (𝔼 X, compressionZeroTest X) = 1 / 2 := by
    have hcard : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by
      change Fintype.card (Fin 1 → Fin 1 → ZMod 2) = 2
      simp [ZMod.card]
    simp [compressionZeroTest, Finset.expect, hcard, NNRat.smul_def]
  have hvar : (𝔼 X, (compressionZeroTest X - 1 / 2) ^ 2) = 1 / 4 := by
    have hcenter (X : Matrix (Fin 1) (Fin 1) (ZMod 2)) :
        (compressionZeroTest X - 1 / 2) ^ 2 = 1 / 4 := by
      unfold compressionZeroTest
      split <;> norm_num
    exact (Finset.expect_congr rfl (fun X _ => hcenter X)).trans (Fintype.expect_const _)
  have hbound := h 2 1 1 2 (by decide) (by decide) compressionZeroTest htest
  change (𝔼 G, compressionZeroAverage G) = _ ∧
    (𝔼 G, (compressionZeroAverage G - 𝔼 G', compressionZeroAverage G') ^ 2) ≤ _ at hbound
  rw [hmean] at hbound
  refine ⟨hbound.1, ?_⟩
  have hvariance := hbound.2
  rw [hbound.1, hvar] at hvariance
  norm_num at hvariance
  exact hvariance

/-- For `r = 2`, `τ = 1/8`, `d = 1`, the batch of length `256` with 16 initial ones has
the prescribed weight and size. For the word `[1]`, the pointwise clause of `lem:batch-reuse`
gives the lower bound `(3/4) · (1/16) = 3/64`. -/
theorem lem_batch_reuse_one_bit (h : Statements.lem_batch_reuse) :
    let e : Fin 256 → ZMod 2 := fun i => if i.val < 16 then 1 else 0
    (3 / 64 : ℝ) ≤ (reusedWord 2 1 256 e (fun _ => 1)).toReal := by
  intro e
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hweight : hammingNorm e = 16 := by
    change (Finset.univ.filter fun i : Fin 256 => e i ≠ 0).card = 16
    have hfilter : (Finset.univ.filter fun i : Fin 256 => e i ≠ 0) =
        Finset.univ.filter (fun i : Fin 256 => i.val < 16) := by
      ext i
      by_cases hi : i.val < 16 <;> simp [e, hi]
    rw [hfilter, Fin.card_filter_val_lt]
    decide
  have hτ : tauBar 2 (1 / 8) = 1 / 16 := by norm_num [tauBar]
  have hsize : 16 * ((1 : ℕ) : ℝ) ^ 2 / tauBar 2 (1 / 8) ≤ (256 : ℕ) := by
    rw [hτ]
    norm_num
  have hbatch : |(hammingNorm e : ℝ) - tauBar 2 (1 / 8) * (256 : ℕ)| ≤
      tauBar 2 (1 / 8) * (256 : ℕ) / (16 * ((1 : ℕ) : ℝ)) := by
    rw [hweight, hτ]
    norm_num
  have hfresh : (replacementNoiseVec 2 (1 / 8) 1 (fun _ => 1)).toReal = 1 / 16 := by
    rw [replacementNoiseVec, PMF.pi_apply, Fin.prod_univ_one,
      Sanity.Assumptions.replacementNoise_apply_toReal 2 (by norm_num) (by norm_num)]
    norm_num
  have hpoint := (h 2 (1 / 8) (by norm_num) (by norm_num) 1 le_rfl 256 hsize).1
    e hbatch (fun _ => 1)
  rw [hfresh] at hpoint
  norm_num at hpoint ⊢
  exact hpoint

/-- **`lem:support-test` is non-trivial on an instance where all its hypotheses hold** (gate 1a
external audit, group 3, finding 5): at `r = 3`, `n = 10` (`d₀ = 21`, `d = 41`), `τ = 0`, the test
`[y = 0]` (gap `1 - 3^{-21} ≥ γ = 1/2`, a threshold a test can reach), the revealing light word `0`,
`κ = 128000` and `â_* = acc_*`, the statement's own bound
`(64 · 41 · 4 + 1) 3^{-10} + 82 e^{-250}` is below `1`: the support test recovers the word with
positive probability. Derived from the statement (a hypothesis), so a change in its constants
changes this check. The prime is a variable with `r = 3`, so that the instances match the
statement's. -/
theorem lem_support_test_nontrivial (h : Statements.lem_support_test) (r : ℕ) [Fact r.Prime]
    (hr : r = 3) :
    Pr[(uniformRankMatrix r (3 * 10 + 1) (4 * 10 + 1) (3 * 10 + 1)).bind fun G =>
        supportTest (zeroTest (r := r) (d₀ := 2 * 10 + 1) (d := 4 * 10 + 1)) 128000 (1 / 2)
          (accStar (zeroTest (r := r) (d₀ := 2 * 10 + 1) (d := 4 * 10 + 1))) G (G *ᵥ 0),
        {o | o ≠ some 0}] < 1 := by
  have h3 : ((r : ℝ) ^ (2 * 10 + 1))⁻¹ ≤ 1 / 4 := by subst hr; norm_num
  have hgap : (1 / 2 : ℝ) ≤ gap (zeroTest (r := r) (d₀ := 2 * 10 + 1) (d := 4 * 10 + 1)) 0 := by
    rw [gap_zeroTest_zero]; linarith
  have hrev : IsRevealing (zeroTest (r := r) (d₀ := 2 * 10 + 1) (d := 4 * 10 + 1)) (1 / 2) 0 := by
    rw [IsRevealing, acc_zeroTest_zero, accStar_zeroTest, abs_of_nonneg (by linarith)]; linarith
  have hlight : IsLight (0 : Fin (4 * 10 + 1) → ZMod r) := by
    rw [IsLight]; norm_num
  refine lt_of_le_of_lt (h r (by omega) 10 0 le_rfl zero_le_one zeroTest (1 / 2) (by norm_num)
    (by norm_num) hgap 0 hrev hlight 128000 (by norm_num) (accStar zeroTest)
    (by rw [sub_self, abs_zero]; norm_num)) ?_
  subst hr
  have he : Real.exp (-250) ≤ 1 / 251 := by
    have h1 : (251 : ℝ) ≤ Real.exp 250 := by linarith [Real.add_one_le_exp (250 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  norm_num
  linarith

/-- **`lem:column-test`(b) is non-trivial on an instance where its hypotheses hold**: at `r = 3`,
`n = 64` (`d = 257`), `τ = 0 ≤ 1/8` and the test `[y = 0]` with `γ = 1/2 ≤ gap`, the statement's lower
bound `γ/2 - e^{-257/32}` on the probability of a revealing light word is positive. -/
theorem lem_column_test_nontrivial (h : Statements.lem_column_test) (r : ℕ) [Fact r.Prime]
    (hr : r = 3) :
    0 < Pr[replacementNoiseVec r 0 (4 * 64 + 1),
      {f | IsRevealing (zeroTest (r := r) (d₀ := 2 * 64 + 1) (d := 4 * 64 + 1)) (1 / 2) f ∧
        IsLight f}] := by
  have h3 : ((r : ℝ) ^ (2 * 64 + 1))⁻¹ ≤ 1 / 4 := by subst hr; norm_num
  have hgap : (1 / 2 : ℝ) ≤ gap (zeroTest (r := r) (d₀ := 2 * 64 + 1) (d := 4 * 64 + 1)) 0 := by
    rw [gap_zeroTest_zero]; linarith
  refine lt_of_lt_of_le ?_ (((h r 64 0 le_rfl zero_le_one zeroTest (1 / 2) (by norm_num)
    (by norm_num)).2 hgap).2 (by norm_num))
  have he : Real.exp (-((4 * 64 + 1 : ℕ) : ℝ) / 32) < 1 / 4 := by
    have h1 : (257 / 32 + 1 : ℝ) ≤ Real.exp (257 / 32) := Real.add_one_le_exp _
    rw [show -((4 * 64 + 1 : ℕ) : ℝ) / 32 = -(257 / 32) by norm_num, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

/-- **`lem:validation` is non-trivial**: at `r = 3`, `n = 1`, `m = 54` the statement's bound
`3 e^{-3}` is below `1`. -/
theorem lem_validation_nontrivial (h : Statements.lem_validation) (r : ℕ) [Fact r.Prime]
    (hr : r = 3) :
    Pr[PMF.uniformOfFintype (Matrix (Fin 54) (Fin 1) (ZMod r) × (Fin 54 → ZMod r)),
        {Ab | ∃ s' : Fin 1 → ZMod r,
          ((54 : ℕ) : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s' = Ab.2 i).card : ℝ)}] <
      1 := by
  refine lt_of_le_of_lt (h r (by omega) 54 1) ?_
  subst hr
  have h1 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  rw [show -((54 : ℕ) : ℝ) / 18 = -3 by norm_num, Real.exp_neg]
  have h2 : (Real.exp 3)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  push_cast
  linarith

/-- **`lem:validation` at the boundary `m = 0`** (gate 1 delta external audit, group 2, finding F7):
the statement allows `m = 0`; there the event has probability `1` (the empty count of agreements
meets `m/2 = 0`) and the bound is `r^n ≥ 1`, so the instance holds trivially, without
`lem:hoeffding` (which needs at least one variable and a positive deviation `m/6`). -/
theorem lem_validation_zero (r : ℕ) [Fact r.Prime] (n : ℕ) :
    Pr[PMF.uniformOfFintype (Matrix (Fin 0) (Fin n) (ZMod r) × (Fin 0 → ZMod r)),
        {Ab | ∃ s' : Fin n → ZMod r,
          ((0 : ℕ) : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s' = Ab.2 i).card : ℝ)}] = 1 ∧
      1 ≤ (r : ℝ) ^ n * Real.exp (-((0 : ℕ) : ℝ) / 18) := by
  have huniv : {Ab : Matrix (Fin 0) (Fin n) (ZMod r) × (Fin 0 → ZMod r) | ∃ s' : Fin n → ZMod r,
      ((0 : ℕ) : ℝ) / 2 ≤ ((Finset.univ.filter fun i => Ab.1 i ⬝ᵥ s' = Ab.2 i).card : ℝ)} =
      Set.univ := by
    ext Ab
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨0, by simp⟩
  refine ⟨?_, ?_⟩
  · rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
      ENNReal.toReal_one]
  · have hr : (1 : ℝ) ≤ r := by exact_mod_cast (Fact.out : r.Prime).one_lt.le
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact one_le_pow₀ hr

/-- **The last part of `lem:batch-reuse` is non-trivial on an instance where its hypotheses hold**:
at `r = 3`, `τ = 1/8` (`τ̄ = 1/12`), `d = 1`, `m = 18432 ≥ 16 d²/τ̄ = 192`, the statement's bound
`2 e^{-2}` on the probability of an atypical batch is below `1`. -/
theorem lem_batch_reuse_nontrivial (h : Statements.lem_batch_reuse) (r : ℕ) [Fact r.Prime]
    (hr : r = 3) :
    Pr[replacementNoiseVec r (1 / 8) 18432,
        {e | tauBar r (1 / 8) * ((18432 : ℕ) : ℝ) / (16 * ((1 : ℕ) : ℝ)) <
          |(hammingNorm e : ℝ) - tauBar r (1 / 8) * ((18432 : ℕ) : ℝ)|}] < 1 := by
  have ht : tauBar r (1 / 8) = 1 / 12 := by subst hr; norm_num [tauBar]
  refine lt_of_le_of_lt (h r (1 / 8) (by norm_num) (by norm_num) 1 le_rfl 18432
    (by rw [ht]; norm_num)).2 ?_
  have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [ht, show -(1 / 12 * ((18432 : ℕ) : ℝ)) / (768 * ((1 : ℕ) : ℝ) ^ 2) = -2 by norm_num,
    Real.exp_neg]
  have h2 : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  linarith

/-- **`lem:hoeffding` applies, with its hypotheses `𝗄 ≥ 1` and `𝖫 > 0` (`252fd8d2`), at a use of the
paper's form, and is non-trivial there**: `𝗄 = 50` independent fair indicators (`𝖫 = 1`), deviation
`25`: `Pr[|S - E S| ≥ 25] ≤ 2e^{-25} < 1` (here `|S - E S| ≤ 25` always, so the event is
`S ∈ {0, 50}`). -/
theorem lem_hoeffding_nontrivial (h : Statements.lem_hoeffding) :
    Pr[PMF.pi fun _ : Fin 50 => PMF.uniformOfFintype Bool,
      {ω | (25 : ℝ) ≤ |∑ i, (if ω i = true then 1 else 0 : ℝ) -
        ∑ ω' : Fin 50 → Bool, ((PMF.pi fun _ : Fin 50 => PMF.uniformOfFintype Bool) ω').toReal *
          ∑ i, (if ω' i = true then 1 else 0 : ℝ)|}] < 1 := by
  have := h.1 (Fin 50) (fun _ => Bool) (fun _ => PMF.uniformOfFintype Bool)
    (fun _ b => if b = true then 1 else 0) 1 (by simp) one_pos
    (fun _ => ⟨0, fun x _ => by cases x <;> norm_num⟩) 25 (by norm_num)
  refine lt_of_le_of_lt this.2 ?_
  have h1 : (2 : ℝ) < Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  rw [show -(2 * (25 : ℝ) ^ 2) / ((Fintype.card (Fin 50) : ℕ) * 1 ^ 2) = -25 by simp; norm_num,
    Real.exp_neg]
  have : (Real.exp 25)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h1
  linarith

end LevelledHE.Sanity.Prefix

end
