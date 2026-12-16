module

public import LevelledHE.Statements.lem_samples_to_mask
public import LevelledHE.Proofs.lem_syndrome
public import LevelledHE.Lib.Amplification.TopUp
public import LevelledHE.Lib.Assumptions.Noise
public import LevelledHE.Lib.Reductions.Prefix
public import LevelledHE.Lib.Syndrome.Symmetry
public import LevelledHE.Sanity.Prefix
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.PMF.UniformImage
public import CslibFrontier.Probability.PMF.UniformSubset
public import CslibFrontier.Probability.StatisticalDistance.Filter

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.Syndrome
open scoped Matrix ENNReal

private def takeRows {R : Type} {k a d : ℕ} (hk : k ≤ a) (G : Matrix (Fin a) (Fin d) R) :
    Matrix (Fin k) (Fin d) R :=
  G.submatrix (Fin.castLE hk) id

private theorem takeRows_mulVec {R : Type} [NonUnitalNonAssocSemiring R] {k a d : ℕ}
    (hk : k ≤ a) (G : Matrix (Fin a) (Fin d) R) (f : Fin d → R) :
    (takeRows hk G) *ᵥ f = (G *ᵥ f) ∘ Fin.castLE hk := rfl

private theorem takeRows_mul {r k a d : ℕ} [Fact r.Prime]
    (hk : k ≤ a) (G : Matrix (Fin a) (Fin d) (ZMod r)) (U : Matrix (Fin d) (Fin d) (ZMod r)) :
    takeRows hk (G * U) = takeRows hk G * U := rfl

private theorem takeRows_rank_eq {r k a d : ℕ} [Fact r.Prime] (hk : k ≤ a)
    {G : Matrix (Fin a) (Fin d) (ZMod r)} (hG : G.rank = a) :
    (takeRows hk G).rank = k := by
  apply (row_independent_iff_rank _).mp
  exact ((row_independent_iff_rank G).mpr hG).comp (Fin.castLE hk) (Fin.castLE_injective hk)

private theorem rank_eq_of_mem_uniformRankMatrix {r a d k : ℕ} [Fact r.Prime]
    (hne : ∃ G : Matrix (Fin a) (Fin d) (ZMod r), G.rank = k)
    {G : Matrix (Fin a) (Fin d) (ZMod r)} (hG : G ∈ (uniformRankMatrix r a d k).support) :
    G.rank = k := by
  classical
  have hs : (Finset.univ.filter
      fun G : Matrix (Fin a) (Fin d) (ZMod r) => G.rank = k).Nonempty := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, by simp [hA]⟩
  simpa only [uniformRankMatrix, dite_eq_left hs, PMF.mem_support_uniformOfFinset_iff,
    Finset.mem_filter, Finset.mem_univ, true_and] using hG

private theorem uniformRankMatrix_map_mul_right {r a d : ℕ} [Fact r.Prime]
    (ha : a ≤ d) {U V : Matrix (Fin d) (Fin d) (ZMod r)}
    (hUV : U * V = 1) (hVU : V * U = 1) :
    (uniformRankMatrix r a d a).map (· * U) = uniformRankMatrix r a d a := by
  classical
  let S := Finset.univ.filter (fun G : Matrix (Fin a) (Fin d) (ZMod r) => G.rank = a)
  obtain ⟨G, hG⟩ := exists_rank_eq_height (r := r) ha
  have hS : S.Nonempty := ⟨G, by simp [S, hG]⟩
  have hinj : Function.Injective (fun X : Matrix (Fin a) (Fin d) (ZMod r) => X * U) := by
    intro X Y h
    simpa only [Matrix.mul_assoc, hUV, Matrix.mul_one] using congrArg (· * V) h
  have himage : S.image (· * U) = S := by
    ext X
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (rank_mul_eq_of_mul_eq_one_right Y hUV).trans hY
    · intro hX
      exact ⟨X * V, (rank_mul_eq_of_mul_eq_one_right X hVU).trans hX,
        by simp only [Matrix.mul_assoc, hVU, Matrix.mul_one]⟩
  change (if h : S.Nonempty then PMF.uniformOfFinset S h else PMF.pure 0).map (· * U) =
    (if h : S.Nonempty then PMF.uniformOfFinset S h else PMF.pure 0)
  rw [dite_eq_left hS, PMF.map_uniformOfFinset_of_injOn S hS hinj.injOn]
  ext X
  simp only [PMF.uniformOfFinset_apply, himage]

/-- A prefix of the ordered rows of a uniform full-row-rank matrix is uniform at full row rank. -/
private theorem uniformRankMatrix_map_takeRows {r k a d : ℕ} [Fact r.Prime]
    (hk : k ≤ a) (ha : a ≤ d) :
    (uniformRankMatrix r a d a).map (takeRows hk) = uniformRankMatrix r k d k := by
  classical
  let p := (uniformRankMatrix r a d a).map (takeRows hk)
  let S := Finset.univ.filter (fun G : Matrix (Fin k) (Fin d) (ZMod r) => G.rank = k)
  obtain ⟨X, hX⟩ := exists_rank_eq_height (r := r) (hk.trans ha)
  have hS : S.Nonempty := ⟨X, by simp [S, hX]⟩
  change p = if h : S.Nonempty then PMF.uniformOfFinset S h else PMF.pure 0
  rw [dite_eq_left hS]
  apply PMF.pmf_eq_uniformOfFinset_of_ite_const (c := p X) hS
  intro Y
  by_cases hY : Y ∈ S
  · rw [ite_eq_left hY]
    have hy : Y.rank = k := by simpa [S] using hY
    obtain ⟨U, V, hUV, hVU, hXY⟩ := exists_mul_eq_of_rank_eq_height X Y hX hy
    have hinj : Function.Injective (fun Z : Matrix (Fin k) (Fin d) (ZMod r) => Z * U) := by
      intro Z W h
      simpa only [Matrix.mul_assoc, hUV, Matrix.mul_one] using congrArg (· * V) h
    have hmap : p.map (· * U) = p := by
      calc
        _ = ((uniformRankMatrix r a d a).map (· * U)).map (takeRows hk) := by
          simp only [p, PMF.map_comp, Function.comp_def, takeRows_mul]
        _ = p := by rw [uniformRankMatrix_map_mul_right ha hUV hVU]
    rw [← hXY, ← congrFun (congrArg DFunLike.coe hmap) (X * U)]
    exact PMF.map_apply_of_injective p hinj X
  · rw [ite_eq_right hY]
    apply (PMF.apply_eq_zero_iff p Y).mpr
    intro h
    obtain ⟨G, hG, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact hY (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using
      takeRows_rank_eq hk (rank_eq_of_mem_uniformRankMatrix (exists_rank_eq_height ha) hG))

private theorem closeTo_uniformColumnRank {r n : ℕ} [Fact r.Prime] (hn : 1 ≤ n) :
    CloseTo (PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)))
      (uniformRankMatrix r (4 * n + 1) n n)
      (ENNReal.ofReal ((r : ℝ) ^ (-(3 * (n : ℤ))))) := by
  let p := PMF.uniformOfFintype (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r))
  let S : Set (Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)) := {A | A.rank = n}
  obtain ⟨A, hA⟩ := exists_rank_eq_height (r := r) (a := n) (b := 4 * n + 1) (by omega)
  have hs : ∃ A ∈ S, A ∈ p.support :=
    ⟨Aᵀ, by simpa [S, Matrix.rank_transpose] using hA, PMF.mem_support_uniformOfFintype _⟩
  rw [Sanity.Prefix.uniformRankMatrix_eq_filter r (4 * n + 1) n n hs]
  apply closeTo_self_filter_of_le p S hs
  have hevent : Sᶜ = {A | A.rank < n} := by
    ext A
    change A.rank ≠ n ↔ A.rank < n
    exact (lt_iff_le_and_ne.trans (and_iff_right A.rank_le_width)).symm
  rw [hevent, ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top p _)]
  exact ENNReal.ofReal_le_ofReal (lem_syndrome r n hn).1

private theorem samplesToMask_error_le {r n k : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hk : k ≤ 2 * n + 1) :
    ENNReal.ofReal ((r : ℝ) ^ (-(3 * (n : ℤ)))) +
      ENNReal.ofReal ((r : ℝ) ^ ((k : ℤ) - (4 * (n : ℤ) + 1)) / ((r : ℝ) - 1)) ≤
        ENNReal.ofReal ((r : ℝ) ^ (-(2 * (n : ℤ)))) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hd : (2 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℤ) ≤ 2 * (n : ℤ) + 1 := by exact_mod_cast hk
  have hfirst : (r : ℝ) ^ (-(3 * (n : ℤ))) ≤ (r : ℝ) ^ (-(2 * (n : ℤ))) / 2 := by
    rw [show -(3 * (n : ℤ)) = -(2 * (n : ℤ)) + -(n : ℤ) by ring, zpow_add₀ hr0.ne']
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (r : ℝ) ^ (-(n : ℤ)) ≤ (r : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hr1 (by omega)
      _ ≤ (2 : ℝ)⁻¹ := by rw [zpow_neg_one]; exact inv_anti₀ (by norm_num) (by linarith)
  have hsecond : (r : ℝ) ^ ((k : ℤ) - (4 * (n : ℤ) + 1)) / ((r : ℝ) - 1) ≤
        (r : ℝ) ^ (-(2 * (n : ℤ))) / 2 := by
    calc
      _ ≤ (r : ℝ) ^ (-(2 * (n : ℤ))) / ((r : ℝ) - 1) :=
        div_le_div_of_nonneg_right (zpow_le_zpow_right₀ hr1 (by omega)) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem rank_eq_of_mem_sampleMatrix {r n : ℕ} [Fact r.Prime]
    {A : Matrix (Fin (4 * n + 1)) (Fin n) (ZMod r)}
    (hA : A ∈ (uniformRankMatrix r (4 * n + 1) n n).support) :
    A.rank = n := by
  obtain ⟨M, hM⟩ := exists_rank_eq_height (r := r) (a := n) (b := 4 * n + 1) (by omega)
  exact rank_eq_of_mem_uniformRankMatrix ⟨Mᵀ, by rwa [Matrix.rank_transpose]⟩ hA

private theorem samplesToMask_realConditioned {r n k : ℕ} [Fact r.Prime]
    (hn : 1 ≤ n) (hk : k ≤ 3 * n + 1) {τη τ : ℝ} (hτη : 0 ≤ τη) (hle : τη ≤ τ)
    (hτ : τ < 1) :
    (uniformRankMatrix r (4 * n + 1) n n).bind (fun A =>
      (PMF.uniformOfFintype (Fin n → ZMod r)).bind fun s =>
        (replacementNoiseVec r τη (4 * n + 1)).bind fun e =>
          samplesToMask r n k hk τη τ A (A *ᵥ s + e)) =
    (uniformRankMatrix r k (4 * n + 1) k).bind (fun A =>
      (replacementNoiseVec r τ (4 * n + 1)).map fun f => some (A, A *ᵥ f)) := by
  obtain ⟨-, ⟨hKernel, hSyndrome⟩, -, -⟩ := lem_syndrome r n hn
  let K := leftKernelBasisLaw r (3 * n + 1) (n := n) (d := 4 * n + 1)
  let F := replacementNoiseVec r τ (4 * n + 1)
  let target (G : Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)) :=
    F.map fun f => some (G, G *ᵥ f)
  calc
    _ = (uniformRankMatrix r (4 * n + 1) n n).bind (fun A =>
        (K A).bind (target ∘ takeRows hk)) := by
      apply PMF.bind_congr_on_support
      intro A hA
      have hRank := rank_eq_of_mem_sampleMatrix hA
      simp only [samplesToMask, hRank, lt_irrefl, ite_false]
      let secrets := PMF.uniformOfFintype (Fin n → ZMod r)
      calc
        _ = secrets.bind (fun s => F.bind fun f =>
              (K A).map fun G => some (takeRows hk G, (G *ᵥ (A *ᵥ s + f)) ∘ Fin.castLE hk)) := by
            apply congrArg (PMF.bind secrets)
            funext s
            rw [show F = _ from (Lib.Amplification.replacementNoiseVec_add_topUp r
              (4 * n + 1) hτη hle hτ).symm]
            simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, add_assoc, K, takeRows]
        _ = secrets.bind (fun _ => F.bind fun f =>
              (K A).map fun G => some (takeRows hk G, takeRows hk G *ᵥ f)) := by
            apply congrArg (PMF.bind secrets)
            funext s
            apply congrArg (PMF.bind F)
            funext f
            apply PMF.map_congr_on_support
            intro G hG
            rw [hSyndrome s f A hRank G hG, takeRows_mulVec]
        _ = _ := by
          rw [PMF.bind_const]
          unfold target
          simp only [PMF.map, Function.comp_def]
          exact PMF.bind_comm _ _ _
    _ = _ := by
      rw [← PMF.bind_bind, show (uniformRankMatrix r (4 * n + 1) n n).bind K = _ from hKernel,
        ← PMF.bind_map, uniformRankMatrix_map_takeRows hk (by omega)]

private theorem samplesToMask_randomConditioned {r n k : ℕ} [Fact r.Prime]
    (hn : 1 ≤ n) (hk : k ≤ 3 * n + 1) (τη τ : ℝ) :
    (uniformRankMatrix r (4 * n + 1) n n).bind (fun A =>
      (PMF.uniformOfFintype (Fin (4 * n + 1) → ZMod r)).bind fun u =>
        samplesToMask r n k hk τη τ A u) =
    (uniformRankMatrix r k (4 * n + 1) k).bind (fun A =>
      (PMF.uniformOfFintype (Fin k → ZMod r)).map fun u => some (A, u)) := by
  have hKernel := (lem_syndrome r n hn).2.1.1
  let K := leftKernelBasisLaw r (3 * n + 1) (n := n) (d := 4 * n + 1)
  let labels := PMF.uniformOfFintype (Fin (4 * n + 1) → ZMod r)
  let target (G : Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)) :=
    labels.map fun u => some (G, G *ᵥ u)
  calc
    _ = (uniformRankMatrix r (4 * n + 1) n n).bind (fun A =>
        (K A).bind (target ∘ takeRows hk)) := by
      apply PMF.bind_congr_on_support
      intro A hA
      have hRank := rank_eq_of_mem_sampleMatrix hA
      simp only [samplesToMask, hRank, lt_irrefl, ite_false]
      change (labels.bind fun u =>
        (replacementNoiseVec r (topUpRate τη τ) (4 * n + 1)).bind fun e =>
          (K A).map fun G => some (takeRows hk G, (G *ᵥ (u + e)) ∘ Fin.castLE hk)) = _
      rw [PMF.bind_comm labels]
      simp only [← takeRows_mulVec]
      let f (u : Fin (4 * n + 1) → ZMod r) :=
        (K A).map fun G => some (takeRows hk G, takeRows hk G *ᵥ u)
      change ((replacementNoiseVec r (topUpRate τη τ) (4 * n + 1)).bind fun e =>
        labels.bind fun u => f (u + e)) = _
      simp_rw [show ∀ e, (labels.bind fun u => f (u + e)) = labels.bind f from
        fun e => PMF.uniformOfFintype_bind_add_right e f]
      rw [PMF.bind_const]
      simp only [target, PMF.map, Function.comp_def, f]
      exact PMF.bind_comm _ _ _
    _ = (uniformRankMatrix r k (4 * n + 1) k).bind target := by
      rw [← PMF.bind_bind, show (uniformRankMatrix r (4 * n + 1) n n).bind K = _ from hKernel,
        ← PMF.bind_map, uniformRankMatrix_map_takeRows hk (by omega)]
    _ = _ := by
      apply PMF.bind_congr_on_support
      intro G hG
      have hRank := rank_eq_of_mem_uniformRankMatrix (exists_rank_eq_height (by omega)) hG
      have hsurj : Function.Surjective G.mulVecLin :=
        ((row_independent_iff_rank G).mpr hRank).mulVec_surjective
      have hUniform := PMF.uniformOfFintype_map_addHom G.mulVecLin.toAddMonoidHom hsurj
      change labels.map ((fun u => some (G, u)) ∘ G.mulVecLin.toAddMonoidHom) = _
      rw [← PMF.map_comp]
      exact congrArg (fun p : PMF (Fin k → ZMod r) => p.map (fun u => some (G, u))) hUniform

theorem lem_samples_to_mask : Statements.lem_samples_to_mask := by
  intro εD δ εL α θ δ' hT lam hTests r inst hr P n d k η τη τ hk Syn
    inputMatrix realInput randomInput outputMatrix realOutput randomOutput error
  have hτ : τ < 1 / 8 := hTests.tau_lt r hr
  have hrows : k ≤ 2 * n + 1 := hTests.four_t_le r hr
  have ht : 64 ≤ P.t := hTests.t_ge
  have hn : 1 ≤ n := by
    change 4 * P.t ≤ 2 * n + 1 at hrows
    omega
  obtain ⟨hprime, hr_ne⟩ := Lib.Reductions.prime_and_ne_two_of_mem_Rlist hr
  have hr3 : 3 ≤ r := by have := hprime.two_le; omega
  obtain ⟨hη, -, hτη, hle, -⟩ :=
    Lib.Reductions.params_replacement_rate hT hprime.two_le hn hτ.le
  have hτ1 : τ < 1 := hτ.trans (by norm_num)
  have hnoise : lpnNoise r η = replacementNoise r τη :=
    Lib.Assumptions.lpnNoise_eq_replacementNoise r hprime.two_le hη (hle.trans hτ1.le)
  have herror := samplesToMask_error_le hr3 hn hrows
  have hinput := closeTo_uniformColumnRank (r := r) hn
  have houtput := (lem_syndrome r n hn).2.2.1 k (by omega)
  refine ⟨hle, hτ, ?_, ?_⟩
  · let step (A : Matrix (Fin d) (Fin n) (ZMod r)) :=
      (PMF.uniformOfFintype (Fin n → ZMod r)).bind fun s =>
        (replacementNoiseVec r τη d).bind fun e => Syn A (A *ᵥ s + e)
    have hstep : realInput.bind (fun input => Syn input.1 input.2) = inputMatrix.bind step := by
      simp only [realInput, PMF.bind_bind, PMF.bind_map, Function.comp_def, step, hnoise,
        replacementNoiseVec]
    have hcond := samplesToMask_realConditioned (r := r) hn hk hτη hle hτ1
    rw [hstep]
    refine ((hinput.bind_left step).trans ?_).mono herror
    rw [show (uniformRankMatrix r (4 * n + 1) n n).bind step = _ from hcond]
    exact houtput.bind_left _
  · let step (A : Matrix (Fin d) (Fin n) (ZMod r)) :=
      (PMF.uniformOfFintype (Fin d → ZMod r)).bind fun u => Syn A u
    have hstep : randomInput.bind (fun input => Syn input.1 input.2) = inputMatrix.bind step := by
      simp only [randomInput, PMF.bind_bind, PMF.bind_map, Function.comp_def, step]
    have hcond := samplesToMask_randomConditioned (r := r) hn hk τη τ
    rw [hstep]
    refine ((hinput.bind_left step).trans ?_).mono herror
    rw [show (uniformRankMatrix r (4 * n + 1) n n).bind step = _ from hcond]
    exact houtput.bind_left _

end LevelledHE

end
