module

public import LevelledHE.Defs.Prefix
import LevelledHE.Sanity.Assumptions
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Data.Fintype.CardEmbedding

/-! # Point masses of fresh words and words sampled from a batch -/

@[expose] public section

namespace LevelledHE.Lib.Tails

open Cslib Cslib.Probability
open scoped ENNReal

private theorem nonzero_mul_apply {r : ℕ} [Fact r.Prime] {a x : ZMod r}
    (ha : a ≠ 0) (hx : x ≠ 0) :
    (((uniformNonzero r).map (fun z => z * a)) x).toReal = 1 / ((r : ℝ) - 1) := by
  rw [PMF.map_apply, tsum_eq_single (x / a)]
  · simp only [div_mul_cancel₀ _ ha, ite_true]
    rw [Sanity.Assumptions.uniformNonzero_apply_toReal r (Fact.out : r.Prime).two_le,
      ite_eq_right (div_ne_zero hx ha)]
  · intro z hz
    refine ite_eq_right fun h => hz ?_
    apply mul_right_cancel₀ ha
    rw [div_mul_cancel₀ _ ha]
    exact h.symm

private theorem multiplier_word_apply {r d m : ℕ} [Fact r.Prime]
    (e : Fin m → ZMod r) (f : Fin d → ZMod r) (idx : Fin d ↪ Fin m)
    (hmatch : ∀ i, f i ≠ 0 ↔ e (idx i) ≠ 0) :
    (((PMF.pi fun _ : Fin d => uniformNonzero r).map fun ξ i => ξ i * e (idx i)) f).toReal =
        (1 / ((r : ℝ) - 1)) ^ hammingNorm f := by
  rw [← PMF.pi_map (fun _ : Fin d => uniformNonzero r) (fun i z => z * e (idx i)),
    PMF.pi_apply, ENNReal.toReal_prod]
  calc
    _ = ∏ i, if f i ≠ 0 then (1 / ((r : ℝ) - 1)) else 1 := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hf : f i = 0
      · have he : e (idx i) = 0 := by
          by_contra h
          exact (hmatch i).mpr h hf
        simp only [hf, he, ne_eq, not_true_eq_false, ite_false, mul_zero]
        change (((uniformNonzero r).map (Function.const (ZMod r) 0)) 0).toReal = 1
        rw [PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]
      · rw [ite_eq_left hf, nonzero_mul_apply ((hmatch i).mp hf) hf]
    _ = _ := by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl

open Classical in
/-- The conditional multiplier mass for each matching embedding contributes to the reused word. -/
theorem reusedWord_mass_ge_matching {r d m : ℕ} [Fact r.Prime] (hdm : d ≤ m)
    (e : Fin m → ZMod r) (f : Fin d → ZMod r) :
    (Fintype.card {idx : Fin d ↪ Fin m // ∀ i, f i ≠ 0 ↔ e (idx i) ≠ 0} : ℝ) /
        (m.descFactorial d : ℝ) * (1 / ((r : ℝ) - 1)) ^ hammingNorm f ≤
      (reusedWord r d m e f).toReal := by
  classical
  let I := Fin d ↪ Fin m
  let Matching := {idx : I // ∀ i, f i ≠ 0 ↔ e (idx i) ≠ 0}
  let emb : Matching ↪ I := Function.Embedding.subtype _
  let : Nonempty I := ⟨Fin.castLEEmb hdm⟩
  let p := PMF.uniformOfFintype I
  let kernel (idx : I) := (PMF.pi fun _ : Fin d => uniformNonzero r).map
    (fun ξ i => ξ i * e (idx i))
  have hmass : reusedWord r d m e = p.bind kernel := by
    unfold reusedWord
    rw [dite_eq_left hdm]
  rw [hmass, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
    let weight (idx : I) := (p idx).toReal * (kernel idx f).toReal
    have hsub : ∑ idx : Matching, weight (emb idx) ≤ ∑ idx, weight idx := calc
      _ = ∑ idx ∈ (Finset.univ : Finset Matching).map emb, weight idx :=
        (Finset.sum_map _ emb weight).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    apply le_trans ?_ hsub
    change (Fintype.card Matching : ℝ) / (m.descFactorial d : ℝ) *
      (1 / ((r : ℝ) - 1)) ^ hammingNorm f ≤ _
    have hpoint (idx : Matching) :
        weight (emb idx) =
          (m.descFactorial d : ℝ)⁻¹ * (1 / ((r : ℝ) - 1)) ^ hammingNorm f := by
      have hp : (p (emb idx)).toReal = (m.descFactorial d : ℝ)⁻¹ := by
        exact (PMF.uniformOfFintype_apply_toReal (emb idx)).trans (by
          simp only [I, Fintype.card_embedding_eq, Fintype.card_fin])
      dsimp only [weight]
      rw [hp]
      exact congrArg ((m.descFactorial d : ℝ)⁻¹ * ·)
        (multiplier_word_apply e f idx.val idx.property)
    simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_assoc, le_refl]
  · exact fun idx _ => ENNReal.mul_ne_top (p.apply_ne_top _) ((kernel idx).apply_ne_top _)

/-- Fresh noise has a Bernoulli zero pattern, with a uniform nonzero value at each active position. -/
theorem replacementNoiseVec_apply_toReal {r d : ℕ} [Fact r.Prime] {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (f : Fin d → ZMod r) :
    (replacementNoiseVec r τ d f).toReal =
      (tauBar r τ ^ hammingNorm f * (1 - tauBar r τ) ^ (d - hammingNorm f)) *
        (1 / ((r : ℝ) - 1)) ^ hammingNorm f := by
  let q := tauBar r τ
  let c := 1 / ((r : ℝ) - 1)
  have hr : (1 : ℝ) < r := by exact_mod_cast (Fact.out : r.Prime).one_lt
  have hpoint (x : ZMod r) :
      (replacementNoise r τ x).toReal = if x ≠ 0 then q * c else 1 - q := by
    rw [Sanity.Assumptions.replacementNoise_apply_toReal r hτ₀ hτ₁]
    by_cases hx : x = 0
    · simp only [hx, ne_eq, not_true_eq_false, ite_true, ite_false]
      dsimp only [q, tauBar]
      ring
    · simp only [hx, ne_eq, not_false_eq_true, ite_false, ite_true, zero_add]
      dsimp only [q, c, tauBar]
      field_simp
  rw [replacementNoiseVec, PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hpoint]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hzero : (Finset.univ.filter fun i => ¬f i ≠ 0).card = d - hammingNorm f := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i => f i ≠ 0)
    change hammingNorm f + (Finset.univ.filter fun i => ¬f i ≠ 0).card =
      Finset.univ.card at h
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hzero]
  change (q * c) ^ hammingNorm f * (1 - q) ^ (d - hammingNorm f) =
    (q ^ hammingNorm f * (1 - q) ^ (d - hammingNorm f)) * c ^ hammingNorm f
  rw [mul_pow]
  ring

end LevelledHE.Lib.Tails

end
