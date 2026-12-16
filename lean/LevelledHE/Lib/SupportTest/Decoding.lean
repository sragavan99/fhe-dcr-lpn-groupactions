module

public import LevelledHE.Defs.Prefix
import Mathlib.Algebra.Order.Group.Abs

/-! Deterministic recovery from accurate coordinate estimates and independent support columns. -/

@[expose] public section

namespace LevelledHE.Lib.SupportTest

open scoped Matrix

variable {r d₀ d k κ : ℕ}

/-- The coordinates where the word is nonzero. -/
def wordSupport (f : Fin d → ZMod r) : Finset (Fin d) :=
  Finset.univ.filter fun i => f i ≠ 0

theorem mem_wordSupport (f : Fin d → ZMod r) (j : Fin d) :
    j ∈ wordSupport f ↔ f j ≠ 0 := by
  simp [wordSupport]

theorem wordSupport_card (f : Fin d → ZMod r) : (wordSupport f).card = hammingNorm f :=
  rfl

private theorem mulVec_eq_sum_support (G : Matrix (Fin k) (Fin d) (ZMod r))
    {S : Finset (Fin d)} (f : Fin d → ZMod r) (hf : ∀ j, j ∉ S → f j = 0) :
    G *ᵥ f = ∑ j : S, f j • fun a => G a j := by
  rw [Finset.sum_coe_sort S (fun j : Fin d => f j • fun a => G a j)]
  funext a
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hf j hj])]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- If the known support is light and its columns are independent, the decoder recovers the word
from its syndrome. -/
theorem supportTestDecode_eq_some (G : Matrix (Fin k) (Fin d) (ZMod r))
    (f : Fin d → ZMod r) (hlight : IsLight f)
    (hli : LinearIndependent (ZMod r) (fun j : wordSupport f => fun a => G a j)) :
    supportTestDecode G (G *ᵥ f) (wordSupport f) = some f := by
  have hzero : ∀ j, j ∉ wordSupport f → f j = 0 :=
    fun j hj => not_ne_iff.mp (fun hne => hj ((mem_wordSupport f j).2 hne))
  have hsize : ((wordSupport f).card : ℝ) ≤ (d : ℝ) / 4 := by
    simpa only [wordSupport_card, IsLight] using hlight
  have hspan :
      G *ᵥ f ∈ Submodule.span (ZMod r) ((fun j a => G a j) '' (wordSupport f : Set (Fin d))) := by
    rw [Set.image_eq_range]
    exact (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun j => f j, (mulVec_eq_sum_support G f hzero).symm⟩
  rw [supportTestDecode, ite_eq_left ⟨hsize, hli, hspan⟩]
  let f' : Fin d → ZMod r := Classical.epsilon fun g : Fin d → ZMod r =>
    (∀ j, j ∉ wordSupport f → g j = 0) ∧ G *ᵥ g = G *ᵥ f
  change some f' = some f
  have hspec : (∀ j, j ∉ wordSupport f → f' j = 0) ∧ G *ᵥ f' = G *ᵥ f :=
    Classical.epsilon_spec (p := fun g : Fin d → ZMod r =>
      (∀ j, j ∉ wordSupport f → g j = 0) ∧ G *ᵥ g = G *ᵥ f) ⟨f, hzero, rfl⟩
  have hcoeff : (fun j : wordSupport f => f' j) = (fun j : wordSupport f => f j) := by
    apply hli.fintypeLinearCombination_injective
    simpa only [Fintype.linearCombination_apply, ← mulVec_eq_sum_support G f' hspec.1,
      ← mulVec_eq_sum_support G f hzero] using hspec.2
  congr 1
  funext j
  by_cases hj : j ∈ wordSupport f
  · exact congrFun hcoeff ⟨j, hj⟩
  · rw [hzero j hj, hspec.1 j hj]

/-- Three estimates within `γ / 16` give a threshold separation of the zero and nonzero
coordinates of a revealing word. -/
theorem supportEstimate_eq_wordSupport [NeZero r] (A : PrefixTest r d₀ d)
    {γ aStar : ℝ} (hγ : 0 < γ) (f : Fin d → ZMod r) (hf : IsRevealing A γ f)
    (o : Fin d → Fin κ → Bool) (aBar : Fin d → ℝ)
    (href : |aStar - accStar A| ≤ γ / 16)
    (hbar : ∀ i, |aBar i - accCol A i f| ≤ γ / 16)
    (hobs : ∀ i, |fractionTrue (o i) - aBar i| ≤ γ / 16)
    (hcol : ∀ i, (f i = 0 → accCol A i f = acc A f) ∧
      (f i ≠ 0 → accCol A i f = accStar A)) :
    supportEstimate γ aStar o = wordSupport f := by
  ext i
  rw [mem_wordSupport, supportEstimate, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hd :
      |(fractionTrue (o i) - aStar) - (accCol A i f - accStar A)| ≤ 3 * γ / 16 := calc
    _ = |(fractionTrue (o i) - aBar i) + (aBar i - accCol A i f) -
        (aStar - accStar A)| := by
      congr 1
      ring
    _ ≤ |(fractionTrue (o i) - aBar i) + (aBar i - accCol A i f)| + |aStar - accStar A| :=
      by simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((fractionTrue (o i) - aBar i) + (aBar i - accCol A i f)) 0 (aStar - accStar A)
    _ ≤ _ := by
      have ht := abs_add_le (fractionTrue (o i) - aBar i) (aBar i - accCol A i f)
      linarith only [ht, hobs i, hbar i, href]
  by_cases hi : f i = 0
  · simp only [hi, ne_eq, not_true_eq_false, iff_false]
    have hsep : γ / 2 ≤ |accCol A i f - accStar A| := by
      rw [(hcol i).1 hi]
      exact hf
    have ht := abs_sub_le (accCol A i f - accStar A) (fractionTrue (o i) - aStar) 0
    rw [sub_zero, sub_zero, abs_sub_comm (accCol A i f - accStar A)] at ht
    linarith only [hsep, ht, hd, hγ]
  · simp only [hi, ne_eq, not_false_eq_true, iff_true]
    rw [(hcol i).2 hi, sub_self, sub_zero] at hd
    linarith only [hd, hγ]

end LevelledHE.Lib.SupportTest

end
