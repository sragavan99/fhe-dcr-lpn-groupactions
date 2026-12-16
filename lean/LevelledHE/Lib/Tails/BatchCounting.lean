module

public import LevelledHE.Defs.Prefix
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.Ring.Pow

/-! # Counting ordered samples with a specified zero pattern -/

@[expose] public section

namespace LevelledHE.Lib.Tails

private noncomputable def patternEmbeddingEquiv {α β : Type} (P : α → Prop) (Q : β → Prop) :
    {f : α ↪ β // ∀ a, P a ↔ Q (f a)} ≃
      ({a // P a} ↪ {b // Q b}) × ({a // ¬P a} ↪ {b // ¬Q b}) := by
  classical
  let G := ({a // P a} ↪ {b // Q b}) × ({a // ¬P a} ↪ {b // ¬Q b})
  let join (g : G) (a : α) : β :=
    if h : P a then (g.1 ⟨a, h⟩).val else (g.2 ⟨a, h⟩).val
  have hjoin (g : G) (a : α) : P a ↔ Q (join g a) := by
    by_cases h : P a
    · dsimp only [join]
      rw [dite_eq_left h]
      exact iff_of_true h (g.1 ⟨a, h⟩).property
    · dsimp only [join]
      rw [dite_eq_right h]
      exact iff_of_false h (g.2 ⟨a, h⟩).property
  have hinj (g : G) : Function.Injective (join g) := by
    intro a b hab
    by_cases ha : P a
    · have hb : P b := (hjoin g b).mpr (hab ▸ (hjoin g a).mp ha)
      dsimp only [join] at hab
      rw [dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg Subtype.val (g.1.injective (Subtype.ext hab))
    · have hb : ¬P b := fun hb => ha ((hjoin g a).mpr (hab.symm ▸ (hjoin g b).mp hb))
      dsimp only [join] at hab
      rw [dite_eq_right ha, dite_eq_right hb] at hab
      exact congrArg Subtype.val (g.2.injective (Subtype.ext hab))
  let restrict (f : {f : α ↪ β // ∀ a, P a ↔ Q (f a)}) : G :=
    ( { toFun := fun a => ⟨f.val a.val, (f.property a.val).mp a.property⟩
        inj' := fun a b h => Subtype.ext (f.val.injective (congrArg Subtype.val h)) }
    , { toFun := fun a => ⟨f.val a.val, fun h => a.property ((f.property a.val).mpr h)⟩
        inj' := fun a b h => Subtype.ext (f.val.injective (congrArg Subtype.val h)) } )
  refine
    { toFun := restrict
      invFun := fun g => ⟨⟨join g, hinj g⟩, hjoin g⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    change join (restrict f) a = f.val a
    by_cases ha : P a
    · exact dite_eq_left ha
    · exact dite_eq_right ha
  · intro g
    apply Prod.ext
    · apply Function.Embedding.ext
      intro a
      apply Subtype.ext
      change join g a.val = (g.1 a).val
      exact dite_eq_left a.property
    · apply Function.Embedding.ext
      intro a
      apply Subtype.ext
      change join g a.val = (g.2 a).val
      exact dite_eq_right a.property

open Classical in
/-- Matching embeddings choose the nonzero and zero positions in the batch separately. -/
theorem card_matching_embeddings {r d m : ℕ} (f : Fin d → ZMod r) (e : Fin m → ZMod r) :
    Fintype.card {idx : Fin d ↪ Fin m // ∀ i, f i ≠ 0 ↔ e (idx i) ≠ 0} =
      (hammingNorm e).descFactorial (hammingNorm f) *
        (m - hammingNorm e).descFactorial (d - hammingNorm f) := by
  rw [Fintype.card_congr (patternEmbeddingEquiv (fun i => f i ≠ 0) (fun i => e i ≠ 0)),
    Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_subtype_compl (fun i : Fin d => f i ≠ 0),
    Fintype.card_subtype_compl (fun i : Fin m => e i ≠ 0), Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_subtype (fun i : Fin d => f i ≠ 0),
    Fintype.card_subtype (fun i : Fin m => e i ≠ 0)]
  rfl

/-- With a typical batch, the ordered-sample pattern probability loses at most a factor
of three quarters relative to independent draws with nonzero probability `q`. -/
theorem matching_probability_lower_bound {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 8)
    {d m k K : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) (hK : K ≤ m)
    (hm : 16 * (d : ℝ) ^ 2 / q ≤ m)
    (he : |(K : ℝ) - q * m| ≤ q * m / (16 * (d : ℝ))) :
    d ≤ m ∧
      3 / 4 * (q ^ k * (1 - q) ^ (d - k)) ≤
        ((K.descFactorial k : ℝ) * ((m - K).descFactorial (d - k) : ℝ)) /
          (m.descFactorial d : ℝ) := by
  let Δ := q * m / (16 * (d : ℝ))
  let C := 1 - 1 / (4 * (d : ℝ))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith only [hd']
  have hqcomp : 0 ≤ 1 - q := by linarith only [hq₁]
  have hμ : 0 ≤ q * (m : ℝ) := by positivity
  have hΔ : 0 ≤ Δ := by positivity
  have hmul : 16 * (d : ℝ) ^ 2 ≤ (m : ℝ) * q := (div_le_iff₀ hq).mp hm
  have hdΔ : (d : ℝ) ≤ Δ := by
    apply (le_div_iff₀ (by positivity : 0 < 16 * (d : ℝ))).mpr
    simpa only [mul_left_comm (d : ℝ), ← pow_two, mul_comm q (m : ℝ)] using hmul
  have hdm : d ≤ m := by
    have h₁ : Δ ≤ q * (m : ℝ) := div_le_self hμ (by linarith only [hd'])
    have h₂ : q * (m : ℝ) ≤ m := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (show q ≤ 1 by linarith only [hq₁]) (by positivity : 0 ≤ (m : ℝ)))
    exact_mod_cast hdΔ.trans (h₁.trans h₂)
  refine ⟨hdm, ?_⟩
  change |(K : ℝ) - q * m| ≤ Δ at he
  have hcenter (x : ℝ) : x * C * m = x * m - x * m / (4 * (d : ℝ)) := by
    dsimp only [C]
    ring
  have hscaled : q * m / (4 * (d : ℝ)) = 4 * Δ := by
    dsimp only [Δ]
    field_simp; ring
  have hnonzero : q * C * m ≤ (K : ℝ) - d := by
    rw [hcenter, hscaled]
    linarith only [(abs_le.mp he).1, hdΔ, hΔ]
  have hzero : (1 - q) * C * m ≤ ((m - K : ℕ) : ℝ) - d := by
    rw [hcenter, Nat.cast_sub hK]
    have hscale_le : q * m / (4 * (d : ℝ)) ≤ (1 - q) * m / (4 * (d : ℝ)) := by
      gcongr
      linarith only [hq₁]
    rw [hscaled] at hscale_le
    linarith only [(abs_le.mp he).2, hdΔ, hΔ, hscale_le]
  have hc₁ : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by gcongr; linarith only [hd']
  have hc : 0 ≤ C := by dsimp only [C]; linarith only [hc₁]
  have hBernoulli : (3 : ℝ) / 4 ≤ C ^ d := calc
    (3 : ℝ) / 4 = 1 + (d : ℝ) * (-(1 / (4 * (d : ℝ)))) := by field_simp; ring
    _ ≤ (1 + (-(1 / (4 * (d : ℝ))))) ^ d :=
      one_add_mul_le_pow (by linarith only [hc₁]) d
    _ = C ^ d := by simp only [C, sub_eq_add_neg]
  have hpow (a : ℝ) (N j : ℕ) (ha : 0 ≤ a) (hjd : j ≤ d)
      (haN : a ≤ (N : ℝ) - d) : a ^ j ≤ (N.descFactorial j : ℝ) := by
    have hsub : (N : ℝ) - d ≤ ((N + 1 - j : ℕ) : ℝ) := by
      have hNat : N ≤ (N + 1 - j) + d := by omega
      have hReal : (N : ℝ) ≤ ((N + 1 - j : ℕ) : ℝ) + d := by exact_mod_cast hNat
      linarith only [hReal]
    exact (pow_le_pow_left₀ ha (haN.trans hsub) j).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial N j)
  have hpnonzero := hpow (q * C * m) K k (by positivity) hk hnonzero
  have hpzero := hpow ((1 - q) * C * m) (m - K) (d - k) (by positivity)
    (Nat.sub_le _ _) hzero
  have hden : 0 < (m.descFactorial d : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hdm
  have hden_le : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow m d
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ C ^ d * (q ^ k * (1 - q) ^ (d - k)) * (m : ℝ) ^ d := by
      gcongr
    _ = (q * C * m) ^ k * ((1 - q) * C * m) ^ (d - k) := by
      rw [show C ^ d = C ^ k * C ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hk],
        show (m : ℝ) ^ d = (m : ℝ) ^ k * (m : ℝ) ^ (d - k) by
          rw [← pow_add, Nat.add_sub_of_le hk]]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul hpnonzero hpzero (by positivity) (by positivity)

end LevelledHE.Lib.Tails

end
