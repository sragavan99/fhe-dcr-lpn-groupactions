module

public import LevelledHE.Lib.DecPolyMachineAlt.Data
public import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.Efficiency.PrimeEndpoint
import LevelledHE.Lib.EfficiencyAlt.P1ParamFields
import LevelledHE.Sanity.LevelledMachines
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.Forall2
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! Polynomial bounds for the decryption-polynomial machine on supported inputs.
Adapted from the first version’s `Lib/EfficiencyAlt/DecPolyMachineBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.DecPolyMachineAlt

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Efficiency

set_option maxRecDepth 3000

private theorem list_sum_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simpa only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm x]
      using Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem x hy)) (h x List.mem_cons_self)

private theorem list_length_le_sum {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem x hy)) (h x List.mem_cons_self) |>.trans
      (by simp [Nat.add_comm])

/-- Passing parameter tables need a unary budget polynomial in the security parameter. -/
theorem exists_polynomiallyBounded_decPolyBudget (ha : Statements.lem_admissible) (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
      ∀ lam, S.Tests lam → decPolyBudget (S.paramTable lam) ≤ F lam := by
  let p (lam : ℕ) := S.prm lam
  let c := PolynomiallyBounded.const
  let Y (lam : ℕ) := 2 * (4096 * (p lam).t ^ 2 + 1)
  let R (lam : ℕ) := 2 * (p lam).y' + (p lam).T
  let D (lam : ℕ) := 4 * ((p lam).nstar + (p lam).Rlist.length) + 1
  have hWidth := (EfficiencyAlt.unary_param_W S hθ hα hδ).polyBounded_length
  obtain ⟨cw, dw, hWidth⟩ := hWidth.exists_le
  let W (lam : ℕ) := cw * (2 * (lam + 1) + 1 + R lam + 1) ^ dw
  let F (lam : ℕ) := 4 * (p lam).t + ((p lam).T + 1) + 2 * (lam + 2) +
    Y lam * (2 * Y lam) + R lam * R lam + R lam * D lam + (2 * (R lam * W lam) + 1)
  have ht := polynomiallyBounded_t S
  have hY : PolynomiallyBounded Y := (c 2).mul (((c 4096).mul (ht.pow 2)).add (c 1))
  have hR : PolynomiallyBounded R := ((c 2).mul (polynomiallyBounded_y' S hθ)).add
    (polynomiallyBounded_T S)
  have hD : PolynomiallyBounded D := ((c 4).mul ((polynomiallyBounded_nstar S).add
    (polynomiallyBounded_Rlist_length S))).add (c 1)
  have hT := polynomiallyBounded_T S
  have hW : PolynomiallyBounded W := by
    dsimp only [W]
    fun_prop
  have hF : PolynomiallyBounded F := by
    dsimp only [F]
    fun_prop
  refine ⟨F, hF, fun lam htest => ?_⟩
  have hy : (p lam).y ≤ Y lam := two_pow_clog_le (4096 * (p lam).t ^ 2)
  have hp_len : (p lam).Plist.length ≤ (p lam).y := by
    change (S.prm lam).Plist.length ≤ (S.prm lam).y
    rw [LevelledSetup.prm, Sanity.Params.Plist_eq]
    exact (Sanity.Params.takeUntilProductExceeds_prefix _ _).length_le.trans
      ((List.length_filter_le _ _).trans (by simp))
  have hp_each (P : ℕ) (hP : P ∈ (p lam).Plist) : P ≤ 2 * Y lam := by
    change P ∈ (S.prm lam).Plist at hP
    rw [LevelledSetup.prm, Sanity.Params.Plist_eq] at hP
    have hm := ((Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist.subset hP)
    have hb := (List.mem_range'_1.mp (List.mem_filter.mp hm).1).2
    change P < (p lam).y + (p lam).y at hb
    omega
  have hp_sum := (list_sum_le hp_each).trans (Nat.mul_le_mul_right _ (hp_len.trans hy))
  have hr_len : (p lam).Rlist.length ≤ R lam :=
    (length_Rlist_le S lam).trans (Nat.le_add_left _ _)
  have hr_each (r : ℕ) (hr : r ∈ (p lam).Rlist) : r ≤ R lam :=
    (Sanity.Params.Rlist_lt_two_y' S.alpha S.theta S.delta' lam r hr).le.trans
      (Nat.le_add_right _ _)
  have hr_sum := (list_sum_le hr_each).trans (Nat.mul_le_mul_right _ hr_len)
  have hd_sum : ((p lam).Rlist.map (p lam).d).sum ≤ R lam * D lam := by
    refine (list_sum_le (b := D lam) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro d hd
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
      exact d_le (p lam) r
    · simpa only [List.length_map] using hr_len
  have hw_each (r : ℕ) (hr : r ∈ (p lam).Rlist) : (p lam).W r ≤ W lam := by
    have hl := (EfficiencyAlt.logLam_paramSize (logLam lam)).trans (max_eq_right (logLam_pos lam))
    have he := Sanity.LevelledMachines.params_eq_of_logLam S.alpha S.theta S.delta' hl
    have hval := hWidth (logLam lam, r)
    simp only [encUnary_apply, length_encProd, List.length_replicate] at hval
    rw [show S.prm (EfficiencyAlt.paramSize (logLam lam)) = p lam from he] at hval
    apply hval.trans
    unfold W
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hl := logLam_le_succ lam
    have hr' := hr_each r hr
    omega
  have hw_list : ((p lam).Rlist.map (p lam).W).sum ≤ R lam * W lam := by
    refine (list_sum_le (b := W lam) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      exact hw_each r hr
    · simpa only [List.length_map] using hr_len
  have hJ := ((ha S.alpha S.theta S.delta' lam).2 htest).2.2
  dsimp only [decPolyBudget, LevelledSetup.paramTable, F]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (hJ.1.trans hJ.2.le)) hp_sum) hr_sum) hd_sum)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw_list) 1)

private theorem wellFormed_ct_bitLength {t N c : ℕ} (hN : IsModulus t N)
    (hc : c < N ^ 2) : (encNat c).length ≤ 4 * t := by
  obtain ⟨p, q, _, _, _, _, hp, _, hq, rfl⟩ := hN
  rw [length_encNat_eq_size]
  apply Nat.size_le.mpr
  refine hc.trans (lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_lt_of_lt hp hq)
    (by decide : 2 ≠ 0)) ?_)
  rw [← sq (2 ^ t), ← pow_mul, ← pow_mul, show t * (2 * 2) = 4 * t by omega]

private theorem list_forall₂_left {α β : Type} {P : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | @cons a b l l' hab h ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem b hy, hxy⟩

private theorem decCoins_encoding_bound (S : LevelledSetup) (lam : ℕ) (coins : List ℕ)
    (h : LevelledSetup.DecCoinsInRange (S.tp lam) coins) :
    (encList encNat coins).length ≤
      (decPolyBudget (S.paramTable lam)) ^ 4 * (2 * decPolyBudget (S.paramTable lam) + 1) := by
  let B := decPolyBudget (S.paramTable lam)
  have hb := paramTable_sufficient_budget (S.paramTable lam)
  have hp : (pList (S.tp lam)).length ≤ B := by
    rw [tp_pList_eq]
    have hl := list_length_le_sum (fun P hP => paramTable_P_pos (S := S) (lam := lam) hP)
    exact hl.trans (by simp only [B, decPolyBudget]; omega)
  have hr : (rList (S.tp lam)).length ≤ B := by
    rw [tp_rList_eq]
    have hl := list_length_le_sum (fun r hr => paramTable_R_pos (S := S) (lam := lam) hr)
    exact hl.trans (by simp only [B, decPolyBudget]; omega)
  have hV : numVars (S.tp lam) ≤ B ^ 3 := by
    rw [← length_varTriples, varTriples, List.length_flatMap]
    have hsum : ((rList (S.tp lam)).map fun r => (varTriplesOf (S.tp lam) r).length).sum ≤
        (rList (S.tp lam)).length * (B * B) := by
      apply (list_sum_le (b := B * B) ?_).trans
      · simp only [List.length_map, le_refl]
      · intro n hn
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        rw [tp_rList_eq] at hr
        rw [length_varTriplesOf]
        have hd : (S.tp lam).d r ∈ (S.paramTable lam).d := by
          simp only [LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams] at hr ⊢
          exact List.mem_map_of_mem (f := (S.prm lam).d) hr
        exact Nat.mul_le_mul (hb.2.2.2.2.2.1 _ hd) ((Nat.sub_le _ _).trans (hb.2.2.2.2.1 _ hr))
    exact hsum.trans (by rw [show B ^ 3 = B * (B * B) by ring]; exact Nat.mul_le_mul_right _ hr)
  have hK : (S.tp lam).K ≤ B := hp.trans' (by simp [pList, TransitionParams.K])
  have hlen : coins.length ≤ B ^ 4 := by
    rw [h.length_eq, length_decCoinKeys, show B ^ 4 = B * B ^ 3 by ring]
    exact Nat.mul_le_mul hK hV
  refine (length_encList_le encNat coins (b := B) fun x hx => ?_).trans
      (Nat.mul_le_mul_right _ hlen)
  obtain ⟨k, hk, hxk⟩ := list_forall₂_left h hx
  have hr : k.2.1 ∈ (S.paramTable lam).Rlist := by
    rw [decCoinKeys] at hk
    obtain ⟨P, _, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hk
    simpa only [tp_rList_eq] using hr
  exact (length_encNat_eq_size x).trans_le
    ((Nat.size_le_self x).trans (hxk.le.trans (hb.2.2.2.2.1 _ hr)))

/-- The input encoding and unary budget both have a polynomial bound on the frozen support. -/
theorem exists_decPolyBudget_input_length_bound (ha : Statements.lem_admissible) (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ∃ p : Polynomial ℕ, ∀ i, ∀ a ∈ S.DecPolySupported i,
      (encDecPolyInput a).length + decPolyBudget (S.paramTable a.1) ≤ p.eval a.1 := by
  obtain ⟨F, hF, hf⟩ := exists_polynomiallyBounded_decPolyBudget ha S hθ hα hδ
  obtain ⟨K, hK⟩ := exists_polynomial_encTransitionData_wellFormed_length_le ha S
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hF
  let B : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let p : Polynomial ℕ := 2 * Polynomial.X + 3 + 2 * K + 2 * B +
    B ^ 4 * (2 * B + 1) + B
  refine ⟨p, ?_⟩
  rintro i ⟨lam, key, c₀, coins⟩ ⟨ht, hk, hc, hcoins⟩
  have hb : decPolyBudget (S.paramTable lam) ≤ B.eval lam := (hf lam ht).trans (by
    simpa only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hcd lam)
  have hD := hK lam key ht hk
  have hco := (wellFormed_ct_bitLength hk.1 hc).trans
    ((paramTable_sufficient_budget (S.paramTable lam)).1.trans hb)
  have hcoins := (decCoins_encoding_bound S lam coins hcoins).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hb 4) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 1))
  simp only [encDecPolyInput, length_encProd, encUnary_apply, List.length_replicate, p,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one]
  omega

end LevelledHE.Lib.DecPolyMachineAlt

end
