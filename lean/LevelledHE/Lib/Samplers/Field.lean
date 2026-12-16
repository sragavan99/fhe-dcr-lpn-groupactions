module

public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Sanity.Params
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Probability.PMF.Event

/-! Uniform field elements, fair bits, and dyadic replacement noise. -/

@[expose] public section

namespace LevelledHE.Lib.Samplers

open Cslib Cslib.Probability
open LevelledHE.Sanity.Samplers
open scoped ENNReal

theorem successProb_field (t r : ℕ) :
    (SamplerRequest.field t r).sampler.successProb = (r : ℝ≥0∞) / 2 ^ Nat.clog 2 r := by
  rw [div_eq_mul_inv]
  refine (successProb_of_uniform _ (Finset.range (2 ^ Nat.clog 2 r))
    (Finset.range r) (((2 : ℝ≥0∞) ^ Nat.clog 2 r)⁻¹) (by simp) ?_ ?_).trans (by rw [Finset.card_range])
  · intro a
    change ProbComp.eval (fairNumber (Nat.clog 2 r)) a = _
    simpa only [Finset.mem_range] using eval_fairNumber (Nat.clog 2 r) a
  · intro a
    simp only [Finset.mem_range]
    exact ⟨fun ha => ⟨ha.trans_le (Nat.le_pow_clog (by decide) r), ha⟩, And.right⟩

theorem field_sampler (t r : ℕ) (ht : 64 ≤ t) (hr : r.Prime) :
    1 / 2 < (SamplerRequest.field t r).sampler.successProb ∧
    (SamplerRequest.field t r).sampler.exhaustion < ((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹ ∧
    (∀ a : ℕ, ProbComp.eval (SamplerRequest.field t r).sampler.run (some a) =
      (1 - (SamplerRequest.field t r).sampler.exhaustion) *
        (if a < r then (r : ℝ≥0∞)⁻¹ else 0)) := by
  let s := (SamplerRequest.field t r).sampler
  have hs : 1 / 2 < s.successProb := by
    rw [show s.successProb = _ from successProb_field t r,
      ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp))]
    have hk : Nat.clog 2 r = (Nat.clog 2 r).pred + 1 :=
      (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hr.one_lt)).symm
    nth_rw 1 [hk]
    rw [pow_succ', ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 hr.one_lt
  refine ⟨hs, ?_, ?_⟩
  · have hs_le : s.successProb ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    have hf : 1 - s.successProb < (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top (by simp) hs_le) hs_le]
      have hh : (1 : ℝ≥0∞) = 2⁻¹ + 1 / 2 := by
        simpa only [one_div] using (ENNReal.add_halves 1).symm
      rw [hh]
      exact ENNReal.add_lt_add_left (by simp) hs
    rw [show (SamplerRequest.field t r).sampler.exhaustion = _ from exhaustion_eq s,
      show s.cap = t ^ 2 from rfl, ENNReal.inv_pow]
    exact (ENNReal.pow_lt_pow_left_iff (by positivity : t ^ 2 ≠ 0)).mpr hf
  · intro a
    have hne : s.successProb ≠ 0 := (lt_of_le_of_lt zero_le hs).ne'
    rw [eval_run_some s hne, exact_field t r hr.pos]

theorem eval_run_drawBits (k : ℕ) :
    ProbComp.eval (DrawComp.run (drawBits k)) = ProbComp.eval (fairNumber k) := by
  let s := (SamplerRequest.bits k).sampler
  have hs : s.successProb ≠ 0 := by
    change (ProbComp.eval (fairNumber k)).toOuterMeasure {a | True} ≠ 0
    have h : (ProbComp.eval (fairNumber k)).toOuterMeasure ({a | True} : Set ℕ) = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (fun _ _ => trivial)
    rw [h]
    norm_num
  have h : ProbComp.eval s.run = (ProbComp.eval (fairNumber k)).map some := by
    ext o
    cases o with
    | none =>
      rw [show ProbComp.eval s.run none = 0 from bits_exhaustion k, PMF.map_apply]
      simp
    | some a =>
      rw [eval_run_some s hs, show s.exhaustion = 0 from bits_exhaustion k, tsub_zero,
        one_mul, exact_bits k (some a)]
  rw [drawBits, DrawComp.run, eval_cappedRun, OracleComp.evalWith_bind, OracleComp.evalWith_query,
    h, PMF.bind_map]
  simp [Function.comp_def, OracleComp.evalWith_pure]

theorem eval_run_selectIndex (k i : ℕ) :
    ProbComp.eval (DrawComp.run (selectIndex (2 ^ k))) i =
      if i < 2 ^ k then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  rw [selectIndex, Nat.log_pow (by decide), eval_run_drawBits, eval_fairNumber]

private theorem pmf_eq_of_apply_eq_of_ne {α : Type} {p q : PMF α} (a : α)
    (h : ∀ x ≠ a, p x = q x) : p = q := by
  have hset : p.toOuterMeasure ({a} : Set α)ᶜ = q.toOuterMeasure ({a} : Set α)ᶜ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x = a
    · subst x
      simp
    · simp [hx, h x hx]
  refine PMF.ext fun x => ?_
  by_cases hx : x = a
  · subst x
    calc
      _ = 1 - p.toOuterMeasure ({a} : Set α)ᶜ := by
        rw [← PMF.toOuterMeasure_compl, compl_compl, PMF.toOuterMeasure_apply_singleton]
      _ = 1 - q.toOuterMeasure ({a} : Set α)ᶜ := by rw [hset]
      _ = _ := by
        rw [← PMF.toOuterMeasure_compl, compl_compl, PMF.toOuterMeasure_apply_singleton]
  · exact h x hx

private theorem replacementNoise_map_apply_ne_zero (r : ℕ) [NeZero r] (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) (hx : x ≠ 0) :
    ((replacementNoise r τ).map ZMod.val) x =
      ENNReal.ofReal τ * (if x < r then (r : ℝ≥0∞)⁻¹ else 0) := by
  rw [replacementNoise, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hfalse : (((PMF.pure (0 : ZMod r)).map ZMod.val) x) = 0 := by
    rw [PMF.pure_map, PMF.pure_apply]
    simp [hx]
  have htrue : (((PMF.uniformOfFintype (ZMod r)).map ZMod.val) x) =
      if x < r then (r : ℝ≥0∞)⁻¹ else 0 := by
    by_cases hxr : x < r
    · rw [ite_eq_left hxr, Cslib.Probability.PMF.map_apply_eq_of_unique _
          (ZMod.val_natCast_of_lt hxr) (fun a _ ha => ZMod.val_injective r (ha.trans (ZMod.val_natCast_of_lt hxr).symm)),
        PMF.uniformOfFintype_apply, ZMod.card]
    · rw [ite_eq_right hxr, PMF.map_apply]
      have hz (a : ZMod r) : ZMod.val a ≠ x := fun h => hxr (h ▸ ZMod.val_lt a)
      simp [Ne.symm (hz _)]
  simp only [Bool.false_eq_true, ↓reduceIte, hfalse, mul_zero, htrue, add_zero]
  congr 1
  rw [PMF.coin_apply, rate, Set.projIcc_of_mem _ hτ]
  rfl

theorem exact_drawNoise_eq (t r k : ℕ) [NeZero r] :
    DrawComp.exactEval (drawNoise t r k) =
      (replacementNoise r ((2 : ℝ) ^ (-(k : ℤ)))).map ZMod.val := by
  have hτ : (2 : ℝ) ^ (-(k : ℤ)) ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by simp
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  refine pmf_eq_of_apply_eq_of_ne 0 fun x hx => ?_
  rw [exactEval_drawNoise t r k x hx, eval_fairNumber, ite_eq_left (by positivity),
    exact_field t r (NeZero.pos r), replacementNoise_map_apply_ne_zero r _ hτ x hx, hpow]

theorem exact_draws (α θ δ' : ℚ) (lam : ℕ) :
    (∀ (r : ℕ) [NeZero r], r ∈ (params α θ δ' lam).Rlist → (params α θ δ' lam).tau r < 1 / 8 →
      4 ≤ tauExp (params α θ δ' lam) r ∧
      (params α θ δ' lam).tau r = (2 : ℝ) ^ (-(tauExp (params α θ δ' lam) r : ℤ)) ∧
      ProbComp.eval (DrawComp.run (drawBits (tauExp (params α θ δ' lam) r))) 0 =
        ENNReal.ofReal ((params α θ δ' lam).tau r) ∧
      DrawComp.exactEval (drawNoise (params α θ δ' lam).t r (tauExp (params α θ δ' lam) r)) =
        (replacementNoise r ((params α θ δ' lam).tau r)).map ZMod.val) ∧
    (∀ L : ℕ, (∃ k, nuL lam L = 2 ^ k) ∧ ∃ k, (params α θ δ' lam).nu = 2 ^ k) := by
  constructor
  · intro r _ _ htau
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (params α θ δ' lam).tau r = (2 : ℝ) ^ z :=
      ⟨_, Sanity.Params.tau_eq α θ δ' lam r⟩
    have hzlt : z < -3 := by
      apply (zpow_lt_zpow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).mp
      rw [← hz, show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num]
      exact htau
    have he : tauExp (params α θ δ' lam) r = (-z).toNat := by
      unfold tauExp
      rw [hz]
      rw [show Int.log 2 ((2 : ℝ) ^ z) = z from Int.log_zpow (by decide : 1 < (2 : ℕ)) z]
    have hez : -(tauExp (params α θ δ' lam) r : ℤ) = z := by omega
    refine ⟨by omega, hz.trans (congrArg ((2 : ℝ) ^ ·) hez.symm), ?_, ?_⟩
    · rw [eval_run_drawBits, eval_fairNumber, ite_eq_left (by positivity), hz, ← hez,
        zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num
    · exact (exact_drawNoise_eq _ _ _).trans (congrArg
        (fun τ => (replacementNoise r τ).map ZMod.val)
        ((congrArg ((2 : ℝ) ^ ·) hez).trans hz.symm))
  · intro L
    exact ⟨⟨_, rfl⟩, ⟨_, Sanity.Params.nu_eq α θ δ' lam⟩⟩

end LevelledHE.Lib.Samplers

end
