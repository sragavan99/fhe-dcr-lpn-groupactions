module

public import LevelledHE.Lib.GTransition.Turns
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PMF.EventCalculus
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability
open scoped ENNReal

private theorem phaseFilter_in_arc {order J : ℕ} [NeZero order] (q : ℚ) (z : ℤ)
    (hzero : 0 ≤ (q.den : ℤ) * z - (order : ℤ) * q.num)
    (hwidth : (2 ^ 14 * (J : ℤ)) * ((q.den : ℤ) * z - (order : ℤ) * q.num) ≤
      (order : ℤ) * q.den + (2 ^ 14 * (J : ℤ)) * q.den) :
    phaseFilter J (z : ZMod order) q = true := by
  let scale := order * q.den
  let val := ((z : ZMod order).val : ℤ)
  let t := (q.den : ℤ) * z - (order : ℤ) * q.num
  let tval := (q.den : ℤ) * val - (order : ℤ) * q.num
  have hmod : val ≡ z [ZMOD (order : ℤ)] := by
    rw [show val = z % (order : ℤ) from ZMod.val_intCast z]
    exact Int.mod_modEq _ _
  have hm : tval ≡ t [ZMOD (scale : ℤ)] := by
    obtain ⟨c, hc⟩ := hmod.dvd
    apply Int.modEq_of_dvd
    refine ⟨c, ?_⟩
    change _ = (↑(order * q.den) : ℤ) * c
    push_cast
    dsimp only [tval, t]
    linear_combination (q.den : ℤ) * hc
  have hp : (0 : ℤ) < scale := by exact_mod_cast Nat.mul_pos (NeZero.pos order) q.den_pos
  let s := LevelledHE.res tval scale
  have hsInt : (s : ℤ) = t % (scale : ℤ) := by
    rw [show (s : ℤ) = tval % (scale : ℤ) from Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact hm
  have hs : (s : ℤ) ≤ t := by
    rw [hsInt]
    have hsum := Int.emod_add_mul_ediv t (scale : ℤ)
    have hprod : 0 ≤ (scale : ℤ) * (t / (scale : ℤ)) :=
      mul_nonneg hp.le (Int.ediv_nonneg hzero hp.le)
    omega
  unfold phaseFilter
  apply decide_eq_true
  change 2 ^ 14 * J * min s (scale - s) ≤ scale + 2 ^ 14 * J * q.den
  refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
  exact_mod_cast (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 ^ 14 * (J : ℤ))).trans hwidth

private theorem phaseFilter_arc_window {order J : ℕ} [NeZero order] (q : ℚ)
    (i : Fin (order / (2 ^ 14 * J) + 1)) :
    let c : ℤ := ⌈(order : ℚ) * q⌉
    phaseFilter J ((c : ZMod order) + (i.val : ZMod order)) q = true := by
  dsimp only
  let c : ℤ := ⌈(order : ℚ) * q⌉
  let val : ℤ := c + i.val
  rw [show ((c : ZMod order) + (i.val : ZMod order)) = (val : ZMod order) by
    simp [val]]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hprod : (q.den : ℚ) * ((order : ℚ) * q) = (order : ℚ) * q.num := by
    have hq : q * (q.den : ℚ) = q.num := (eq_div_iff hd.ne').mp q.num_div_den.symm
    calc
      _ = (order : ℚ) * (q * q.den) := by ring
      _ = _ := by rw [hq]
  have hval0 : (order : ℚ) * q ≤ (val : ℚ) := by
    exact (Int.le_ceil _).trans (by simp [val, c])
  have hval1 : (val : ℚ) < (order : ℚ) * q + (i.val : ℚ) + 1 := by
    have hceil := Int.ceil_lt_add_one ((order : ℚ) * q)
    simp only [val, c, Int.cast_add, Int.cast_natCast]
    linarith
  have hz : 0 ≤ (q.den : ℤ) * val - (order : ℤ) * q.num := by
    have h := mul_le_mul_of_nonneg_left hval0 hd.le
    rw [hprod] at h
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hzi : (q.den : ℤ) * val - (order : ℤ) * q.num ≤ (q.den : ℤ) * (i.val + 1) := by
    have h := mul_le_mul_of_nonneg_left hval1.le hd.le
    have he : (q.den : ℚ) * ((order : ℚ) * q + (i.val : ℚ) + 1) =
        (order : ℚ) * q.num + (q.den : ℚ) * ((i.val : ℚ) + 1) := by
      rw [mul_add, mul_add, hprod, mul_add]
      ring
    rw [he] at h
    have h' : (q.den : ℚ) * (val : ℚ) - (order : ℚ) * q.num ≤ (q.den : ℚ) * ((i.val : ℚ) + 1) := by
      linarith
    exact_mod_cast h'
  let K := 2 ^ 14 * J
  have hi : i.val ≤ order / K := Nat.lt_succ_iff.mp i.isLt
  have hk : K * i.val ≤ order := calc
    _ ≤ K * (order / K) := Nat.mul_le_mul_left K hi
    _ ≤ order := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hk' : (K : ℤ) * i.val ≤ order := by exact_mod_cast hk
  refine phaseFilter_in_arc q val hz ?_
  change (K : ℤ) * ((q.den : ℤ) * val - (order : ℤ) * q.num) ≤
    (order : ℤ) * q.den + (K : ℤ) * q.den
  calc
    _ ≤ (K : ℤ) * ((q.den : ℤ) * (i.val + 1)) := mul_le_mul_of_nonneg_left hzi (by positivity)
    _ = ((K : ℤ) * (i.val : ℤ) + K) * q.den := by ring
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (add_le_add_left hk' _) (by positivity)

/-- The closed filter arc contains at least `order / (2^14 * J) + 1` distinct labels,
regardless of the starting sum of the term. -/
theorem phaseFilter_card_lower {order J : ℕ} [NeZero order] (hJ : 1 ≤ J) (horder : 2 ≤ order)
    (q : ℚ) (running : ZMod order) :
    order / (2 ^ 14 * J) + 1 ≤
      Fintype.card {label : ZMod order // phaseFilter J (running + label) q = true} := by
  classical
  let K := 2 ^ 14 * J
  let L := order / K + 1
  let c : ℤ := ⌈(order : ℚ) * q⌉
  have hK : 1 < K := calc
    1 < 2 ^ 14 * 1 := by norm_num
    _ ≤ K := Nat.mul_le_mul_left _ hJ
  have hL : L ≤ order := Nat.div_lt_self (by omega) hK
  let label (i : Fin L) : ZMod order := (c : ZMod order) + (i.val : ZMod order) - running
  have hlabel (i : Fin L) : phaseFilter J (running + label i) q = true := by
    have he : running + label i = (c : ZMod order) + (i.val : ZMod order) := by
      dsimp only [label]
      abel
    rw [he]
    exact phaseFilter_arc_window q i
  let encode (i : Fin L) : {label : ZMod order // phaseFilter J (running + label) q = true} :=
    ⟨label i, hlabel i⟩
  have hinj : Function.Injective encode := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    change label i = label j at hval
    have he : (i.val : ZMod order) = (j.val : ZMod order) := by
      unfold label at hval
      simpa only [sub_add_cancel, add_right_inj] using congrArg (fun x => x + running) hval
    apply Fin.ext
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (i.isLt.trans_le hL), ZMod.val_natCast_of_lt (j.isLt.trans_le hL)] at h
  simpa only [Fintype.card_fin, L, K] using Fintype.card_le_of_injective encode hinj

/-- A uniform next label passes the filter with probability at least `2^(-14) / J`. -/
theorem phaseFilter_uniform_lower {order J : ℕ} [NeZero order] (hJ : 1 ≤ J) (horder : 2 ≤ order)
    (q : ℚ) (running : ZMod order) :
    1 / ((2 : ℝ) ^ 14 * J) ≤
      ((PMF.uniformOfFintype (ZMod order)).toOuterMeasure
        {label | phaseFilter J (running + label) q = true}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card]
  let K : ℕ := 2 ^ 14 * J
  have hK : 0 < K := by unfold K; positivity
  have hcount := phaseFilter_card_lower hJ horder q running
  have hKcount : order ≤ K * Fintype.card {label : ZMod order // phaseFilter J (running + label) q = true} := calc
    order = order % K + K * (order / K) := (Nat.mod_add_div order K).symm
    _ ≤ K * (order / K + 1) := by
      rw [Nat.mul_add, mul_one]
      have hmod := Nat.mod_lt order hK
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ hcount
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hord : (0 : ℝ) < (order : ℝ) := by exact_mod_cast NeZero.pos order
  rw [← Fintype.card_subtype]
  change 1 / ((2 : ℝ) ^ 14 * J) ≤
    (Fintype.card {label : ZMod order // phaseFilter J (running + label) q = true} : ℝ) / order
  rw [show (2 : ℝ) ^ 14 * J = (K : ℝ) by norm_num [K], div_le_div_iff₀ hKR hord, one_mul, mul_comm]
  exact_mod_cast hKcount

/-- In the run with correct labels, the current sum either changes to a signed
candidate or the term finishes. Rejection keeps the sum. -/
noncomputable def idealTermStep {order : ℕ} [NeZero order] (J : ℕ) (q : ℚ) (running : ZMod order) :
    PMF (Option (ZMod order)) :=
  (PMF.uniformOfFintype (ZMod order)).bind fun label =>
    if phaseFilter J (running + label) q then
      (PMF.uniformOfFintype Bool).map (fun sign => if sign then some (running - label) else none)
    else PMF.pure (some running)

private theorem idealTermStep_finishes {order J : ℕ} [NeZero order] (hJ : 1 ≤ J) (horder : 2 ≤ order)
    (q : ℚ) (running : ZMod order) :
    1 / ((2 : ℝ) ^ 15 * J) ≤ ((idealTermStep J q running) none).toReal := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, idealTermStep,
    Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hBranch (label : ZMod order) :
      (((if phaseFilter J (running + label) q then
        (PMF.uniformOfFintype Bool).map (fun sign => if sign then some (running - label) else none)
      else PMF.pure (some running)) : PMF (Option (ZMod order))).toOuterMeasure {none}).toReal =
      if phaseFilter J (running + label) q then 1 / 2 else 0 := by
    rw [PMF.toOuterMeasure_apply_singleton]
    split
    · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      norm_num [PMF.uniformOfFintype_apply]
    · simp [PMF.pure_apply]
  simp only [hBranch]
  have hsum :
      (∑ label : ZMod order, ((PMF.uniformOfFintype (ZMod order)) label).toReal *
        (if phaseFilter J (running + label) q then 1 / 2 else 0)) =
      ((PMF.uniformOfFintype (ZMod order)).toOuterMeasure
        {label | phaseFilter J (running + label) q = true}).toReal * (1 / 2) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro label _
    by_cases h : phaseFilter J (running + label) q = true <;> simp [h]
  rw [hsum]
  have h := phaseFilter_uniform_lower hJ horder q running
  rw [show (2 : ℝ) ^ 15 = 2 ^ 14 * 2 by norm_num]
  convert mul_le_mul_of_nonneg_right h (by norm_num : 0 ≤ (1 / 2 : ℝ)) using 1
  ring

/-- Run an adaptive step until it returns no continuation. The Boolean reports exhaustion. -/
noncomputable def runTermCap {α : Type*} (step : α → PMF (Option α)) : ℕ → α → PMF Bool
  | 0, _ => PMF.pure true
  | n + 1, state =>
      (step state).bind fun next => match next with
        | none => PMF.pure false
        | some state' => runTermCap step n state'

/-- A state-independent upper bound on the probability of needing another step
gives the corresponding power bound on exhaustion. -/
theorem runTermCap_le {α : Type*} (step : α → PMF (Option α)) (p : ℝ)
    (hp : p ≤ 1) (hstep : ∀ state, p ≤ ((step state) none).toReal) (n : ℕ) (state : α) :
    ((runTermCap step n state) true).toReal ≤ (1 - p) ^ n := by
  classical
  have hnonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hRemain (x : α) : (step x).toOuterMeasure ({none} : Set (Option α))ᶜ ≤ ENNReal.ofReal (1 - p) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hnonneg).mpr
    rw [PMF.toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton]
    exact sub_le_sub_left (hstep x) 1
  have hBound (n' : ℕ) (x : α) :
      (runTermCap step n' x).toOuterMeasure {true} ≤ (ENNReal.ofReal (1 - p)) ^ n' := by
    induction n' generalizing x with
    | zero => simp [runTermCap]
    | succ n' ih =>
      rw [pow_succ', runTermCap]
      apply PMF.toOuterMeasure_bind_le_mul_ennreal _ _ ({none} : Set (Option α))ᶜ _ (hRemain x)
      · intro y _ hy
        cases y with
        | none => exact (hy rfl).elim
        | some y => exact ih y
      · intro y _ hy
        cases y with
        | none => simp
        | some y => exact (hy (by simp)).elim
  have hh := ENNReal.toReal_mono
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hBound n state)
  simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.toReal_pow, ENNReal.toReal_ofReal hnonneg] using hh

/-- With fresh uniform labels, no term exhausts its trial budget except with probability
at most the paper's exponential bound. -/
theorem idealTerm_exhaustion {order J : ℕ} [NeZero order] (hJ : 1 ≤ J) (horder : 2 ≤ order)
    (q : ℚ) (running : ZMod order) (v : ℕ) :
    ((runTermCap (idealTermStep J q) (phaseTermCap J v) running) true).toReal ≤
      Real.exp (-64 * ((v : ℝ) ^ 2 + 1)) := by
  let p : ℝ := 1 / ((2 : ℝ) ^ 15 * J)
  have hJ₀ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : p ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num
    linarith
  apply (runTermCap_le (idealTermStep J q) p hp (idealTermStep_finishes hJ horder q) _ _).trans
  calc
    _ ≤ Real.exp (-p) ^ (phaseTermCap J v) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-64 * ((v : ℝ) ^ 2 + 1)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      have hJpos : 0 < (J : ℝ) := by positivity
      simp only [p, phaseTermCap, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
      field_simp
      ring

end LevelledHE.Lib.GTransition

end
