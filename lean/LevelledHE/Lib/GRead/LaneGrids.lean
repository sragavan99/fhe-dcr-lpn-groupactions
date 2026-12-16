module

public import LevelledHE.Lib.GRead.PrimeGrid
public import LevelledHE.Defs.G.LaneLaw
public import LevelledHE.Lib.GTransition.Turns
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GTransition
open P2 (bitNat groupTurns)

private theorem abs_roundDown_sub_rat (q : ℚ) : |(roundDown q : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
  have hlo := (Rat.cast_le_intCast (K := ℝ)).mpr (Int.le_ceil (q - 1 / 2))
  have hhi := (Rat.intCast_lt_cast (K := ℝ)).mpr (Int.ceil_lt_add_one (q - 1 / 2))
  push_cast at hlo hhi
  rw [roundDown, abs_le]
  constructor <;> linarith only [hlo, hhi]

private theorem sum_bitNat {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, 2 ^ (i : ℕ) * bitNat (x i)) = Nat.ofBits x := by
  induction n with
  | zero => simp [Nat.ofBits]
  | succ n ih =>
    rw [Nat.ofBits_succ, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply, pow_succ]
    have hzero : (x 0).toNat = bitNat (x 0) := by cases x 0 <;> rfl
    rw [hzero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- The form determined by the rounded weights before the lane coins are drawn. -/
def laneWeightSum (p : Grid) (order header actor : ℕ) : ℕ :=
  ∑ i : Fin p.b, (laneWeights p order header i).val * bitNat (actor.testBit i.val)

theorem laneWeightSum_eq_form (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (lane : Lane p) (hweights : lane.weights = laneWeights p D.order header.val) (actor : ℕ) :
    lane.form actor = laneWeightSum p D.order header.val actor := by
  simp only [Lane.form, hweights, laneWeightSum, List.sum_ofFn]

/-- The first grid rounds each bit weight to within half a grid unit. Summing the actor's
selected weights moves the header phase by at most `2⁻¹⁵` modulo an integer winding. -/
theorem lane_first_grid (p : Grid) (D : GroupAction p.b) (actor header : D.Group) :
    ∃ (e : ℝ) (period : ℤ), |e| ≤ 1 / (2 : ℝ) ^ 15 ∧
      (laneWeightSum p D.order header.val actor.val : ℝ) / p.Q =
        groupTurns (header * actor) + e + period := by
  let x (i : Fin p.b) : D.Group := (2 : D.Group) ^ i.val * header
  let bit (i : Fin p.b) := bitNat (actor.val.testBit i.val)
  let q (i : Fin p.b) : ℚ := (p.Q : ℚ) * (x i).val / D.order
  let A (i : Fin p.b) := roundDown (q i)
  let err (i : Fin p.b) : ℝ := (A i : ℝ) / p.Q - groupTurns (x i)
  have hQ : 0 < (p.Q : ℝ) := by exact_mod_cast p.Q_pos
  have horder : 0 < (D.order : ℝ) := by exact_mod_cast D.orderPrime.pos
  have hx (i : Fin p.b) : (x i).val = 2 ^ i.val * header.val % D.order := by
    change (((2 : D.Group) ^ i.val) * header).val = _
    nth_rw 1 [← ZMod.natCast_zmod_val header]
    norm_cast
    exact ZMod.val_natCast _ _
  have hbit (i : Fin p.b) : (bit i : ℝ) ≤ 1 := by
    dsimp only [bit]
    cases actor.val.testBit i.val <;> norm_num [bitNat]
  have hA (i : Fin p.b) : 0 ≤ A i := by
    have hq : 0 ≤ q i := by dsimp [q]; positivity
    apply Int.ceil_nonneg_of_neg_one_lt
    linarith only [hq]
  have hval (i : Fin p.b) : (laneWeights p D.order header.val i).val = (A i).toNat % p.Q := by
    change (roundDown ((p.Q : ℚ) * ((2 ^ i.val * header.val % D.order : ℕ) : ℚ) /
      D.order)).toNat % p.Q = _
    rw [← hx]
  have herr (i : Fin p.b) : |err i| ≤ 1 / (2 * (p.Q : ℝ)) := by
    have hh := abs_roundDown_sub_rat (q i)
    have he : err i = ((A i : ℝ) - (q i : ℝ)) / p.Q := by
      dsimp only [err, groupTurns, q]
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos hQ, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hh hQ.le
  let e : ℝ := ∑ i, err i * (bit i : ℝ)
  have hebound : |e| ≤ 1 / (2 : ℝ) ^ 15 := by
    have hgrid : (2 : ℝ) ^ 14 * p.b ≤ p.Q := by exact_mod_cast grid_Q_ge p
    calc
      |e| ≤ ∑ i, |err i * (bit i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin p.b, 1 / (2 * (p.Q : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (bit i))]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hbit i)).trans (herr i)
      _ = (p.b : ℝ) / (2 * (p.Q : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ 1 / (2 : ℝ) ^ 15 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith only [hgrid]
  have hbits : (∑ i : Fin p.b, 2 ^ i.val * bit i) = actor.val := by
    rw [sum_bitNat, Nat.ofBits_testBit, Nat.mod_eq_of_lt ((ZMod.val_lt actor).trans D.orderUpper)]
  have hsum_actor : (∑ i : Fin p.b, (bit i : D.Group) * x i) = header * actor := by
    have hs (i : Fin p.b) : (bit i : D.Group) * x i =
        ((2 ^ i.val * bit i : ℕ) : D.Group) * header := by
      push_cast
      unfold x
      ring
    simp only [hs]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hbits, ZMod.natCast_zmod_val, mul_comm]
  have hsum_turns : ((∑ i : Fin p.b, groupTurns (x i) * (bit i : ℝ) : ℝ) :
      AddCircle (1 : ℝ)) = groupTurns (header * actor) := by
    change (QuotientAddGroup.mk' _ : ℝ →+ AddCircle (1 : ℝ)) (∑ i, groupTurns (x i) * (bit i : ℝ)) = _
    rw [map_sum]
    have hi (i : Fin p.b) : ((groupTurns (x i) * (bit i : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        turnsHom D.order ((bit i : D.Group) * x i) := by
      dsimp only [bit]
      cases actor.val.testBit i.val <;> simp [bitNat, turnsHom, groupTurns]
    change (∑ i : Fin p.b, ((groupTurns (x i) * (bit i : ℝ) : ℝ) : AddCircle (1 : ℝ))) = _
    rw [Finset.sum_congr rfl (fun i _ => hi i), ← map_sum, hsum_actor]
    rfl
  have hround (i : Fin p.b) :
      (A i : ℝ) / p.Q = ((laneWeights p D.order header.val i).val : ℝ) / p.Q +
        (↑((A i).toNat / p.Q) : ℝ) := by
    have h := Nat.mod_add_div (A i).toNat p.Q
    have hcast : (((A i).toNat % p.Q : ℕ) : ℝ) +
        (p.Q : ℝ) * ((A i).toNat / p.Q : ℕ) = ((A i).toNat : ℝ) := by exact_mod_cast h
    have hAnon : (((A i).toNat : ℕ) : ℝ) = (A i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hA i)
    rw [hAnon] at hcast
    rw [hval]
    field_simp
    linarith only [hcast]
  let period : ℤ := ∑ i : Fin p.b, ((A i).toNat / p.Q : ℕ) * (bit i : ℤ)
  have hphase : (laneWeightSum p D.order header.val actor.val : ℝ) / p.Q =
      (∑ i : Fin p.b, groupTurns (x i) * (bit i : ℝ)) + e - period := by
    have hi (i : Fin p.b) : ((laneWeights p D.order header.val i).val : ℝ) * (bit i : ℝ) / p.Q =
        groupTurns (x i) * (bit i : ℝ) + err i * (bit i : ℝ) -
          ((A i).toNat / p.Q : ℕ) * (bit i : ℝ) := by
      dsimp only [err]
      have hh := congrArg (· * (bit i : ℝ)) (hround i)
      rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div] at hh
      rw [sub_mul, div_mul_eq_mul_div]
      linarith only [hh]
    unfold laneWeightSum e period
    push_cast only [Nat.cast_sum, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_div, Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  obtain ⟨wind, hwind⟩ := (coe_turn_eq_iff _ _).mp hsum_turns
  refine ⟨e, wind - period, hebound, ?_⟩
  rw [hphase, hwind, Int.cast_sub]
  ring

private theorem grid_Q_eq_prod (p : Grid) : p.Q = ∏ k : Fin p.r, p.prime k := by
  have h : List.ofFn p.prime = p.primes := List.ofFn_getElem
  rw [← List.prod_ofFn, h]
  rfl

private theorem grid_cofactor (p : Grid) (k : Fin p.r) :
    p.Q / p.prime k = ∏ j ∈ Finset.univ.erase k, p.prime j := by
  rw [grid_Q_eq_prod, ← Finset.mul_prod_erase Finset.univ p.prime (Finset.mem_univ k),
    Nat.mul_div_cancel_left _ (p.prime_pos k)]

private theorem grid_crtWeight_spec (p : Grid) (k : Fin p.r) :
    p.Q / p.prime k * p.crtWeight k % p.prime k = 1 := by
  let m := p.prime k
  let cof := p.Q / m
  have hc : cof.Coprime m := by
    change (p.Q / p.prime k).Coprime (p.prime k)
    rw [grid_cofactor]
    exact Nat.Coprime.prod_left (fun _ hj => (Nat.coprime_primes (grid_prime p _) (grid_prime p k)).mpr
      ((grid_prime_strictMono p).injective.ne (Finset.ne_of_mem_erase hj)))
  have : NeZero m := ⟨(p.prime_pos k).ne'⟩
  let u := ((cof : ZMod m)⁻¹).val
  have hu : u ∈ List.range m := List.mem_range.mpr (ZMod.val_lt _)
  have hm : (cof * u) % m = 1 := by
    have h := congrArg ZMod.val (ZMod.mul_val_inv hc)
    change (↑cof * (u : ZMod m)).val = _ at h
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_one'' (grid_prime p k).one_lt.ne'] at h
    exact h
  change (cof * ((List.range m).find? fun x => cof * x % m == 1).getD 0) % m = 1
  cases hf : (List.range m).find? (fun x => cof * x % m == 1) with
  | none => exact False.elim (by
      have h := List.find?_eq_none.mp hf u hu
      simp [hm] at h)
  | some a =>
    have ha : (cof * a % m == 1) = true := @List.find?_some ℕ (fun x => cof * x % m == 1) a _ hf
    exact beq_iff_eq.mp ha

private theorem gridCofactor_modEq (p : Grid) (s : ℕ) :
    (∑ k : Fin p.r, (p.Q / p.prime k) * p.crtWeight k * (s % p.prime k)) ≡ s [MOD p.Q] := by
  have hco : p.primes.Pairwise Nat.Coprime := by
    rw [List.pairwise_iff_get]
    intro i j hij
    exact (Nat.coprime_primes (grid_prime p i) (grid_prime p j)).mpr
      ((grid_prime_strictMono p) hij).ne
  apply (Nat.modEq_list_prod_iff hco).mpr
  intro k₀
  let k : Fin p.r := k₀
  change _ ≡ s [MOD p.prime k]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · have h := grid_crtWeight_spec p k
    have hunit : (((p.Q / p.prime k : ℕ) : ZMod (p.prime k)) * (p.crtWeight k : ZMod (p.prime k))) =
        1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, h]
      exact Nat.cast_one
    rw [hunit, one_mul, ZMod.natCast_mod]
  · intro j _ hj
    have hd : p.prime k ∣ p.Q / p.prime j := by
      rw [grid_cofactor]
      exact Finset.dvd_prod_of_mem p.prime (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_mul]

/-- The CRT split of the rounded form preserves its phase modulo one. -/
theorem lane_crt_grid (p : Grid) (s : ℕ) :
    ∃ period : ℤ, (∑ k : Fin p.r, (p.crtWeight k : ℝ) * (s % p.prime k : ℕ) / p.prime k) =
      (s : ℝ) / p.Q + period := by
  let total := ∑ k : Fin p.r, (p.Q / p.prime k) * p.crtWeight k * (s % p.prime k)
  obtain ⟨period, hperiod⟩ := (gridCofactor_modEq p s).symm.dvd
  have hperiod' : (total : ℝ) - s = (p.Q : ℝ) * (period : ℝ) := by exact_mod_cast hperiod
  have hQ : (p.Q : ℝ) ≠ 0 := by exact_mod_cast p.Q_pos.ne'
  refine ⟨period, ?_⟩
  have he (k : Fin p.r) :
      (p.crtWeight k : ℝ) * (s % p.prime k : ℕ) / p.prime k =
        (↑(p.Q / p.prime k : ℕ) * (p.crtWeight k : ℝ) * (s % p.prime k : ℕ)) / p.Q := by
    have hm := Nat.div_mul_cancel (grid_prime_dvd_Q p k)
    have hm' : (↑(p.Q / p.prime k : ℕ) : ℝ) * p.prime k = p.Q := by exact_mod_cast hm
    have hp : (p.prime k : ℝ) ≠ 0 := by exact_mod_cast (p.prime_pos k).ne'
    field_simp
    linear_combination -((p.crtWeight k : ℝ) * (s % p.prime k : ℕ)) * hm'
  simp_rw [he, ← Nat.cast_mul]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (total : ℝ) / p.Q = _
  field_simp
  linarith only [hperiod']

end LevelledHE.Lib.GRead

end
