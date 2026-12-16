module

public import LevelledHE.Lib.GRead.IdealTables
public import LevelledHE.Lib.GRead.GridBounds
public import LevelledHE.Lib.GRead.LaneGrids
import CslibFrontier.Probability.Product.Estimator

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.Probability

/-- The increment used by a residue draw below the rounding threshold. -/
def step (cut draw : ℕ) : ℝ := if draw < cut then 1 else 0

private theorem mean_step (prime cut : ℕ) [NeZero prime] (hcut : cut ≤ prime) :
    ∑ d : Fin prime, ((PMF.uniformOfFintype (Fin prime)) d).toReal * step cut d.val =
      (cut : ℝ) / prime := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    step, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt,
    min_eq_right hcut, nsmul_eq_mul, div_eq_mul_inv]

private theorem mean_centered (prime cut : ℕ) [NeZero prime] (hcut : cut ≤ prime) :
    ∑ d : Fin prime, ((PMF.uniformOfFintype (Fin prime)) d).toReal *
      (step cut d.val - (cut : ℝ) / prime) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul,
    mean_step prime cut hcut, sub_self]

private theorem variance_centered (prime cut : ℕ) [NeZero prime] (hcut : cut ≤ prime) :
    ∑ d : Fin prime, ((PMF.uniformOfFintype (Fin prime)) d).toReal *
      (step cut d.val - (cut : ℝ) / prime) ^ 2 ≤ 1 / 4 := by
  let q : ℝ := (cut : ℝ) / prime
  have hstep (d : Fin prime) : (step cut d.val - q) ^ 2 = step cut d.val * (1 - 2 * q) + q ^ 2 := by
    unfold step
    split_ifs <;> ring
  simp only [← show q = (cut : ℝ) / prime from rfl, hstep, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  rw [mean_step prime cut hcut, ← show q = (cut : ℝ) / prime from rfl]
  nlinarith only [sq_nonneg (q - 1 / 2)]

/-- The row selected by the CRT evaluation of the first-grid form. -/
def laneRow (p : Grid) (s : ℕ) (k : Fin p.r) : Fin (p.prime k) :=
  ⟨s % p.prime k, Nat.mod_lt _ (p.prime_pos k)⟩

/-- The numerator of the exact second-grid coordinate at row selection. -/
def roundNumerator (p : Grid) (s : ℕ) (k : Fin p.r) : ℕ :=
  p.U * p.crtWeight k * (laneRow p s k).val

/-- The rounding increment minus the fractional part of the exact grid coordinate. -/
noncomputable def rowError (p : Grid) (s : ℕ) (k : Fin p.r) (draw : ℕ) : ℝ :=
  step (roundNumerator p s k % p.prime k) draw -
    (↑(roundNumerator p s k % p.prime k) : ℝ) / p.prime k

/-- The total rounding error in turns, before reducing the individual entries modulo the grid. -/
noncomputable def tableTurnError (p : Grid) (s : ℕ) (draws : ResidueTables p.primes) : ℝ :=
  (∑ k : Fin p.r, rowError p s k (draws k (laneRow p s k)).val) / p.U

/-- The total stochastic error is small in mean absolute value under independent uniform rows. -/
theorem mean_abs_tableTurnError (p : Grid) (s : ℕ) :
    letI : ∀ k : Fin p.primes.length, NeZero (p.primes.get k) := fun k => ⟨(p.prime_pos k).ne'⟩
    ∑ draws : ResidueTables p.primes, ((PMF.uniformOfFintype (ResidueTables p.primes)) draws).toReal *
      |tableTurnError p s draws| ≤ 1 / (2 : ℝ) ^ 13 := by
  let : ∀ k : Fin p.primes.length, NeZero (p.primes.get k) := fun k => ⟨(p.prime_pos k).ne'⟩
  let U := PMF.uniformOfFintype (ResidueTables p.primes)
  let score (k : Fin p.primes.length) (row : Fin (p.primes.get k) → Fin (p.primes.get k)) :=
    rowError p s k (row (laneRow p s k)).val
  let E (draws : ResidueTables p.primes) := ∑ k, score k (draws k)
  let rowLaw (k : Fin p.primes.length) := PMF.uniformOfFintype (Fin (p.primes.get k) → Fin (p.primes.get k))
  have hrow (k : Fin p.primes.length) (f : Fin (p.primes.get k) → ℝ) :
      ∑ row, (rowLaw k row).toReal * f (row (laneRow p s k)) =
        ∑ d, ((PMF.uniformOfFintype (Fin (p.primes.get k))) d).toReal * f d := by
    unfold rowLaw
    rw [← PMF.pi_uniformOfFintype]
    exact PMF.sum_pi_mul_eval (fun _ : Fin (p.primes.get k) => PMF.uniformOfFintype (Fin (p.primes.get k))) (laneRow p s k) f
  have hzero (k : Fin p.primes.length) : ∑ row, (rowLaw k row).toReal * score k row = 0 := by
    unfold score
    rw [hrow k (fun d => rowError p s k d.val)]
    exact mean_centered _ _ (Nat.mod_lt _ (p.prime_pos k)).le
  have hvar (k : Fin p.primes.length) : ∑ row, (rowLaw k row).toReal * score k row ^ 2 ≤ 1 / 4 := by
    unfold score
    rw [hrow k (fun d => rowError p s k d.val ^ 2)]
    exact variance_centered _ _ (Nat.mod_lt _ (p.prime_pos k)).le
  have hsq : ∑ draws, (U draws).toReal * E draws ^ 2 ≤ (p.r : ℝ) / 4 := by
    have h := PMF.sum_pi_mul_sum_sq_of_mean_zero rowLaw score hzero
    rw [show PMF.pi rowLaw = U from PMF.pi_uniformOfFintype] at h
    rw [show (∑ draws, (U draws).toReal * E draws ^ 2) = _ from h]
    calc
      _ ≤ ∑ _k : Fin p.primes.length, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => hvar k
      _ = _ := by simp [Grid.r, div_eq_mul_inv]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun draws => (U draws).toReal * |E draws|)
    (f := fun draws => (U draws).toReal)
    (g := fun draws => (U draws).toReal * E draws ^ 2)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun _ _ => by rw [mul_pow, sq_abs, pow_two, mul_assoc])
  rw [PMF.sum_toReal, one_mul] at hcs
  have hmean : ∑ draws, (U draws).toReal * |E draws| ≤ Real.sqrt p.r / 2 := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
    refine hcs.trans (hsq.trans ?_)
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hU : 0 < (p.U : ℝ) := by exact_mod_cast p.U_pos
  change ∑ draws, (U draws).toReal * |E draws / (p.U : ℝ)| ≤ _
  simp only [abs_div, abs_of_pos hU, ← mul_div_assoc, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hmean hU.le).trans ?_
  apply (div_le_div_iff₀ hU (by positivity)).mpr
  linarith only [lower_grid_U p]

/-- The phase of the selected table entries is the CRT phase plus the stochastic error and an
integer winding. -/
theorem table_turns (p : Grid) (s : ℕ) (draws : ResidueTables p.primes) :
    ∃ period : ℤ,
      (∑ k : Fin p.r, ((laneTableEntry p k (laneRow p s k) (draws k (laneRow p s k)).val).val : ℝ)) / p.U =
        (s : ℝ) / p.Q + tableTurnError p s draws + period := by
  let d (k : Fin p.r) : ℕ := (draws k (laneRow p s k)).val
  let n := roundNumerator p s
  let x (k : Fin p.r) := n k / p.prime k + P2.bitNat (decide (d k < n k % p.prime k))
  have hU : (p.U : ℝ) ≠ 0 := by exact_mod_cast p.U_pos.ne'
  have hterm (k : Fin p.r) :
      ((laneTableEntry p k (laneRow p s k) (d k)).val : ℝ) / p.U =
        (p.crtWeight k : ℝ) * (s % p.prime k : ℕ) / p.prime k +
          rowError p s k (d k) / p.U - (↑(x k / p.U : ℕ) : ℝ) := by
    have hp : (p.prime k : ℝ) ≠ 0 := by exact_mod_cast (p.prime_pos k).ne'
    have hx : ((x k % p.U : ℕ) : ℝ) + p.U * (x k / p.U : ℕ) = x k := by
      exact_mod_cast Nat.mod_add_div (x k) p.U
    have hn : ((n k % p.prime k : ℕ) : ℝ) + (p.prime k : ℝ) * (n k / p.prime k : ℕ) =
        (p.U : ℝ) * p.crtWeight k * (s % p.prime k : ℕ) := by
      exact_mod_cast Nat.mod_add_div (n k) (p.prime k)
    have hstep : (P2.bitNat (decide (d k < n k % p.prime k)) : ℝ) = step (n k % p.prime k) (d k) := by
      by_cases h : d k < n k % p.prime k <;> simp [step, h, P2.bitNat]
    change ((x k % p.U : ℕ) : ℝ) / p.U = _
    have hxx : (x k : ℝ) = (n k / p.prime k : ℕ) + step (n k % p.prime k) (d k) := by
      simp only [x, Nat.cast_add, hstep]
    rw [hxx] at hx
    change _ = _ + (step (n k % p.prime k) (d k) - ((n k % p.prime k : ℕ) : ℝ) / p.prime k) / p.U - _
    field_simp
    linear_combination (p.prime k : ℝ) * hx + hn
  obtain ⟨period, hperiod⟩ := lane_crt_grid p s
  refine ⟨period - ∑ k : Fin p.r, (x k / p.U : ℕ), ?_⟩
  rw [Finset.sum_div, Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperiod, ← Finset.sum_div, tableTurnError]
  push_cast only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, Nat.cast_sum]
  dsimp only [d]
  ring

end LevelledHE.Lib.GRead

end
