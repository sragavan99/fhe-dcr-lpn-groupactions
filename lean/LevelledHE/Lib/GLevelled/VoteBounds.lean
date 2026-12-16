module

public import LevelledHE.Defs.G.LevelledCorrectness
public import LevelledHE.Proofs.lem_majority_selections
public import LevelledHE.Lib.Lanes.BundleLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib.Probability
open G
variable {α : Type}

/-- A sample of independent uniform bundle indices gives a majority of the target bit,
with the floor of half the sample size in the failure bound. -/
theorem uniform_majority_error (B : List α) [NeZero B.length] (read : α → Bool)
    (bit : Bool) (a : ℝ) (k : ℕ) (ha : 1 / 2 < a) (ha' : a ≤ 1) (hk : 1 ≤ k)
    (hgood : LaneVotes.IsGood a (fun lane b => read lane = b) bit B) :
    Pr[PMF.iid (PMF.uniformOfFintype (Fin B.length)) k,
      {is | majorityBit (List.ofFn fun j => read (B.get (is j))) ≠ bit}] ≤
      Real.exp (-(2 * (a * (k : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2) / (k : ℝ)) := by
  classical
  let correct (x : α) := @decide (read x = bit) (Classical.propDecidable _)
  have good : a * (B.length : ℝ) ≤ ((B.filter correct).length : ℝ) := by
    simpa only [LaneVotes.IsGood, LaneVotes.correctCount, correct] using hgood
  rcases lem_majority_selections α B correct a k ha ha' hk good with ⟨tail, _, count⟩
  refine (PMF.toOuterMeasure_toReal_mono _ ?_).trans tail
  intro is bad
  by_contra h
  have many := count is h
  apply bad
  apply Lib.Lanes.majorityBit_eq_of_count
  rw [List.length_ofFn]
  have eqCount : (List.ofFn (fun j => read (B.get (is j)))).count bit =
      (Finset.univ.filter fun j => correct (B.get (is j))).card := by
    rw [List.count_eq_length_filter]
    have castEq : (((List.ofFn (fun j => read (B.get (is j)))).filter (· == bit)).length : ℝ) =
        ((Finset.univ.filter fun j => correct (B.get (is j))).card : ℝ) := by
      rw [Lib.Lanes.cast_length_filter_ofFn, ← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro i _
      simp [correct, beq_iff_eq]
    exact_mod_cast castEq
  exact eqCount.symm ▸ many

/-- Sampling an indexed tuple with replacement has the same majority tail as sampling its
associated list. The target correctness condition includes multiplicities. -/
theorem tuple_majority_error [Finite α] {n : ℕ} [NeZero n] (B : Fin n → α) (read : α → Bool)
    (bit : Bool) (a : ℝ) (k : ℕ) (ha : 1 / 2 < a) (ha' : a ≤ 1) (hk : 1 ≤ k)
    (hgood : LaneVotes.IsGood a (fun lane b => read lane = b) bit (List.ofFn B)) :
    Pr[PMF.pi (fun _ : Fin k => (PMF.uniformOfFintype (Fin n)).map B),
      {lanes | majorityBit (List.ofFn fun j => read (lanes j)) ≠ bit}] ≤
      Real.exp (-(2 * (a * (k : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2) / (k : ℝ)) := by
  let : NeZero (List.ofFn B).length := ⟨by simpa only [List.length_ofFn] using NeZero.ne n⟩
  have raw := uniform_majority_error (List.ofFn B) read bit a k ha ha' hk hgood
  have hLen : (List.ofFn B).length = n := List.length_ofFn
  have hGet (j : Fin (List.ofFn B).length) : (List.ofFn B).get j = B (Fin.cast hLen j) :=
    List.get_ofFn B j
  simp only [hGet] at raw
  rw [← PMF.iid_eq_pi, PMF.iid_map, PMF.toOuterMeasure_map_apply]
  have castUniform {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
      (PMF.uniformOfFintype (Fin m)).map (Fin.cast h) = PMF.uniformOfFintype (Fin n) := by
    subst n
    exact PMF.map_id _
  rw [← castUniform hLen, PMF.iid_map, PMF.toOuterMeasure_map_apply]
  exact raw

/-- The paper's rate for 201 draws uses the integer floor of half their count. -/
theorem vote_201_error :
    Real.exp (-(2 * ((7 / 10 : ℝ) * (201 : ℕ) - ((201 / 2 : ℕ) : ℝ)) ^ 2) /
      (201 : ℕ)) < 1 / 10 ^ 7 := by
  have hexp : (10 : ℝ) ^ 7 < Real.exp (16 + 2 / 5) := by
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hsmall : (7 / 5 : ℝ) ≤ Real.exp (2 / 5) := by
      linarith only [Real.add_one_le_exp (2 / 5)]
    rw [Real.exp_add, show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 16)
      hsmall (by norm_num) (pow_nonneg (Real.exp_pos 1).le _))
    norm_num
  have hcompare : 16 + 2 / 5 ≤ 2 * ((7 / 10 : ℝ) * (201 : ℕ) - ((201 / 2 : ℕ) : ℝ)) ^ 2 /
      (201 : ℕ) := by norm_num
  have hpos := hexp.trans_le (Real.exp_le_exp.mpr hcompare)
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  exact (div_lt_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)).mpr hpos

theorem majority_floor_bound {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 1 / 2 ≤ a) :
    Real.exp (-(2 * (a * (n : ℝ) - ((n / 2 : ℕ) : ℝ)) ^ 2) / (n : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) * (a - 1 / 2) ^ 2) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  have hlow : 0 ≤ (n : ℝ) * (a - 1 / 2) := mul_nonneg hpos.le (sub_nonneg.mpr ha)
  have hgap : (n : ℝ) * (a - 1 / 2) ≤ a * (n : ℝ) - ((n / 2 : ℕ) : ℝ) := by
    linarith only [hfloor]
  have hsquare := pow_le_pow_left₀ hlow hgap 2
  rw [Real.exp_le_exp]
  calc
    _ ≤ -(2 * ((n : ℝ) * (a - 1 / 2)) ^ 2) / n := by
      apply div_le_div_of_nonneg_right _ hpos.le
      linarith only [hsquare]
    _ = _ := by field_simp [hpos.ne']

theorem nuIn_ge (p : Params) (nodes : ℕ) :
    2 ^ 16 * (p.v ^ 2 + 1 + Nat.clog 2 (nodes + 2)) ≤ p.nuIn nodes :=
  Nat.le_pow_clog (by decide) _

theorem nu_ge (p : Params) : 2 ^ 16 * (p.v ^ 2 + 1) ≤ p.nu :=
  Nat.le_pow_clog (by decide) _

theorem nuIn_pos (p : Params) (nodes : ℕ) : 0 < p.nuIn nodes :=
  Nat.pow_pos (by decide)

theorem nu_pos (p : Params) : 0 < p.nu :=
  Nat.pow_pos (by decide)

/-- The binary ceiling logarithm used in the lane budget dominates the natural logarithm. -/
theorem log_le_clog_add_two (nodes : ℕ) :
    Real.log (nodes : ℝ) ≤ Nat.clog 2 (nodes + 2) := by
  by_cases hn : nodes = 0
  · simp [hn]
  have hp : (0 : ℝ) < nodes := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : (nodes : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (nodes + 2) := by
    exact_mod_cast (calc
      nodes ≤ nodes + 2 := by omega
      _ ≤ 2 ^ Nat.clog 2 (nodes + 2) := Nat.le_pow_clog (by decide) _)
  have hlog := Real.log_le_log hp hpow
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact hlog.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2)

/-- The union over all the internal bundles costs at most one exponential term. -/
theorem internal_vote_bound (p : Params) (nodes : ℕ) :
    (nodes : ℝ) * Real.exp (-2 * (p.nuIn nodes : ℝ) * (1 - 7 / 10 - 27 / 100 : ℝ) ^ 2) ≤
      Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
  by_cases hn : nodes = 0
  · rw [hn, Nat.cast_zero, zero_mul]
    exact (Real.exp_pos _).le
  have hp : (0 : ℝ) < nodes := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcount : (2 : ℝ) ^ 16 * ((p.v : ℝ) ^ 2 + 1 + Nat.clog 2 (nodes + 2)) ≤
      p.nuIn nodes := by exact_mod_cast nuIn_ge p nodes
  have hscale : 0 ≤ (p.v : ℝ) ^ 2 + 1 + Nat.clog 2 (nodes + 2) := by positivity
  have hlog := log_le_clog_add_two nodes
  have hclog : (0 : ℝ) ≤ Nat.clog 2 (nodes + 2) := Nat.cast_nonneg _
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
  rw [show (2 : ℝ) ^ 16 = 65536 by norm_num] at hcount
  linarith only [hcount, hscale, hlog, hclog]

theorem delivered_vote_bound (p : Params) :
    Real.exp (-2 * (p.nu : ℝ) * (7 / 10 - 1 / 2 : ℝ) ^ 2) ≤
      Real.exp (-117 * ((p.v : ℝ) ^ 2 + 1)) := by
  have hcount : (2 : ℝ) ^ 16 * ((p.v : ℝ) ^ 2 + 1) ≤ p.nu := by
    exact_mod_cast nu_ge p
  have hp : 0 ≤ (p.v : ℝ) ^ 2 + 1 := by positivity
  rw [Real.exp_le_exp]
  rw [show (2 : ℝ) ^ 16 = 65536 by norm_num] at hcount
  linarith only [hcount, hp]

end LevelledHE.Lib.GLevelled
end
