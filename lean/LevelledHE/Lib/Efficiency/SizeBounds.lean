module

public import LevelledHE.Lib.Efficiency.MonomialStructure
public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-! Polynomial bounds on numerical dimensions and index lists, adapted from the first
version's `Lib/Efficiency/SizeBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM

theorem logLam_le_succ (lam : ℕ) : logLam lam ≤ lam + 1 := by
  have h := Nat.lt_pow_self (a := 2) (n := lam + 1) (by decide)
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)

theorem logLam_pos (lam : ℕ) : 0 < logLam lam :=
  Nat.clog_pos (by decide) (by omega)

theorem polynomiallyBounded_logLam : PolynomiallyBounded logLam :=
  PolynomiallyBounded.of_forall_le 1 1 fun lam => by simpa using logLam_le_succ lam

theorem ceil_rpow_nat_le {v : ℕ} (hv : 0 < v) (x : ℝ) :
    ⌈(v : ℝ) ^ x⌉₊ ≤ v ^ ⌈x⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv) (Nat.le_ceil x)

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  by_cases h : 1 < n
  · have hk := Nat.clog_pos (b := 2) (by decide) h
    have hf := Nat.pow_pred_clog_lt_self 2 h
    calc
      _ = 2 ^ (Nat.clog 2 n).pred * 2 := by
        rw [← Nat.pow_succ, Nat.succ_pred_eq_of_pos hk]
      _ ≤ 2 * (n + 1) := by omega
  · rw [Nat.clog_of_right_le_one (by omega), pow_zero]
    omega

theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_self (by decide)).le

theorem t_le_logLam_pow (S : LevelledSetup) (lam : ℕ) :
    (S.prm lam).t ≤ logLam lam ^ ⌈(S.theta : ℝ)⌉₊ :=
  ceil_rpow_nat_le (logLam_pos lam) S.theta

theorem polynomiallyBounded_t (S : LevelledSetup) : PolynomiallyBounded (fun lam => (S.prm lam).t) :=
  PolynomiallyBounded.of_forall_le 1 ⌈(S.theta : ℝ)⌉₊ fun lam => by
    simpa only [Nat.one_mul] using
      (t_le_logLam_pow S lam).trans (Nat.pow_le_pow_left (logLam_le_succ lam) _)

theorem polyBounded_t (S : LevelledSetup) : PolyBounded id (fun lam => (S.prm lam).t) :=
  ⟨_, polynomiallyBounded_t S, fun _ => le_rfl⟩

theorem polynomiallyBounded_nu (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).nu) := by
  have hm := (PolynomiallyBounded.const 4096).mul
    ((polynomiallyBounded_logLam.pow 2).add (PolynomiallyBounded.const 1))
  apply ((PolynomiallyBounded.const 2).mul (hm.add (PolynomiallyBounded.const 1))).mono_of_le
  intro lam
  exact two_pow_clog_le (4096 * (logLam lam ^ 2 + 1))

theorem polyBounded_nu (S : LevelledSetup) : PolyBounded id (fun lam => (S.prm lam).nu) :=
  ⟨_, polynomiallyBounded_nu S, fun _ => le_rfl⟩

theorem polynomiallyBounded_nstar (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).nstar) := by
  have hpow : PolynomiallyBounded (fun lam : ℕ => 2 * (lam + 1) ^ ⌈(S.alpha : ℝ)⌉₊) :=
    PolynomiallyBounded.of_forall_le 2 _ (fun _ => le_rfl)
  apply ((hpow.add (PolynomiallyBounded.const 1)).mul (PolynomiallyBounded.const 2)).mono_of_le
  intro lam
  simp only [LevelledSetup.prm, params]
  rw [Nat.mul_comm _ 2]
  apply (two_pow_clog_le _).trans
  have hceil := (ceil_rpow_nat_le (logLam_pos lam) (S.alpha : ℝ)).trans
    (Nat.pow_le_pow_left (logLam_le_succ lam) _)
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hceil) 1)

/-- All read dimensions are bounded in terms of the initial LPN dimension and number of primes. -/
theorem d_le (P : SchemeParams) (r : ℕ) : P.d r ≤ 4 * (P.nstar + P.Rlist.length) + 1 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4
    (Nat.add_le_add_left List.idxOf_le_length _)) 1

theorem length_varTriplesOf (π : TransitionParams) (r : ℕ) :
    (varTriplesOf π r).length = π.d r * (r - 1) := by
  simp [varTriplesOf, List.length_flatMap]

theorem length_decCoinKeys (π : TransitionParams) :
    (decCoinKeys π).length = π.K * numVars π := by
  have hlen : ∀ P : ℕ,
      ((rList π).flatMap fun r => (varTriplesOf π r).map fun v => (P, r, v)).length =
        numVars π := by
    intro P
    rw [← length_varTriples, varTriples]
    simp only [List.length_flatMap, List.length_map]
  simp [decCoinKeys, List.length_flatMap, hlen,
    pList, Finset.length_sort, TransitionParams.K]

theorem numVars_pos (S : LevelledSetup) (lam : ℕ) : 0 < numVars (S.tp lam) := by
  have hR : 3 ∈ (S.tp lam).R := by
    obtain ⟨l, hl⟩ := Sanity.Params.Rlist_cons S.alpha S.theta S.delta' lam
    simp [LevelledSetup.tp, LevelledSetup.prm, SchemeParams.toTransitionParams, hl]
  have hd : 0 < (S.tp lam).d 3 := by
    change 0 < 4 * (S.prm lam).n 3 + 1
    omega
  rw [Sanity.Params.numVars_eq]
  have hs : (S.tp lam).d 3 * (3 - 1) ≤
      ∑ r ∈ (S.tp lam).R, (S.tp lam).d r * (r - 1) :=
    Finset.single_le_sum (f := fun r => (S.tp lam).d r * (r - 1))
      (fun _ _ => Nat.zero_le _) hR
  exact (Nat.mul_pos hd (by decide)).trans_le hs

end LevelledHE.Lib.Efficiency

end
