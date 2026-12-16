module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineTransitionPlan
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Statements.lem_samplers
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import LevelledHE.Lib.Security.Capped
import LevelledHE.Lib.Efficiency.FieldBounds
import LevelledHE.Lib.Params.Growth
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! Bound the encoded advice for the canonical Paillier transition plan. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierTransitionPlanBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open LevelledHE.Lib.Security
open Cslib Turing.MultiTapeTM Filter
open LevelledHE.Lib.Efficiency LevelledHE.Lib.EfficiencyAlt LevelledHE.Lib.Secure

private theorem eventually_tauExp_le_dimension
    (hSamplers : Statements.lem_samplers) (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∀ᶠ n in atTop, S.Tests n → ∀ r ∈ (S.prm n).Rlist, tauExp (S.prm n) r ≤ (S.prm n).d r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgrowth, _⟩ :=
    hAsymptotics εD δ εL S.alpha S.theta S.delta' ht
  filter_upwards [hgrowth 1] with n hn
  intro hTests r hr
  let P := S.prm n
  have hlog : (1 : ℝ) ≤ logLam n := by exact_mod_cast Lib.Params.one_le_logLam n
  have hprod : 1 ≤ (P.d r : ℝ) * P.tau r := by
    have h := (le_div_iff₀ (zero_lt_one.trans_le hlog)).mp (hn r hr)
    rw [one_mul] at h
    exact hlog.trans h
  have hprime := prime_of_mem_transition_rList S n r ((mem_parameter_Rlist_iff S n r).mpr hr)
  let : NeZero r := ⟨hprime.ne_zero⟩
  have hτ : P.tau r = (2 : ℝ) ^ (-(tauExp P r : ℤ)) :=
    ((hSamplers.2.2.2.2.1 S.alpha S.theta S.delta' n hTests.t_ge).1 r hr
      (hTests.tau_lt r hr)).2.1
  rw [hτ, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hprod
  have hpow : (2 : ℝ) ^ tauExp P r ≤ P.d r := by
    simpa only [one_mul] using
      (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ tauExp P r)).mp hprod
  exact (Nat.lt_two_pow_self (n := tauExp P r)).le.trans (by exact_mod_cast hpow)

private theorem polynomiallyBounded_y' (S : LevelledSetup) :
    PolynomiallyBounded (fun n => (S.prm n).y') := by
  let bound (n : ℕ) := 2 * (128 * (64 + ((S.prm n).T + 2)) ^ 2 + 1)
  have hT := polynomiallyBounded_T S
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  apply hbound.mono_of_le
  intro n
  change (params S.alpha S.theta S.delta' n).y' ≤ _
  rw [Sanity.Params.y'_eq]
  apply (two_pow_clog_le _).trans
  dsimp only [bound, LevelledSetup.prm]
  gcongr
  exact clog_two_le_self _

private theorem w_le_twice_dimension (S : LevelledSetup) (n r : ℕ)
    (hτ : (S.prm n).tau r < 1 / 8) : (S.prm n).w r ≤ 2 * (S.prm n).d r := by
  let P := S.prm n
  have hτ0 : 0 ≤ P.tau r := by
    change 0 ≤ (params S.alpha S.theta S.delta' n).tau r
    rw [Sanity.Params.tau_eq]
    positivity
  have hfactor : 1 - 1 / (r : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  rw [LevelledSetup.prm, Sanity.Params.w_eq]
  apply Nat.ceil_le.mpr
  push_cast
  calc
    2 * (P.d r : ℝ) * P.tau r * (1 - 1 / (r : ℝ)) ≤
        2 * (P.d r : ℝ) * P.tau r * 1 :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ ≤ 2 * (P.d r : ℝ) := by
      rw [mul_one]
      exact mul_le_of_le_one_right (by positivity) (by linarith)

private def planListLength (count entryLength : ℕ) : ℕ := count * (2 * entryLength + 1)

private theorem length_planList_le {α : Type} (enc : α ↪ List Bool) {l : List α} {count len : ℕ}
    (hc : l.length ≤ count) (hl : ∀ x ∈ l, (enc x).length ≤ len) :
    (encList enc l).length ≤ planListLength count len :=
  (length_encList_le enc l hl).trans (Nat.mul_le_mul_right _ hc)

private theorem length_encNat_le_value (a : ℕ) : (encNat a).length ≤ a :=
  (length_encNat_eq_size a).trans_le (Nat.size_le_self a)

private theorem length_paillierTransitionRowPlan_le {P : SchemeParams} (i h : ℕ) (s : PaillierSlot)
    (p : ℕ × ℕ) {R D : ℕ} (hr : p.1 ≤ R) (hd : P.d p.1 ≤ D) (hk : tauExp P p.1 ≤ D)
    (hw : P.w p.1 ≤ 2 * D) :
    (encPaillierTransitionRowPlan (paillierTransitionRowPlan P i h s p)).length ≤ 2 * R + 8 * D + 5 := by
  have hsize := (length_encNat_le_value p.1).trans hr
  have hcap := (length_encNat_le_value (P.w p.1)).trans hw
  simp only [paillierTransitionRowPlan, encPaillierTransitionRowPlan_apply,
    Cslib.Encoding.length_encProd, encBool_apply, List.length_singleton, encUnary_apply,
    List.length_replicate]
  omega

private theorem length_paillierTransitionVariable_le {R D : ℕ} (v : TransitionVariable)
    (hr : v.1 ≤ R) (hj : v.2.1 ≤ D) (ha : v.2.2 ≤ R) :
    (encTransitionVariable v).length ≤ 3 * R + 2 * D + 2 := by
  have hr' := (length_encNat_le_value v.1).trans hr
  have hj' := (length_encNat_le_value v.2.1).trans hj
  have ha' := (length_encNat_le_value v.2.2).trans ha
  simp only [encTransitionVariable, Cslib.Encoding.length_encProd]
  omega

private theorem length_paillierTransitionMonomialPlan_le
    (p : PaillierTransitionMonomialPlan) {R D G : ℕ}
    (hg : p.vars.length ≤ G) (hvars : ∀ v ∈ p.vars, v.1 ≤ R ∧ v.2.1 ≤ D ∧ v.2.2 ≤ R) :
    (encPaillierTransitionMonomialPlan p).length ≤
      2 * planListLength G (3 * R + 2 * D + 2) + 5 := by
  have h := length_planList_le encTransitionVariable hg fun v hv =>
    let ⟨hr, hj, ha⟩ := hvars v hv
    length_paillierTransitionVariable_le v hr hj ha
  simp only [encPaillierTransitionMonomialPlan_apply, Cslib.Encoding.length_encProd,
    encBool_apply, List.length_singleton]
  omega

private theorem length_paillierTransitionPlan_le (P : SchemeParams) (i h : ℕ) (s : PaillierSlot)
    {R D G J : ℕ}
    (hRcount : P.Rlist.length ≤ R)
    (hRval : ∀ r ∈ P.Rlist, r ≤ R)
    (hD : ∀ r, P.d r ≤ D)
    (hK : ∀ r ∈ P.Rlist, tauExp P r ≤ D)
    (hW : ∀ r ∈ P.Rlist, P.w r ≤ 2 * D)
    (hG : numVars P.toTransitionParams ≤ G) (hJ : numMonomials P.toTransitionParams ≤ J) :
    (encPaillierTransitionPlan (paillierTransitionPlan P i h s)).length ≤
      2 * planListLength R (2 * R + 8 * D + 5) + 1 +
        planListLength J (2 * planListLength G (3 * R + 2 * D + 2) + 5) := by
  let π := P.toTransitionParams
  have hrows : (encList encPaillierTransitionRowPlan (paillierTransitionPlan P i h s).rows).length ≤
      planListLength R (2 * R + 8 * D + 5) := by
    apply length_planList_le
    · simp only [paillierTransitionPlan, List.length_map, List.length_zipIdx, rList, Finset.length_sort,
        SchemeParams.toTransitionParams]
      exact (List.toFinset_card_le _).trans hRcount
    · intro p hp
      simp only [paillierTransitionPlan, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hq' := List.mem_map_of_mem (f := Prod.fst) hq
      rw [List.zipIdx_map_fst] at hq'
      have hqR : q.1 ∈ P.Rlist := by
        simpa only [rList, Finset.mem_sort, SchemeParams.toTransitionParams, List.mem_toFinset] using hq'
      exact length_paillierTransitionRowPlan_le i h s q (hRval _ hqR) (hD _) (hK _ hqR) (hW _ hqR)
  have hmonomials :
      (encList encPaillierTransitionMonomialPlan (paillierTransitionPlan P i h s).monomials).length ≤
        planListLength J (2 * planListLength G (3 * R + 2 * D + 2) + 5) := by
    apply length_planList_le
    · simp only [paillierTransitionPlan, List.length_map, List.length_zipIdx]
      rwa [length_monomialSets]
    · intro p hp
      simp only [paillierTransitionPlan, List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      apply length_paillierTransitionMonomialPlan_le
      · rw [List.length_map, Finset.length_toList]
        exact (Finset.card_le_univ _).trans hG
      intro v hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      have hv' : u.val ∈ π.varSet := u.property
      obtain ⟨hr, hj, _, ha⟩ := TransitionParams.mem_varSet.mp hv'
      have hr' : u.val.1 ∈ P.Rlist := List.mem_toFinset.mp hr
      exact ⟨hRval _ hr', hj.le.trans (hD _), ha.le.trans (hRval _ hr')⟩
  simp only [encPaillierTransitionPlan_apply, Cslib.Encoding.length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrows) 1) hmonomials

/-- The canonical plan has polynomial encoded length uniformly over all chain locations. -/
theorem exists_polynomiallyBounded_paillierTransitionPlan_length
    (hSamplers : Statements.lem_samplers) (hAdmissible : Statements.lem_admissible)
    (hAsymptotics : Statements.lem_param_asymptotics) (S : LevelledSetup)
    {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, S.Tests n →
      ∀ (i h : ℕ) (s : PaillierSlot),
        (encPaillierTransitionPlan (paillierTransitionPlan (S.prm n) i h s)).length ≤ B n := by
  let R (n : ℕ) := 2 * (S.prm n).y'
  let D (n : ℕ) := 4 * ((S.prm n).nstar + (S.prm n).Rlist.length) + 1
  let G (n : ℕ) := numVars (S.tp n)
  let J (n : ℕ) := 2 * (n + 2)
  let B (n : ℕ) := 2 * planListLength (R n) (2 * R n + 8 * D n + 5) + 1 +
    planListLength (J n) (2 * planListLength (G n) (3 * R n + 2 * D n + 2) + 5)
  have hRpoly : PolynomiallyBounded R :=
    (PolynomiallyBounded.const 2).mul (polynomiallyBounded_y' S)
  have hDpoly : PolynomiallyBounded D :=
    ((PolynomiallyBounded.const 4).mul
      ((polynomiallyBounded_nstar S).add (polynomiallyBounded_Rlist_length S))).add
      (PolynomiallyBounded.const 1)
  have hGpoly : PolynomiallyBounded G := numVars_polynomiallyBounded hAsymptotics S ht
  have hB : PolynomiallyBounded B := by
    dsimp only [B, J, planListLength]
    fun_prop
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_tauExp_le_dimension hSamplers hAsymptotics S ht] with n hTau
  intro hTests i h s
  have hRval : ∀ r ∈ (S.prm n).Rlist, r ≤ R n := fun r hr =>
    (Sanity.Params.Rlist_lt_two_y' S.alpha S.theta S.delta' n r hr).le
  have hD (r : ℕ) : (S.prm n).d r ≤ D n := d_le (S.prm n) r
  obtain ⟨_, _, hJ₁, hJ₂⟩ := (hAdmissible S.alpha S.theta S.delta' n).2 hTests
  have hRcount : (S.prm n).Rlist.length ≤ R n := by
    rw [LevelledSetup.prm, Sanity.Params.Rlist_eq]
    refine (Sanity.Params.takeUntilProductExceeds_prefix _ _).length_le.trans ?_
    exact (List.length_filter_le _ _).trans (by simp [R, LevelledSetup.prm])
  exact length_paillierTransitionPlan_le (S.prm n) i h s hRcount hRval hD
    (fun r hr => (hTau hTests r hr).trans (hD r))
    (fun r hr => (w_le_twice_dimension S n r (hTests.tau_lt r hr)).trans
      (Nat.mul_le_mul_left _ (hD r))) le_rfl (hJ₁.trans hJ₂.le)

end LevelledHE.Lib.SecurityAlt

end
