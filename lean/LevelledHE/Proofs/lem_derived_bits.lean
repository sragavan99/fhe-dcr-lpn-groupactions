module

public import LevelledHE.Statements.lem_derived_bits
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_poly
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Proofs.lem_residue_poly
public import LevelledHE.Proofs.lem_interval_failure
public import LevelledHE.Lib.Lanes.LaneBounds
public import LevelledHE.Lib.Slots.SlotPlaintext
public import LevelledHE.Lib.Paillier.Algebra
public import LevelledHE.Lib.Transition.FieldDegree
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Closed key-bit derivation, using the lifted read and the dictionary at field three. -/

@[expose] public section

namespace LevelledHE

open MvPolynomial Cslib.Probability
open scoped Matrix

private theorem sum_indicatorExponent_apply {π : TransitionParams} (I : Finset (Var π))
    (v : Var π) :
    (∑ w ∈ I, Finsupp.single w (1 : ℕ)) v = if v ∈ I then 1 else 0 := by
  simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']

private theorem indicatorExponent_injective {π : TransitionParams} :
    Function.Injective (fun I : Finset (Var π) => ∑ v ∈ I, Finsupp.single v (1 : ℕ)) := by
  intro A B h
  ext v
  have hv := DFunLike.congr_fun h v
  simp only [sum_indicatorExponent_apply] at hv
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp_all

private theorem monomialOf_eq_monomial_closed {π : TransitionParams} (I : Finset (Var π)) :
    monomialOf I = monomial (∑ w ∈ I, Finsupp.single w (1 : ℕ)) (1 : ℤ) := by
  rw [monomialOf]
  calc
    _ = ∏ v ∈ I, (X v : MvPolynomial (Var π) ℤ) ^ (1 : ℕ) := by simp
    _ = _ := by
      rw [MvPolynomial.prod_X_pow]
      have he :
          Finsupp.indicator I (fun _ _ => (1 : ℕ)) = ∑ v ∈ I, Finsupp.single v 1 := by
        ext v
        simp only [sum_indicatorExponent_apply, Finsupp.indicator_apply, dite_eq_ite]
      rw [he]

private theorem coeff_dictionaryPoly_closed {π : TransitionParams} (F : (Var π → Bool) → ℤ)
    {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    (dictionaryPoly π F).coeff (∑ v ∈ I, Finsupp.single v (1 : ℕ)) = mobiusCoeff F I := by
  simp only [dictionaryPoly, monomialOf_eq_monomial_closed, coeff_sum, coeff_C_mul, coeff_monomial,
    indicatorExponent_injective.eq_iff]
  rw [Finset.sum_eq_single_of_mem I hI]
  · simp
  · intro A _ hAI
    simp only [hAI, ite_false, mul_zero]

private theorem dictionaryPoly_support_closed {π : TransitionParams} (F : (Var π → Bool) → ℤ)
    {m : Var π →₀ ℕ} (hm : m ∈ (dictionaryPoly π F).support) :
    ∃ I ∈ dictionary π, m = ∑ v ∈ I, Finsupp.single v 1 := by
  classical
  by_contra! h
  have hz : (dictionaryPoly π F).coeff m = 0 := by
    simp only [dictionaryPoly, monomialOf_eq_monomial_closed, coeff_sum, coeff_C_mul, coeff_monomial]
    apply Finset.sum_eq_zero
    intro I hI
    simp only [Ne.symm (h I hI), ite_false, mul_zero]
  exact (mem_support_iff.mp hm) hz

private theorem boolEval_dictionaryPoly_closed {π : TransitionParams} (F : (Var π → Bool) → ℤ)
    (z : Var π → Bool) :
    boolEval z (dictionaryPoly π F) =
      ∑ I ∈ dictionary π, (dictionaryPoly π F).coeff (∑ v ∈ I, Finsupp.single v 1) *
        ((if ∀ v ∈ I, z v then (1 : ℕ) else 0) : ℤ) := by
  simp only [boolEval, dictionaryPoly, map_sum, map_mul, eval_C, monomialOf, map_prod, eval_X]
  apply Finset.sum_congr rfl
  intro I hI
  have hc := coeff_dictionaryPoly_closed F hI
  simp only [dictionaryPoly, monomialOf] at hc
  rw [hc]
  by_cases h : ∀ v ∈ I, z v = true
  · have hprod : (∏ v ∈ I, (if z v then 1 else 0 : ℤ)) = 1 :=
      Finset.prod_eq_one fun v hv => ite_eq_left (h v hv)
    rw [hprod, ite_eq_left h, Nat.cast_one]
  · obtain ⟨v, hv, hbad⟩ : ∃ v ∈ I, z v ≠ true := by push Not at h; exact h
    have hprod : (∏ v ∈ I, (if z v then 1 else 0 : ℤ)) = 0 :=
      Finset.prod_eq_zero hv (ite_eq_right hbad)
    rw [hprod, ite_eq_right h]

-- Adapted from the private product calculation in LevelledHE/Lib/Slots/SlotPlaintext.lean.
private theorem res_lt_modulus {N : ℕ} (hN : 0 < N) (a : ℤ) : res a N < N := by
  have hn : (0 : ℤ) < N := by exact_mod_cast hN
  have hm := Int.emod_lt_of_pos a hn
  unfold res
  omega

private theorem res_cast_zmod {N : ℕ} (hN : 0 < N) (a : ℤ) : (res a N : ZMod N) = a := by
  have hn : (0 : ℤ) < N := by exact_mod_cast hN
  rw [res, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hn)), ZMod.intCast_mod]

/-- A product of valid Paillier encryptions with reduced exponents has the weighted sum of their
plaintexts, reduced modulo the plaintext modulus. -/
private theorem derived_prod_pow_res_plaintext {ι : Type*} {t N : ℕ}
    (paillier : Statements.lem_paillier) (ht : 3 ≤ t) (hN : IsModulus t N)
    (s : Finset ι) (c : ι → ZMod (N ^ 2)) (a : ι → ℤ) (m : ι → ℕ)
    (hc : ∀ i ∈ s, IsUnit (c i)) (hm : ∀ i ∈ s, plaintext N (c i) = m i) :
    IsUnit (∏ i ∈ s, c i ^ res (a i) N) ∧
      plaintext N (∏ i ∈ s, c i ^ res (a i) N) = res (∑ i ∈ s, a i * m i) N := by
  classical
  have hpos : 0 < N := by
    obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := hN
    exact Nat.mul_pos hp.pos hq.pos
  have hunique := (paillier t N ht hN).2.1
  have hmul := (paillier t N ht hN).2.2.2.2.2.1
  have hspec : ∀ s' ⊆ s, ∃ μ : ℕ,
      IsUnit (∏ i ∈ s', c i ^ res (a i) N) ∧
      IsPlaintext N (∏ i ∈ s', c i ^ res (a i) N) μ ∧
      (μ : ZMod N) = ∑ i ∈ s', (a i : ZMod N) * m i := by
    intro s' hsub
    induction s' using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, ?_, by simp⟩
      simpa only [Finset.prod_empty] using
        (show IsPlaintext N 1 0 from ⟨hpos, 1, isUnit_one, by simp⟩)
    | @insert i s' hi ih =>
      have hiS : i ∈ s := hsub (Finset.mem_insert_self _ _)
      have hs' : s' ⊆ s := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      obtain ⟨μ, hsu, hsp, hsval⟩ := ih hs'
      let ci := (hc i hiS).unit
      let cs := hsu.unit
      have hic : (ci : ZMod (N ^ 2)) = c i := (hc i hiS).unit_spec
      have hcs : (cs : ZMod (N ^ 2)) = ∏ j ∈ s', c j ^ res (a j) N := hsu.unit_spec
      have hpci : IsPlaintext N ci (m i) := by
        rw [hic, ← hm i hiS]
        exact Lib.Slots.isPlaintext_plaintext (hunique ci).exists
      have hpcs : IsPlaintext N cs μ := hcs ▸ hsp
      let e := res (a i) N
      let μi := res ((e : ℤ) * m i) N
      have hpow : IsPlaintext N ((ci ^ e : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) μi := by
        simpa only [zpow_natCast] using (hmul ci ci (m i) (m i) hpci hpci).2 (e : ℤ) |>.1
      have hprodc := (hmul (ci ^ e) cs μi μ hpow hpcs).1
      refine ⟨(μi + μ) % N, ?_, ?_, ?_⟩
      · rw [Finset.prod_insert hi]
        exact ((hc i hiS).pow _).mul hsu
      · simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hic, hcs, Finset.prod_insert hi]
          using hprodc
      · rw [Finset.sum_insert hi, ZMod.natCast_mod, Nat.cast_add, hsval]
        congr 1
        dsimp only [μi, e]
        rw [res_cast_zmod hpos, Int.cast_mul, Int.cast_natCast, res_cast_zmod hpos, Int.cast_natCast]
  obtain ⟨μ, hu, hp, hμ⟩ := hspec s le_rfl
  refine ⟨hu, ?_⟩
  have hone := Lib.Slots.isPlaintext_plaintext ⟨μ, hp⟩
  obtain ⟨x, -, hx⟩ := hunique hu.unit
  have hpμ : plaintext N (∏ i ∈ s, c i ^ res (a i) N) = μ := by
    rw [← hu.unit_spec] at hp hone
    exact (hx _ hone).trans (hx _ hp).symm
  rw [hpμ]
  have hcast : (μ : ZMod N) = (res (∑ i ∈ s, a i * m i) N : ZMod N) := by
    simpa only [res_cast_zmod hpos, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hμ
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast_of_lt hp.1, ZMod.val_natCast_of_lt (res_lt_modulus hpos _)] using hval

set_option maxHeartbeats 1000000 in
/-- Every field's exact read bound is strictly below `2 / Ξ` when the tests pass. -/
theorem readFailureBound_lt_two_div_Xi {α θ δ' : ℚ} {lam : ℕ}
    (ht : SetupTests α θ δ' lam) {r : ℕ}
    (hr : r ∈ (params α θ δ' lam).toTransitionParams.R)
    (ha : (params α θ δ' lam).toTransitionParams.Admissible) :
    readFailureBound (params α θ δ' lam).toTransitionParams r <
      2 / ((params α θ δ' lam).Xi : ℝ) := by
  let p := params α θ δ' lam
  obtain ⟨hrp, hro⟩ := ha.oddPrime_R r hr
  have hExp := Lib.Lanes.read_exponent_le (ha.w_pos r hr) hrp hro
  have ht0 : 0 < p.t := by have := ht.t_ge; change 0 < (params α θ δ' lam).t; omega
  have hH : 0 < p.H := by rw [Sanity.Params.H_eq]; exact Nat.mul_pos (by positivity) (Lib.Lanes.gamma_pos α θ δ' lam)
  have hKstar : 0 < p.Kstar := by rw [Sanity.Params.Kstar_eq]; positivity
  have hR : 0 < p.Rlist.length := List.length_pos_of_mem (List.mem_toFinset.mp hr)
  have hXi : 1 < p.Xi := by
    change 1 < (params α θ δ' lam).Xi
    rw [Sanity.Params.Xi_eq]
    change 1 < 2 ^ 14 * p.H * p.Kstar * p.Rlist.length
    have hpos : 0 < p.H * p.Kstar * p.Rlist.length := by positivity
    calc
      1 < (2 : ℕ) ^ 14 := by decide
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by rw [← mul_assoc]; exact hpos)
  let l := Nat.clog 2 p.Xi
  have hl : 0 < l := Nat.clog_pos (by decide) hXi
  have he : (2 : ℝ) < Real.exp (7 / 10) := by
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    exact Real.exp_lt_exp.mpr (by linarith [Real.log_two_lt_d9])
  have hXiExp : (p.Xi : ℝ) < Real.exp ((7 / 10 : ℝ) * (l : ℝ)) := by
    calc
      (p.Xi : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) p.Xi
      _ < _ := by
        rw [mul_comm, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he (by norm_num) hl.ne'
  calc
    readFailureBound p.toTransitionParams r
      ≤ 2 * Real.exp (-(7 / 10 : ℝ) * (l : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)
    _ = 2 / Real.exp ((7 / 10 : ℝ) * (l : ℝ)) := by rw [neg_mul, Real.exp_neg, div_eq_mul_inv]; rfl
    _ < 2 / (p.Xi : ℝ) := div_lt_div_of_pos_left (by norm_num) (by exact_mod_cast Nat.zero_lt_of_lt hXi) hXiExp

set_option maxHeartbeats 600000 in
private theorem derived_bit_of_valid {π : TransitionParams} (ha : π.Admissible) (h3 : 3 ∈ π.R)
    (key : TransitionKey π) (hkey : key.IsClosed) (i : Fin (4 * π.t)) (u : ReadCoins π 3) :
    let N := key.pub.N
    let b := exponentBits π N i
    let Y := derivedBitRead key.pub i u
    let p := derivedBitPolynomial key.pub i u
    let value := residueValue 3 1 (π.W 3) (boolEval (truePoint key.mask) Y)
    let c := (derivedBit key.pub i u : ZMod (N ^ 2))
    (∀ m ∈ p.support, ∃ I ∈ dictionary π, m = ∑ v ∈ I, Finsupp.single v 1) ∧
      boolEval (truePoint key.mask) p = value ∧
      IsUnit c ∧ plaintext N c = res ((N / 2 : ℕ) * value) N ∧
      (IntervalEvent key 3 Y →
        value = (b.toNat : ℤ) ∧ plaintext N c = (N / 2) * b.toNat ∧
          phaseError N c b = (b.toNat : ℝ) / (2 * N) ∧
          phaseError N c b ≤ 1 / (2 * Nstar π.t)) := by
  dsimp only
  let N := key.pub.N
  let b := exponentBits π N i
  let ω : Fin (4 * π.t) → ZMod 3 := fun j => if j = i then 1 else 0
  have ht : 3 ≤ π.t := by have := ha.t_ge; omega
  have hpos : 0 < N := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hkey.1.modulus).1.trans' (by decide)
  have hrespoly := lem_residue_poly π ha key hkey.1 3 h3 ω 1 (by decide)
  let Y := derivedBitRead key.pub i u
  let F : (Var π → Bool) → ℤ := fun z => residueValue 3 1 (π.W 3) (boolEval z Y)
  let p : MvPolynomial (Var π) ℤ := derivedBitPolynomial key.pub i u
  let c := (derivedBit key.pub i u : ZMod (N ^ 2))
  have hp : p = dictionaryPoly π F := rfl
  obtain ⟨hdeg, hvars⟩ := (hrespoly.2.2.2.1 u).1
  have hF : multilinearOf F = residuePoly π 3 1 (liftedRead key.pub 3 ω u) := rfl
  have hvalue : boolEval (truePoint key.mask) p = F (truePoint key.mask) := by
    rw [hp]
    symm
    refine (lem_poly π).2.1.1 F (fun r _ => ?_) key.mask hkey.1.weight_le
    rw [hF]
    by_cases hr : r = 3
    · subst r
      exact (Lib.Transition.fieldDegree_le_totalDegree _ 3).trans (hdeg.trans (by omega))
    · rw [Lib.Transition.fieldDegree_eq_zero_of_vars (fun v hv hvr => hr (hvr.symm.trans (hvars v hv)))]
      exact Nat.zero_le _
  let coeff := fun I => (N / 2 : ℕ) * p.coeff (∑ v ∈ I, Finsupp.single v 1)
  let m := fun I : Finset (Var π) => if ∀ v ∈ I, truePoint key.mask v then 1 else (0 : ℕ)
  have heval : boolEval (truePoint key.mask) p =
      ∑ I ∈ dictionary π, p.coeff (∑ v ∈ I, Finsupp.single v 1) * (m I : ℤ) := by
    rw [hp, boolEval_dictionaryPoly_closed]
    apply Finset.sum_congr rfl
    intro I _
    unfold m
    by_cases h : ∀ v ∈ I, truePoint key.mask v = true
    · rw [ite_eq_left h, ite_eq_left h]
    · simp only [ite_eq_right h, Nat.cast_zero]
  have hsum : (∑ I ∈ dictionary π, coeff I * m I) = (N / 2 : ℕ) * F (truePoint key.mask) := by
    simp only [coeff, mul_assoc]
    rw [← Finset.mul_sum]
    exact congrArg (fun y : ℤ => (N / 2 : ℕ) * y) (heval.symm.trans hvalue)
  have htarget : 0 < key.pub.N' := hkey.2.symm ▸ hpos
  let : NeZero (key.pub.N' ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt htarget)⟩
  have hhom := derived_prod_pow_res_plaintext lem_paillier ht hkey.1.modulus'
    (dictionary π) (fun I => (key.pub.monomials I : ZMod (key.pub.N' ^ 2))) coeff m
    hkey.1.monomial_unit hkey.1.monomial_plaintext
  have hh : IsUnit ((derivedBit key.pub i u : ℕ) : ZMod (key.pub.N' ^ 2)) ∧
      plaintext key.pub.N' (derivedBit key.pub i u) =
        res ((N / 2 : ℕ) * F (truePoint key.mask)) key.pub.N' := by
    have hcast : ((derivedBit key.pub i u : ℕ) : ZMod (key.pub.N' ^ 2)) =
        ∏ I ∈ dictionary π, (key.pub.monomials I : ZMod (key.pub.N' ^ 2)) ^
          res (coeff I) key.pub.N' := by
      exact ZMod.natCast_zmod_val _
    rw [hcast, ← hsum]
    exact hhom
  have hc : IsUnit c ∧ plaintext N c = res ((N / 2 : ℕ) * F (truePoint key.mask)) N := by
    have convert_target (n : ℕ) (hn : n = N)
        (hh : IsUnit ((derivedBit key.pub i u : ℕ) : ZMod (n ^ 2)) ∧
          plaintext n (derivedBit key.pub i u) = res ((N / 2 : ℕ) * F (truePoint key.mask)) n) :
        IsUnit c ∧ plaintext N c = res ((N / 2 : ℕ) * F (truePoint key.mask)) N := by
      subst n
      exact hh
    exact convert_target key.pub.N' hkey.2 hh
  refine ⟨fun m hm => dictionaryPoly_support_closed F hm, hvalue, hc.1, hc.2, ?_⟩
  intro hinterval
  have hinner := hrespoly.2.2.2.2 u hinterval
  have hω : ω = Pi.single i 1 := by ext j; simp [ω, Pi.single_apply]
  have hdot : ω ⬝ᵥ (fun j => if exponentBits π N j then (1 : ZMod 3) else 0) =
      if b then 1 else 0 := by rw [hω, single_one_dotProduct]
  rw [hdot] at hinner
  have hv : F (truePoint key.mask) = (b.toNat : ℤ) := by
    have hFread : F (truePoint key.mask) = boolEval (truePoint key.mask) (residuePoly π 3 1 Y) :=
      (Sanity.Transition.boolEval_residuePoly π 3 1 Y (truePoint key.mask)).symm
    rw [hFread]
    change boolEval (truePoint key.mask) (residuePoly π 3 1 Y) =
      (if (if b then (1 : ZMod 3) else 0) = 1 then 1 else 0) at hinner
    rw [hinner]
    cases b <;> decide
  have hlt : N / 2 * b.toNat < N := by
    cases b
    · simpa only [Bool.toNat_false, mul_zero] using hpos
    · simpa only [Bool.toNat_true, mul_one] using Nat.div_lt_self hpos (by decide : 1 < (2 : ℕ))
  have hplain : plaintext N c = (N / 2) * b.toNat := by
    rw [hc.2, hv, ← Nat.cast_mul]
    let : NeZero N := ⟨Nat.ne_of_gt hpos⟩
    simp only [Lib.Paillier.res_eq_val, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
  have hif : (N / 2) * b.toNat = (if b then N / 2 else 0) := by cases b <;> simp
  have hbit := (lem_paillier π.t N ht hkey.1.modulus).2.2.2.2.2.2.2.1 c b hc.1 (hplain.trans hif)
  refine ⟨hv, hplain, ?_, ?_⟩
  · change phaseError N c b = (b.toNat : ℝ) / (2 * N)
    have hnum : (b.toNat : ℝ) = if b then 1 else 0 := by cases b <;> norm_num
    rw [hnum]
    exact hbit.2.1
  · change phaseError N c b ≤ 1 / (2 * Nstar π.t)
    rw [hbit.2.1]
    exact hbit.2.2

theorem lem_derived_bits : Statements.lem_derived_bits := by
  intro α θ δ' lam htests
  dsimp only
  intro key hkey i
  let π := (params α θ δ' lam).toTransitionParams
  let ω : Fin (4 * π.t) → ZMod 3 := fun j => if j = i then 1 else 0
  have ha := ((lem_admissible α θ δ' lam).2 htests).1
  have h3 : 3 ∈ π.R := by
    obtain ⟨l, hl⟩ := Sanity.Params.Rlist_cons α θ δ' lam
    apply List.mem_toFinset.mpr
    rw [hl]
    exact List.mem_cons_self
  exact ⟨derived_bit_of_valid ha h3 key hkey i, (lem_interval_failure π ha key hkey.1).1 3 h3 ω,
    readFailureBound_lt_two_div_Xi htests h3 ha⟩

end LevelledHE

end
