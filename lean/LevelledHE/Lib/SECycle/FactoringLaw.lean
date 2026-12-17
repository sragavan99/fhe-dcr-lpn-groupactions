module

public import LevelledHE.Lib.SECycle.ExactView
public import LevelledHE.Lib.Paillier.Algebra
public import LevelledHE.Proofs.rem_se_uniformity
public import CslibFrontier.Probability.PMF.SupportTsum

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

theorem modulusLaw_support (P : SE.PrimeSampler) (t : ℕ) (ht : t ∈ P.lengths)
    {factors : Option (ℕ × ℕ)} (hf : factors ∈ (P.modulusLaw t).support) :
    ∃ p q, factors = some (p, q) ∧ IsModulus t (p * q) := by
  have ht₃ := P.lengths_ge _ ht
  have hnone := P.bound_lt_one _ ht
  have hsuccess : ∃ o ∈ ({o : Option (ℕ × ℕ) | o.isSome = true} :
      Set (Option (ℕ × ℕ))), o ∈ (ProbComp.eval (SE.drawModulus P t)).support := by
    by_contra hn
    rw [SE.PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_not_exists _ hn,
      PMF.mem_support_pure_iff] at hf
    subst factors
    -- No pair of distinct supported primes can have total single-atom mass one.
    have hsingle : ∀ p ∈ (ProbComp.eval (P.run t)).support, ∀ q ∈ (ProbComp.eval (P.run t)).support,
        SE.distinctPrimePair p q = none := by
      intro p hp q hq
      cases he : SE.distinctPrimePair p q with
      | none => rfl
      | some pq =>
        exfalso
        apply hn
        refine ⟨some pq, rfl, ?_⟩
        simp only [SE.drawModulus, SE.drawPrimePair, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
        exact ⟨p, hp, q, hq, he.symm⟩
    -- The failure and atom estimates force at least two distinct supported primes.
    have hδ := P.failure_le _ ht
    have hεnonneg : 0 ≤ P.epsilon t := P.atom_le _ ht 2 Nat.prime_two |>.trans' ENNReal.toReal_nonneg
    have hsucc : ∃ p, some p ∈ (ProbComp.eval (P.run t)).support := by
      by_contra! h
      have hsupport : (ProbComp.eval (P.run t)).support ⊆ {none} := by
        intro o ho
        cases o with
        | none => rfl
        | some p => exact (h p ho).elim
      have hm : (ProbComp.eval (P.run t)) none = 1 := by
        rw [← (ProbComp.eval (P.run t)).tsum_coe, tsum_eq_single none]
        intro a ha
        exact ((ProbComp.eval (P.run t)).apply_eq_zero_iff a).mpr fun hs => ha (hsupport hs)
      rw [hm, ENNReal.toReal_one] at hδ
      linarith
    obtain ⟨p, hp⟩ := hsucc
    have hsupport : (ProbComp.eval (P.run t)).support ⊆ {none, some p} := by
      intro o ho
      cases o with
      | none => simp
      | some q =>
        have hh := hsingle _ hp _ ho
        have hpq : p = q := by
          by_contra hne
          simp [SE.distinctPrimePair, hne] at hh
        simp [hpq]
    have htotal : (ProbComp.eval (P.run t)) none + (ProbComp.eval (P.run t)) (some p) = 1 := by
      rw [← (ProbComp.eval (P.run t)).tsum_coe,
        tsum_eq_sum (s := ({none, some p} : Finset (Option ℕ)))]
      · simp
      · intro a ha
        exact ((ProbComp.eval (P.run t)).apply_eq_zero_iff a).mpr fun ha' => ha (by simpa using hsupport ha')
    have htotal' := congrArg ENNReal.toReal htotal
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one]
      at htotal'
    have hε := P.atom_le _ ht _ (P.validOutputs _ ht₃ _ hp).1
    have hδnonneg := ENNReal.toReal_nonneg.trans hδ
    linarith
  have hf' := hf
  rw [SE.PrimeSampler.modulusLaw, OracleComp.totalConditionedSome_of_exists _ hsuccess,
    OracleComp.conditionedSome, PMF.mem_support_filter_iff] at hf'
  cases factors with
  | none => exact Bool.noConfusion hf'.1
  | some pq =>
    obtain ⟨p, q⟩ := pq
    have hpq := hf'.2
    simp only [SE.drawModulus, SE.drawPrimePair, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpq
    obtain ⟨op, hp, oq, hq, he⟩ := hpq
    cases op with
    | none => cases he
    | some a =>
      cases oq with
      | none => cases he
      | some b =>
        have hab : a ≠ b := by
          intro hh
          simp [SE.distinctPrimePair, hh] at he
        change some (p, q) = (if a = b then none else some (a, b)) at he
        rw [ite_eq_right hab] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        have hp' := P.validOutputs _ ht₃ _ hp
        have hq' := P.validOutputs _ ht₃ _ hq
        exact ⟨p, q, rfl, p, q, hp'.1, hq'.1, hab, hp'.2.1, hp'.2.2, hq'.2.1, hq'.2.2, rfl⟩

theorem modulus_bounds_of_isModulus {t N : ℕ} (h : IsModulus t N) :
    Nstar t ≤ N ∧ N < 2 ^ (2 * t) := by
  obtain ⟨p, q, hp, hq, _, hpLo, hpHi, hqLo, hqHi, rfl⟩ := h
  constructor
  · rw [Nstar, show 2 * t - 2 = (t - 1) + (t - 1) by omega, pow_add]
    exact Nat.mul_le_mul hpLo hqLo
  · rw [two_mul, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right hpHi hq.pos).trans_le (Nat.mul_le_mul_left _ hqHi.le)

theorem modulus_squared_lt_word_bound {t N : ℕ} (h : IsModulus t N) :
    N ^ 2 < 2 ^ (4 * t) := by
  have hbound := Nat.pow_lt_pow_left (modulus_bounds_of_isModulus h).2 (by decide : 2 ≠ 0)
  simpa only [← pow_mul, show 2 * t * 2 = 4 * t by omega] using hbound

theorem exactSetupLaw_support {P : SE.PrimeSampler} {t N seed : ℕ} (ht : t ∈ P.lengths)
    (h : (N, seed) ∈ (SE.exactSetupLaw P t).support) :
    IsModulus t N ∧ ∃ γ : (ZMod (N ^ 2))ˣ, seed = (γ : ZMod (N ^ 2)).val := by
  simp only [SE.exactSetupLaw, PMF.mem_support_bind_iff] at h
  obtain ⟨factors, hf, h⟩ := h
  obtain ⟨p, q, rfl, hN⟩ := modulusLaw_support P t ht hf
  have hpos : 0 < p * q :=
    (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hN).1.pos
  simp only [dite_eq_left hpos, PMF.mem_support_map_iff] at h
  obtain ⟨γ, _, he⟩ := h
  have he' : N = p * q ∧ seed = (γ : ZMod ((p * q) ^ 2)).val := Prod.mk.inj he.symm
  obtain ⟨rfl, rfl⟩ := he'
  exact ⟨hN, γ, rfl⟩

theorem seddhSetup_support {P : SE.PrimeSampler} {tOf : ℕ → ℕ} {ell N g x : ℕ}
    (ht : tOf ell ∈ P.lengths) (h : (N, g, x) ∈ (SE.seddhSetup P tOf ell).support) :
    IsModulus (tOf ell) N ∧ ∃ γ : (ZMod (N ^ 2))ˣ,
      g = SE.baseFromSeed N (γ : ZMod (N ^ 2)).val := by
  simp only [SE.seddhSetup, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨⟨M, seed⟩, hs, y, _, he⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨hN, γ, rfl⟩ := exactSetupLaw_support ht hs
  exact ⟨hN, γ, rfl⟩

/-- The base order divides the modulus totient, by the group calculation of
`rem_se_uniformity`. -/
theorem baseFromSeed_pow_totient {t N : ℕ} (ht : 3 ≤ t) (hN : IsModulus t N)
    (γ : (ZMod (N ^ 2))ˣ) :
    (SE.baseFromSeed N (γ : ZMod (N ^ 2)).val : ZMod (N ^ 2)) ^ N.totient = 1 := by
  have hNpos := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hN).1
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  let g := γ ^ (2 * N)
  have hg : g ∈ Finset.univ.image (fun gamma : (ZMod (N ^ 2))ˣ => gamma ^ (2 * N)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have ho := (rem_se_uniformity t N ht hN).2.2.2.2 g hg |>.1
  have hpow : g ^ N.totient = 1 := orderOf_dvd_iff_pow_eq_one.mp ho
  have hv := congrArg (fun u : (ZMod (N ^ 2))ˣ => (u : ZMod (N ^ 2))) hpow
  simpa only [SE.baseFromSeed, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, Units.val_one, g]
    using hv

private theorem totient_eq_factors {t N p q : ℕ} (hmod : IsModulus t N)
    (hp : 1 < p) (hq : 1 < q) (hprod : p * q = N) :
    N.totient = (p - 1) * (q - 1) := by
  obtain ⟨a, b, ha, hb, hne, _, _, _, _, hab⟩ := hmod
  rw [hab] at hprod ⊢
  rw [Nat.totient_mul ((Nat.coprime_primes ha hb).mpr hne), Nat.totient_prime ha, Nat.totient_prime hb]
  rcases mul_eq_mul_primes_cases ha hb hp hq hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact mul_comm _ _

private theorem pow_mod_eq_one_iff {N : ℕ} (hN : 1 < N) (B k : ℕ) :
    B ^ k % N ^ 2 = 1 ↔ (B : ZMod (N ^ 2)) ^ k = 1 := by
  rw [← ZMod.val_natCast, Nat.cast_pow]
  have hN' : N ^ 2 ≠ 1 := by nlinarith
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  rw [← ZMod.val_one'' hN']
  exact (ZMod.val_injective _).eq_iff

private theorem realPair_pow_totient {N g x rho : ℕ}
    [NeZero (N ^ 2)] (h : (g : ZMod (N ^ 2)) ^ N.totient = 1) :
    ((SE.seddhRealPairAt N g x rho).2 : ZMod (N ^ 2)) ^ N.totient = 1 := by
  simp only [SE.seddhRealPairAt, SE.publicPower, ZMod.natCast_zmod_val]
  rw [← pow_mul, Nat.mul_comm (x * rho), pow_mul, h, one_pow]

private theorem randomPair_pow_totient_iff {t N g rho s a : ℕ}
    (ht : 3 ≤ t) (hmod : IsModulus t N) (ha : a < N)
    (h : (g : ZMod (N ^ 2)) ^ N.totient = 1) :
    ((SE.seddhRandomPairAt N g rho s a).2 : ZMod (N ^ 2)) ^ N.totient = 1 ↔ a = 0 := by
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hmod).1
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  simp only [SE.seddhRandomPairAt, ZMod.natCast_zmod_val, mul_pow]
  rw [← pow_mul (g : ZMod (N ^ 2)), Nat.mul_comm s, pow_mul, h, one_pow, one_mul, ← pow_mul,
    ← orderOf_dvd_iff_pow_eq_one, ZMod.orderOf_one_add_natCast hN.pos,
    (Lib.Paillier.coprime_totient_of_isModulus ht hmod).dvd_mul_right]
  exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd ha, fun hz => hz ▸ dvd_zero N⟩

private def factorCheck (t : ℕ) (F : SE.ModulusFactoringCircuit t) (N : ℕ) : Bool :=
  let ab := SE.factoringCircuitFactors t F N
  decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N)

private theorem factoringChallengeTest_encKeyCycleView (t : ℕ) (F : SE.ModulusFactoringCircuit t)
    (v : SE.KeyCycleView) (hN : v.publicData.N < 2 ^ (4 * t)) (hB : v.challenge.2 < 2 ^ (4 * t)) :
    SE.factoringChallengeTest t F (SE.encKeyCycleView t v) =
      (factorCheck t F v.publicData.N &&
       decide (v.challenge.2 ^ (((SE.factoringCircuitFactors t F v.publicData.N).1 - 1) *
         ((SE.factoringCircuitFactors t F v.publicData.N).2 - 1)) % v.publicData.N ^ 2 = 1)) := by
  let w := 4 * t
  let N := v.publicData.N
  let B := v.challenge.2
  let pref := SE.publicResiduesWord t v.publicData ++ v.table.flatMap (SE.pairWord t) ++
    writeBits w v.challenge.1
  have hword : SE.encKeyCycleView t v = pref ++ writeBits w B := by
    simp only [SE.encKeyCycleView, SE.pairWord, pref, w, B, List.append_assoc]
  have hlast : (SE.encKeyCycleView t v).drop ((SE.encKeyCycleView t v).length - w) = writeBits w B := by
    rw [hword, List.length_append, Sanity.Levelled.length_writeBits, Nat.add_sub_cancel,
      List.drop_left]
  have hfirst : (SE.encKeyCycleView t v).take w = writeBits w N := by
    simp only [SE.encKeyCycleView, SE.publicResiduesWord, List.append_assoc, w, N]
    exact List.take_left' (Sanity.Levelled.length_writeBits _ _)
  unfold SE.factoringChallengeTest
  change _ = _
  rw [hfirst, hlast, Sanity.Levelled.natOfBits_writeBits hN, Sanity.Levelled.natOfBits_writeBits hB]
  have h (p q N B : ℕ) :
      (if 1 < p ∧ 1 < q ∧ p * q = N then decide (B ^ ((p - 1) * (q - 1)) % N ^ 2 = 1)
        else false) =
        (decide (1 < p ∧ 1 < q ∧ p * q = N) &&
          decide (B ^ ((p - 1) * (q - 1)) % N ^ 2 = 1)) := by
    split <;> rename_i h
    · rw [decide_eq_true h, Bool.true_and]
    · rw [decide_eq_false h, Bool.false_and]
  exact h (SE.factoringCircuitFactors t F N).1 (SE.factoringCircuitFactors t F N).2 N B

private theorem realPair_factorCheck {t N g x rho : ℕ} (ht : 3 ≤ t)
    (hmod : IsModulus t N) (hg : (g : ZMod (N ^ 2)) ^ N.totient = 1)
    (F : SE.ModulusFactoringCircuit t) (table : List SE.Pair) :
    SE.factoringChallengeTest t F
      (SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, SE.seddhRealPairAt N g x rho⟩) =
      factorCheck t F N := by
  let ab := SE.factoringCircuitFactors t F N
  let B := (SE.seddhRealPairAt N g x rho).2
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hmod).1
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  have hB : B < 2 ^ (4 * t) := (ZMod.val_lt _).trans (modulus_squared_lt_word_bound hmod)
  have hN' : N < 2 ^ (4 * t) := (modulus_bounds_of_isModulus hmod).2.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [factoringChallengeTest_encKeyCycleView _ _ _ hN' hB]
  change (factorCheck t F N &&
    decide (B ^ ((ab.1 - 1) * (ab.2 - 1)) % N ^ 2 = 1)) = factorCheck t F N
  by_cases hab : 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N
  · have htot := totient_eq_factors hmod hab.1 hab.2.1 hab.2.2
    have hbool : factorCheck t F N = true := decide_eq_true hab
    rw [hbool, Bool.true_and]
    apply decide_eq_true
    rw [← htot, pow_mod_eq_one_iff hN]
    exact realPair_pow_totient hg
  · have hbool : factorCheck t F N = false := decide_eq_false hab
    rw [hbool, Bool.false_and]

private theorem randomPair_factorCheck {t N g x rho s a : ℕ} (ht : 3 ≤ t)
    (hmod : IsModulus t N) (hg : (g : ZMod (N ^ 2)) ^ N.totient = 1) (ha : a < N)
    (F : SE.ModulusFactoringCircuit t) (table : List SE.Pair) :
    SE.factoringChallengeTest t F
      (SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, SE.seddhRandomPairAt N g rho s a⟩) =
      (factorCheck t F N && decide (a = 0)) := by
  let ab := SE.factoringCircuitFactors t F N
  let B := (SE.seddhRandomPairAt N g rho s a).2
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hmod).1
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  have hB : B < 2 ^ (4 * t) := (ZMod.val_lt _).trans (modulus_squared_lt_word_bound hmod)
  have hN' : N < 2 ^ (4 * t) := (modulus_bounds_of_isModulus hmod).2.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [factoringChallengeTest_encKeyCycleView _ _ _ hN' hB]
  change (factorCheck t F N && decide (B ^ ((ab.1 - 1) * (ab.2 - 1)) % N ^ 2 = 1)) = _
  by_cases hab : 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N
  · have htot := totient_eq_factors hmod hab.1 hab.2.1 hab.2.2
    have hbool : factorCheck t F N = true := decide_eq_true hab
    rw [hbool, Bool.true_and, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← htot, pow_mod_eq_one_iff hN]
    exact randomPair_pow_totient_iff ht hmod ha hg
  · have hbool : factorCheck t F N = false := decide_eq_false hab
    rw [hbool, Bool.false_and, Bool.false_and]

private noncomputable def factoringPairLaw (t : ℕ) (F : SE.ModulusFactoringCircuit t) (N : ℕ)
    (z : Bool) : PMF Bool :=
  if z then (SE.uniformRange N).map (fun a => factorCheck t F N && decide (a = 0))
  else PMF.pure (factorCheck t F N)

private theorem uniformRange_support {m a : ℕ} (hm : 0 < m) (ha : a ∈ (SE.uniformRange m).support) :
    a < m := by
  have hn : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  simpa [SE.uniformRange, hn] using ha

private theorem factoringPairLaw_map {t N g x : ℕ}
    (ht : 3 ≤ t) (hmod : IsModulus t N) (hg : (g : ZMod (N ^ 2)) ^ N.totient = 1)
    (F : SE.ModulusFactoringCircuit t) (table : List SE.Pair) (z : Bool) :
    (SE.keyCycleChallenge z N g x).map
      (fun c => SE.factoringChallengeTest t F
        (SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩)) =
      factoringPairLaw t F N z := by
  cases z with
  | false =>
    simp only [SE.keyCycleChallenge, factoringPairLaw, Bool.false_eq_true, ite_false,
      SE.seddhRealPair, PMF.map_comp]
    trans (SE.uniformRange (N ^ 2)).map (fun _ => factorCheck t F N)
    · exact PMF.map_congr_on_support _ _ _ fun _ _ => realPair_factorCheck ht hmod hg F table
    · exact PMF.map_const _ _
  | true =>
    simp only [SE.keyCycleChallenge, factoringPairLaw, ite_true, SE.seddhRandomPair, PMF.map_bind,
      PMF.map_comp]
    have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hmod).1
    have h (rho s : ℕ) :
        (SE.uniformRange N).map ((fun c => SE.factoringChallengeTest t F
            (SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩)) ∘
              SE.seddhRandomPairAt N g rho s) =
          (SE.uniformRange N).map (fun a => factorCheck t F N && decide (a = 0)) :=
      PMF.map_congr_on_support _ _ _ fun _ ha =>
        randomPair_factorCheck ht hmod hg (uniformRange_support hN.pos ha) F table
    simp only [h, PMF.bind_const]

private noncomputable def factoringLaw (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (F : SE.ModulusFactoringCircuit (tOf ell)) (z : Bool) : PMF Bool :=
  (SE.seddhSetup P tOf ell).bind fun (N, _, _) => factoringPairLaw (tOf ell) F N z

private theorem encSEDDHInput_empty_table (t N g h : ℕ) (c : SE.Pair) :
    SE.encSEDDHInput t (N, g, h, c.1, c.2) = SE.encKeyCycleView t ⟨⟨N, g, h⟩, [], c⟩ := by
  simp only [SE.encSEDDHInput, SE.encKeyCycleView, SE.publicResiduesWord, SE.pairWord,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem seddh_factoringLaw (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (ht : tOf ell ∈ P.lengths) (F : SE.ModulusFactoringCircuit (tOf ell)) (z : Bool) :
    (if z then SE.seddhRandom P tOf ell else SE.seddhReal P tOf ell).map
      (SE.factoringChallengeTest (tOf ell) F) = factoringLaw P tOf ell F z := by
  have heq : (if z then SE.seddhRandom P tOf ell else SE.seddhReal P tOf ell) =
      (SE.seddhSetup P tOf ell).bind fun (N, g, x) =>
        (SE.keyCycleChallenge z N g x).map fun c =>
          SE.encKeyCycleView (tOf ell) ⟨⟨N, g, SE.publicPower N g x⟩, [], c⟩ := by
    cases z <;>
      simp only [SE.seddhReal, SE.seddhRandom, SE.keyCycleChallenge, Bool.false_eq_true,
        ite_true, ite_false, ← encSEDDHInput_empty_table, Prod.eta]
  rw [heq, PMF.map_bind, factoringLaw]
  apply PMF.bind_congr_on_support
  rintro ⟨N, g, x⟩ hs
  have ht₃ := P.lengths_ge _ ht
  obtain ⟨hmod, γ, hg⟩ := seddhSetup_support ht hs
  have hg' : (g : ZMod (N ^ 2)) ^ N.totient = 1 := by
    rw [hg]
    exact baseFromSeed_pow_totient ht₃ hmod γ
  simpa only [PMF.map_comp, Function.comp_def] using factoringPairLaw_map ht₃ hmod hg' F [] z

private theorem keyCycleView_factoringLaw (P : SE.PrimeSampler) (π : SE.TransitionParams)
    (ht : π.t ∈ P.lengths) (F : SE.ModulusFactoringCircuit π.t) (z : Bool) :
    ((SE.keyCycleView P π (SE.keyCycleChallenge z)).map (SE.encKeyCycleView π.t)).map
      (SE.factoringChallengeTest π.t F) =
      factoringLaw P (fun _ => π.t) π.ell F z := by
  rw [PMF.map_comp, factoringLaw]
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
    PMF.pure_map, Function.comp_apply]
  apply PMF.bind_congr_on_support
  rintro ⟨N, g, x⟩ hs
  have ht₃ := P.lengths_ge _ ht
  obtain ⟨hmod, γ, hg⟩ := seddhSetup_support ht hs
  have hg' : (g : ZMod (N ^ 2)) ^ N.totient = 1 := by
    rw [hg]
    exact baseFromSeed_pow_totient ht₃ hmod γ
  let tableLaw := SE.sampleTable π N g (SE.publicPower N g x) x (SE.uniformRange (N ^ 2))
  let decision := factoringPairLaw π.t F N z
  trans tableLaw.bind (fun _ => decision)
  · refine congrArg (PMF.bind tableLaw) (funext fun table => ?_)
    exact factoringPairLaw_map ht₃ hmod hg' F table z
  · exact PMF.bind_const _ _

private theorem keyCycle_factoringLaw (P : SE.PrimeSampler) (lam : ℕ)
    (ht : SE.KeyCycleDefined P lam) (F : SE.ModulusFactoringCircuit (SE.params lam).t) (z : Bool) :
    (SE.keyCycleGame P lam z).map (SE.factoringChallengeTest (SE.params lam).t F) =
      factoringLaw P (fun _ => (SE.params lam).t) (SE.params lam).ell F z := by
  rw [SE.keyCycleGame, keyCycleGameWith_of_defined ht.1 ht.2]
  exact keyCycleView_factoringLaw P (SE.params lam).toTransitionParams ht.2 F z

private theorem factoringLaw_real (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (ht : tOf ell ∈ P.lengths) (F : SE.ModulusFactoringCircuit (tOf ell)) :
    Game.succProbability (factoringLaw P tOf ell F false) = SE.factoringCircuitSuccess P (tOf ell) F := by
  let t := tOf ell
  let modVal : Option (ℕ × ℕ) → ℕ
    | some (p, q) => p * q
    | none => 1
  have hspec : factoringLaw P tOf ell F false =
      ((P.modulusLaw t).map modVal).map (factorCheck t F) := by
    simp only [factoringLaw, SE.seddhSetup, SE.exactSetupLaw, factoringPairLaw, Bool.false_eq_true,
      ite_false, PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
    apply PMF.bind_congr_on_support
    intro factor hf
    obtain ⟨p, q, rfl, hmod⟩ := modulusLaw_support P t ht hf
    have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
    simp only [dite_eq_left hN.pos, PMF.bind_bind, PMF.pure_bind, PMF.bind_const, modVal]
    rfl
  rw [hspec, SE.factoringCircuitSuccess]
  unfold modulusFactoringGame
  apply congrArg Game.succProbability
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure,
    PMF.pure_bind, PMF.map, modVal]
  rfl

private theorem uniformRange_eq_zero_mass {N : ℕ} (h : 0 < N) :
    ((SE.uniformRange N).map (fun a => decide (a = 0))) true = (N : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single 0]
  · have hn : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr h⟩
    simp [SE.uniformRange, hn, PMF.uniformOfFinset_apply, h]
  · intro a ha
    simp [ha]

private theorem factoringPairLaw_true_le {t N : ℕ} (F : SE.ModulusFactoringCircuit t)
    (hmod : IsModulus t N) (ht : 3 ≤ t) :
    factoringPairLaw t F N true true ≤
      factoringPairLaw t F N false true * (Nstar t : ℝ≥0∞)⁻¹ := by
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hmod).1
  cases h : factorCheck t F N with
  | false =>
    simp only [factoringPairLaw, ite_true, Bool.false_eq_true, ite_false, h, Bool.false_and]
    rw [show (fun _ : ℕ => false) = Function.const ℕ false by rfl, PMF.map_const]
    simp
  | true =>
    simp only [factoringPairLaw, ite_true, Bool.false_eq_true, ite_false, h, Bool.true_and,
      PMF.pure_apply_self, one_mul]
    rw [uniformRange_eq_zero_mass hN.pos]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast (modulus_bounds_of_isModulus hmod).1)

private theorem factoringLaw_random_le (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (ht : tOf ell ∈ P.lengths) (F : SE.ModulusFactoringCircuit (tOf ell)) :
    (Game.succProbability (factoringLaw P tOf ell F true) : ℝ) ≤
      (Game.succProbability (factoringLaw P tOf ell F false) : ℝ) / (Nstar (tOf ell) : ℝ) := by
  have hmul : factoringLaw P tOf ell F true true ≤
      factoringLaw P tOf ell F false true * (Nstar (tOf ell) : ℝ≥0∞)⁻¹ := by
    unfold factoringLaw
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    rintro ⟨N, g, x⟩
    change (SE.seddhSetup P tOf ell) (N, g, x) * factoringPairLaw _ F N true true ≤
      (SE.seddhSetup P tOf ell) (N, g, x) * factoringPairLaw _ F N false true *
        (Nstar (tOf ell) : ℝ≥0∞)⁻¹
    by_cases hs : (N, g, x) ∈ (SE.seddhSetup P tOf ell).support
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (factoringPairLaw_true_le F (seddhSetup_support ht hs).1
        (P.lengths_ge _ ht)) zero_le
    · rw [((SE.seddhSetup P tOf ell).apply_eq_zero_iff _).mpr hs, zero_mul, zero_mul, zero_mul]
  have hNstar : 0 < Nstar (tOf ell) := by unfold Nstar; positivity
  have hinv : (Nstar (tOf ell) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hNstar.ne')
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ((factoringLaw P tOf ell F false).apply_ne_top _) hinv) hmul
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv] using htoReal

private theorem factoringLaw_advantage (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (ht : tOf ell ∈ P.lengths) (F : SE.ModulusFactoringCircuit (tOf ell)) :
    (SE.factoringCircuitSuccess P (tOf ell) F : ℝ) * (1 - 1 / (Nstar (tOf ell) : ℝ)) ≤
      (Game.advantage (factoringLaw P tOf ell F false) (factoringLaw P tOf ell F true) : ℝ) := by
  have hreal := factoringLaw_real P tOf ell ht F
  have hrand := factoringLaw_random_le P tOf ell ht F
  rw [Game.coe_advantage, hreal]
  rw [hreal] at hrand
  calc
    _ ≤ (SE.factoringCircuitSuccess P (tOf ell) F : ℝ) -
        Game.succProbability (factoringLaw P tOf ell F true) := by
      rw [mul_sub, mul_one, mul_one_div]
      exact sub_le_sub_left hrand _
    _ ≤ _ := le_abs_self _

theorem distinguishingGame_pure (X : PMF (List Bool)) (f : List Bool → Bool) :
    distinguishingGame X (fun word => pure (f word)) = X.map f := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_pure,
    PMF.map, Function.comp_def]

/-- The table-free test rejects failed factorizations. When the factors are recovered, a
uniform random-side message passes with probability exactly `1/N`. -/
theorem seddh_factoring_advantage (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ)
    (ht : tOf ell ∈ P.lengths) (F : SE.ModulusFactoringCircuit (tOf ell)) :
    (SE.factoringCircuitSuccess P (tOf ell) F : ℝ) * (1 - 1 / (Nstar (tOf ell) : ℝ)) ≤
      (SE.wordAdvantage (SE.seddhReal P tOf ell) (SE.seddhRandom P tOf ell)
        (fun word => pure (SE.factoringChallengeTest (tOf ell) F word)) : ℝ) := by
  have hreal : (SE.seddhReal P tOf ell).map (SE.factoringChallengeTest (tOf ell) F) =
      factoringLaw P tOf ell F false := seddh_factoringLaw P tOf ell ht F false
  have hrand : (SE.seddhRandom P tOf ell).map (SE.factoringChallengeTest (tOf ell) F) =
      factoringLaw P tOf ell F true := seddh_factoringLaw P tOf ell ht F true
  rw [SE.wordAdvantage, distinguishingGame_pure, distinguishingGame_pure, hreal, hrand]
  exact factoringLaw_advantage P tOf ell ht F

/-- Independent table draws leave both probabilities of the same factoring test unchanged. -/
theorem keyCycle_factoring_advantage (P : SE.PrimeSampler) (lam : ℕ)
    (ht : SE.KeyCycleDefined P lam) (F : SE.ModulusFactoringCircuit (SE.params lam).t) :
    (SE.factoringCircuitSuccess P (SE.params lam).t F : ℝ) * (1 - 1 / ((SE.params lam).Nstar : ℝ)) ≤
      (SE.keyCycleAdvantage P lam
        (fun word => pure (SE.factoringChallengeTest (SE.params lam).t F word)) : ℝ) := by
  rw [SE.keyCycleAdvantage, SE.wordAdvantage, distinguishingGame_pure, distinguishingGame_pure,
    keyCycle_factoringLaw P lam ht F false, keyCycle_factoringLaw P lam ht F true]
  exact factoringLaw_advantage P (fun _ => (SE.params lam).t) (SE.params lam).ell ht.2 F

end LevelledHE.Lib.SECycle

end
