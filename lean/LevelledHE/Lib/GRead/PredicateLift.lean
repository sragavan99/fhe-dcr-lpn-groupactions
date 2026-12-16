module

public import LevelledHE.Lib.GRead.MultilinearEval
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace LevelledHE.Lib.GRead

open G

private def residueLinearPolynomial {b : ℕ} (predicate : ResiduePredicate b) (reduce : ℤ → ℤ) :
    MultilinearPolynomial ℤ :=
  (List.finRange b).foldl (fun sum i => sum.addTerm reduce (2 ^ i.val) (predicate.weights i)) ∅

private theorem bounded_residueLinearPolynomial {b : ℕ} (predicate : ResiduePredicate b)
    (reduce : ℤ → ℤ) : (residueLinearPolynomial predicate reduce).Bounded b 1 := by
  rw [residueLinearPolynomial]
  apply foldl_preserves (P := fun x : MultilinearPolynomial ℤ => x.Bounded b 1) _ _ _ (bounded_empty _ _)
  intro i _ _ h
  exact bounded_oneTerm h i _

private theorem eval_residueLinearPolynomial {b : ℕ} (predicate : ResiduePredicate b) (actor : ℕ) :
    (residueLinearPolynomial predicate id).eval actor =
      (List.ofFn fun i => predicate.weights i * ((P2.bitNat (actor.testBit i.val) : ℕ) : ℤ)).sum := by
  rw [residueLinearPolynomial, List.ofFn_eq_map]
  have h := foldl_add_value (List.finRange b)
    (fun (sum : MultilinearPolynomial ℤ) (i : Fin b) => sum.addTerm id (2 ^ i.val) (predicate.weights i))
    (fun p => p.eval actor)
    (fun i => predicate.weights i * ((P2.bitNat (actor.testBit i.val) : ℕ) : ℤ)) ∅
  rw [← zero_add (a := (List.map _ _).sum), ← eval_empty (R := ℤ) actor]
  apply h
  intro i _ sum
  rw [eval_addOneTerm]
  cases actor.testBit i.val <;> simp [P2.bitNat]

theorem bounded_fermatLift {b : ℕ} (predicate : ResiduePredicate b) (reduce : ℤ → ℤ) :
    (predicate.fermatLift reduce).Bounded b (predicate.prime - 1) := by
  unfold ResiduePredicate.fermatLift
  apply foldl_preserves (P := fun x : MultilinearPolynomial ℤ => x.Bounded b (predicate.prime - 1))
    _ _ _ (bounded_empty _ _)
  intro y _ p hp
  dsimp only
  split
  · apply bounded_add (bounded_addConstant hp 1)
    apply bounded_mapCoefficients
    simpa only [mul_one, residueLinearPolynomial] using bounded_powers
      (bounded_addConstant (bounded_residueLinearPolynomial predicate reduce) (- (y.val : ℤ))) le_rfl
  · exact hp

private def intNegHom : ℤ →+ ℤ := AddMonoidHom.mk' Neg.neg neg_add

private def intMulHom (a : ℤ) : ℤ →+ ℤ := AddMonoidHom.mk' (a * ·) (mul_add a)

private theorem eval_map_neg (p : MultilinearPolynomial ℤ) (actor : ℕ) :
    (p.mapCoefficients Neg.neg).eval actor = -p.eval actor :=
  eval_mapCoefficients intNegHom p actor

private theorem eval_map_mul (p : MultilinearPolynomial ℤ) (actor : ℕ) (a : ℤ) :
    (p.mapCoefficients (a * ·)).eval actor = a * p.eval actor :=
  eval_mapCoefficients (intMulHom a) p actor

private theorem eval_fermatLift {b : ℕ} (predicate : ResiduePredicate b) (actor : ℕ) :
    let s := (List.ofFn fun i => predicate.weights i * ((P2.bitNat (actor.testBit i.val) : ℕ) : ℤ)).sum
    (predicate.fermatLift id).eval actor =
      ∑ y : Fin predicate.prime, if predicate.test y then 1 - (s - y.val) ^ (predicate.prime - 1) else 0 := by
  let s := (List.ofFn fun i => predicate.weights i * ((P2.bitNat (actor.testBit i.val) : ℕ) : ℤ)).sum
  let term : Fin predicate.prime → ℤ :=
    fun y => if predicate.test y then 1 - (s - y.val) ^ (predicate.prime - 1) else 0
  change (predicate.fermatLift id).eval actor = ∑ y, term y
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  unfold ResiduePredicate.fermatLift
  have h := foldl_add_value (List.finRange predicate.prime)
    (fun (sum : MultilinearPolynomial ℤ) y =>
      if predicate.test y then
        let shifted := (residueLinearPolynomial predicate id).addTerm id 0 (-(y.val : ℤ))
        let power := (shifted.powers id (predicate.prime - 1))[predicate.prime - 1]?.getD ∅
        (sum.addTerm id 0 1).add id (power.mapCoefficients (fun a => -a))
      else sum) (fun p => p.eval actor) term ∅
  rw [← zero_add (a := (List.map term _).sum), ← eval_empty (R := ℤ) actor]
  apply h
  intro y _ acc
  unfold term
  split
  · rw [eval_add, eval_addConstant]
    change acc.eval actor + 1 + _ = _
    rw [eval_map_neg]
    rw [eval_powers _ _ le_rfl, eval_addConstant, eval_residueLinearPolynomial]
    change acc.eval actor + 1 + - (s + -(y.val : ℤ)) ^ (predicate.prime - 1) =
      acc.eval actor + (1 - (s - y.val) ^ (predicate.prime - 1))
    rw [sub_eq_add_neg (s : ℤ), sub_eq_add_neg (1 : ℤ), add_assoc]
  · simp

theorem fermatLift_modEq {b : ℕ} (predicate : ResiduePredicate b) (hp : predicate.prime.Prime)
    (actor : ℕ) :
    (predicate.fermatLift id).eval actor ≡ (P2.bitNat (predicate.eval actor) : ℤ)
      [ZMOD (predicate.prime : ℤ)] := by
  let _ : Fact predicate.prime.Prime := ⟨hp⟩
  let s := (List.ofFn fun i => predicate.weights i * ((P2.bitNat (actor.testBit i.val) : ℕ) : ℤ)).sum
  have hpz : (0 : ℤ) < predicate.prime := by exact_mod_cast hp.pos
  have hr : res s predicate.prime < predicate.prime := by
    change (s % (predicate.prime : ℤ)).toNat < predicate.prime
    have he := Int.emod_nonneg s (by omega : (predicate.prime : ℤ) ≠ 0)
    exact_mod_cast (Int.toNat_of_nonneg he ▸ Int.emod_lt_of_pos s hpz)
  let r : Fin predicate.prime := ⟨res s predicate.prime, hr⟩
  have hs : (s : ZMod predicate.prime) = (r.val : ZMod predicate.prime) := by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg s (by omega : (predicate.prime : ℤ) ≠ 0))
    have hr' : (r.val : ℤ) = s % (predicate.prime : ℤ) := he
    rw [← Int.cast_natCast, hr', ZMod.intCast_mod]
  have hev : predicate.eval actor = predicate.test r := by
    unfold ResiduePredicate.eval
    exact dite_eq_left hr
  rw [← ZMod.intCast_eq_intCast_iff, eval_fermatLift]
  change ((∑ y : Fin predicate.prime, if predicate.test y then
      1 - (s - y.val) ^ (predicate.prime - 1) else 0 : ℤ) : ZMod predicate.prime) =
    ((P2.bitNat (predicate.eval actor) : ℤ) : ZMod predicate.prime)
  push_cast
  rw [hev]
  have hval (y : Fin predicate.prime) :
      (1 : ZMod predicate.prime) - ((s : ZMod predicate.prime) - (y.val : ZMod predicate.prime)) ^
        (predicate.prime - 1) = if r = y then 1 else 0 := by
    by_cases h : r = y
    · subst y
      have hp' : predicate.prime - 1 ≠ 0 := by have := hp.two_le; omega
      simp [hs, hp']
    · have hne : ((s : ZMod predicate.prime) - (y.val : ZMod predicate.prime)) ≠ 0 := by
        rw [sub_ne_zero, hs]
        intro he
        have hm := (ZMod.natCast_eq_natCast_iff' r.val y.val predicate.prime).mp he
        rw [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt y.isLt] at hm
        exact h (Fin.ext hm)
      simp [h, ZMod.pow_card_sub_one_eq_one hne]
  simp_rw [hval]
  have hterm (y : Fin predicate.prime) :
      (if predicate.test y then (if r = y then 1 else 0) else 0 : ZMod predicate.prime) =
        if y = r then (P2.bitNat (predicate.test r) : ZMod predicate.prime) else 0 := by
    by_cases h : y = r
    · subst y
      cases predicate.test r <;> simp [P2.bitNat]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_ite_eq']
  simp

theorem bounded_amplify {b d κ : ℕ} {V : MultilinearPolynomial ℤ} {reduce : ℤ → ℤ}
    (hV : V.Bounded b d) : (amplifyPredicate κ reduce V).Bounded b ((2 * κ - 1) * d) := by
  let e := 2 * κ - 1
  have hVc : ((V.mapCoefficients (fun a => reduce (-a))).addTerm reduce 0 1).Bounded b d :=
    bounded_addConstant (bounded_mapCoefficients hV) _
  unfold amplifyPredicate
  apply foldl_preserves (P := fun p : MultilinearPolynomial ℤ => p.Bounded b (e * d))
    _ _ _ (bounded_empty _ _)
  intro t ht _ hp
  dsimp only
  obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp ht
  have ht' : t ≤ 2 * κ - 1 := by omega
  apply bounded_add hp
  apply bounded_mapCoefficients
  have hm := bounded_mul (reduce := reduce) (bounded_powers (reduce := reduce) hV ht')
    (bounded_powers (reduce := reduce) hVc (Nat.sub_le e t))
  rw [← add_mul, Nat.add_sub_of_le ht'] at hm
  exact hm

private theorem eval_amplify (κ : ℕ) (V : MultilinearPolynomial ℤ) (actor : ℕ) :
    let e := 2 * κ - 1
    let z := V.eval actor
    (amplifyPredicate κ id V).eval actor =
      ((List.range' κ (e + 1 - κ)).map
        fun t => (e.choose t : ℤ) * z ^ t * (1 - z) ^ (e - t)).sum := by
  let e := 2 * κ - 1
  let z := V.eval actor
  let Vc := (V.mapCoefficients (fun a => -a)).addTerm id 0 1
  have hVc : Vc.eval actor = 1 - z := by
    unfold Vc
    rw [eval_addConstant, eval_map_neg]
    change -z + 1 = 1 - z
    ring
  let term := fun t => (e.choose t : ℤ) * z ^ t * (1 - z) ^ (e - t)
  change (amplifyPredicate κ id V).eval actor = ((List.range' κ (e + 1 - κ)).map term).sum
  unfold amplifyPredicate
  have h := foldl_add_value (List.range' κ (e + 1 - κ))
    (fun (sum : MultilinearPolynomial ℤ) t =>
      let left := (V.powers id e)[t]?.getD ∅
      let right := (Vc.powers id e)[e - t]?.getD ∅
      let term := left.mul id right
      sum.add id (term.mapCoefficients fun coefficient => (e.choose t : ℤ) * coefficient))
    (fun p => p.eval actor) term ∅
  rw [← zero_add (a := (List.map term _).sum), ← eval_empty (R := ℤ) actor]
  apply h
  intro t ht sum
  dsimp only
  obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp ht
  have ht' : t ≤ e := by omega
  rw [eval_add, eval_map_mul]
  change sum.eval actor + (e.choose t : ℤ) * _ = _
  rw [eval_mul, eval_powers _ _ ht', eval_powers _ _ (Nat.sub_le e t), hVc]
  simp only [term, mul_assoc, z]

theorem amplify_modEq (κ : ℕ) (hκ : 1 ≤ κ) (modulus : ℤ)
    (V : MultilinearPolynomial ℤ) (actor : ℕ) (bit : Bool)
    (hz : V.eval actor ≡ (P2.bitNat bit : ℤ) [ZMOD modulus]) :
    (amplifyPredicate κ id V).eval actor ≡ (P2.bitNat bit : ℤ) [ZMOD modulus ^ κ] := by
  rw [eval_amplify]
  let e := 2 * κ - 1
  let z := V.eval actor
  let term := fun t => (e.choose t : ℤ) * z ^ t * (1 - z) ^ (e - t)
  let high := ((List.range' κ (e + 1 - κ)).map term).sum
  change high ≡ (P2.bitNat bit : ℤ) [ZMOD modulus ^ κ]
  cases bit with
  | false =>
    have hd : modulus ∣ z := by
      simpa [P2.bitNat, z] using hz.symm.dvd
    suffices h : modulus ^ κ ∣ high by simpa [Int.modEq_iff_dvd, P2.bitNat]
    apply List.dvd_sum
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hm : modulus ^ κ ∣ z ^ i :=
      pow_dvd_pow_of_dvd_of_le hd (List.mem_range'_1.mp hi).1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _
  | true =>
    have hd : modulus ∣ 1 - z := by simpa [P2.bitNat, z] using hz.dvd
    let low := ((List.range κ).map term).sum
    have hl : modulus ^ κ ∣ low := by
      apply List.dvd_sum
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      have hi' := List.mem_range.mp hi
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le hd (by dsimp [e]; omega)) _
    have hsum : low + high = 1 := by
      have hr : List.range κ ++ List.range' κ (e + 1 - κ) = List.range (e + 1) := by
        simp only [List.range_eq_range']
        rw [show (List.range' 0 κ ++ List.range' κ (e + 1 - κ)) = List.range' 0 (κ + (e + 1 - κ)) by
          simpa only [Nat.zero_add] using (List.range'_append_1 (s := 0) (m := κ) (n := e + 1 - κ))]
        simp only [Nat.add_sub_of_le (show κ ≤ e + 1 by dsimp [e]; omega)]
      dsimp only [low, high]
      rw [← List.sum_append, ← List.map_append, hr, ← List.sum_toFinset _ List.nodup_range]
      have hfin : (List.range (e + 1)).toFinset = Finset.range (e + 1) := by ext; simp
      rw [hfin]
      calc
        ∑ i ∈ Finset.range (e + 1), term i =
            ∑ i ∈ Finset.range (e + 1), z ^ i * (1 - z) ^ (e - i) * (e.choose i : ℤ) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [term]
          ring
        _ = (z + (1 - z)) ^ e := (add_pow z (1 - z) e).symm
        _ = 1 := by rw [show z + (1 - z) = 1 by ring, one_pow]
    have he : 1 - high = low := by omega
    simpa [Int.modEq_iff_dvd, P2.bitNat, he] using hl

end LevelledHE.Lib.GRead

end
