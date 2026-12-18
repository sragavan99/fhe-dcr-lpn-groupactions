module

public import LevelledHE.Defs.SE.Gates
public import LevelledHE.Lib.SEPairs.Algebra
public import LevelledHE.Lib.SEPairs.DecryptionPolynomial

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open MvPolynomial
open scoped BigOperators

variable {π : SE.TransitionParams}

private noncomputable def decRat (pub : SE.TransitionPublic π) (c : SE.Pair) (u : SE.DecCoins π) :
    MvPolynomial (SE.Var π) ℚ :=
  map (Int.castRingHom ℚ) (SE.decPoly pub c u)

private theorem eval_decRat (pub : SE.TransitionPublic π) (c : SE.Pair) (u : SE.DecCoins π)
    (z : SE.Var π → Bool) :
    boolEval z (decRat pub c u) = (SE.decPolyValue pub c u z : ℚ) := by
  rw [← eval_se_decPoly]
  change eval (fun i => if z i then (1 : ℚ) else 0) (map (Int.castRingHom ℚ) (SE.decPoly pub c u)) =
    (Int.castRingHom ℚ) (eval (fun i => if z i then (1 : ℤ) else 0) (SE.decPoly pub c u))
  rw [eval_map, eval₂_comp]
  refine congrArg (fun f => eval₂ (Int.castRingHom ℚ) f (SE.decPoly pub c u)) ?_
  funext i
  cases hz : z i <;> simp [hz]

private noncomputable def slotPoly (pub : SE.TransitionPublic π) (u : SE.SlotCoins π) :
    SE.SlotGate → MvPolynomial (SE.Var π) ℚ
  | .nand c c' => C (1 / 2) - C (2 / (pub.N : ℚ) ^ 4) * (decRat pub c (u 0) * decRat pub c' (u 1))
  | .id c => C (((pub.N : ℚ) ^ 2)⁻¹) * decRat pub c (u 0)
  | .const b => C (if b then 1 / 2 else 0)

private theorem eval_slotPoly (pub : SE.TransitionPublic π) (u : SE.SlotCoins π)
    (g : SE.SlotGate) (z : SE.Var π → Bool) : boolEval z (slotPoly pub u g) = SE.slotPsi pub u g z := by
  cases g with
  | nand c c' =>
    simp only [slotPoly, SE.slotPsi, boolEval, map_sub, map_mul, eval_C]
    change 1 / 2 - (2 / (pub.N : ℚ) ^ 4) *
      (boolEval z (decRat pub c (u 0)) * boolEval z (decRat pub c' (u 1))) = _
    rw [eval_decRat, eval_decRat]
    ring
  | id c =>
    simp only [slotPoly, SE.slotPsi, boolEval, map_mul, eval_C]
    change ((pub.N : ℚ) ^ 2)⁻¹ * boolEval z (decRat pub c (u 0)) = _
    rw [eval_decRat, div_eq_mul_inv, mul_comm]
  | const b => simp only [slotPoly, SE.slotPsi, boolEval, eval_C]

private theorem degree_slotPoly (hd : (∑ r ∈ π.R, 2 * π.W r) = π.d / 2)
    (pub : SE.TransitionPublic π) (u : SE.SlotCoins π) (g : SE.SlotGate) :
    (slotPoly pub u g).totalDegree ≤ π.d := by
  have hdec (c : SE.Pair) (coins : SE.DecCoins π) : (decRat pub c coins).totalDegree ≤ π.d / 2 := by
    rw [← hd]
    have hsub : (decRat pub c coins).support ⊆ (SE.decPoly pub c coins).support :=
      support_map_subset (Int.castRingHom ℚ) (SE.decPoly pub c coins)
    have hdeg : (decRat pub c coins).totalDegree ≤ (SE.decPoly pub c coins).totalDegree :=
      Finset.sup_mono hsub
    exact hdeg.trans (totalDegree_decPoly_le pub c coins)
  have hscale (a : ℚ) (f : MvPolynomial (SE.Var π) ℚ) : (C a * f).totalDegree ≤ f.totalDegree :=
    (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add])
  cases g with
  | nand c c' =>
    dsimp [slotPoly]
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_C, zero_max]
    exact (hscale _ _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add (hdec c (u 0)) (hdec c' (u 1))).trans (by omega)))
  | id c => exact (hscale _ _).trans ((hdec c (u 0)).trans (by omega))
  | const b => simp [slotPoly]

/-- The degree bound for the rational slot polynomial allows the dictionary evaluation to be
used at every Boolean point, adapting Part I's `Lib.Transition.slotPsi_eq_sum`. -/
theorem slotPsi_eq_dictionaryValue
    (hd : (∑ r ∈ π.R, 2 * π.W r) = π.d / 2)
    (pub : SE.TransitionPublic π) (u : SE.SlotCoins π) (g : SE.SlotGate) (z : SE.Var π → Bool) :
    SE.slotPsi pub u g z = SE.dictionaryValue (π := π) (SE.slotPsi pub u g) z := by
  apply eq_dictionaryValue
  have he : SE.slotPsi pub u g = fun z => boolEval z (slotPoly pub u g) :=
    funext (fun z => (eval_slotPoly pub u g z).symm)
  rw [he]
  exact (totalDegree_multilinearOf_eval_le _).trans (degree_slotPoly hd pub u g)

private theorem prod_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (g : G) (a : ι → ℤ) :
    ∏ i ∈ s, g ^ a i = g ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The weighted pair product has the sum of its plaintexts reduced modulo the common
modulus. This uses the pair core law in place of Part I's Paillier plaintext law in
`Lib.Slots.slotOutput_plaintext`. -/
theorem evalMonomials_plaintext {k : SE.TransitionKey π} (hk : k.Valid)
    (a : Finset (SE.Var π) → ℤ) :
    SE.IsPairPlaintext k.pub.N k.dst (SE.evalMonomials k.pub a)
      (res (∑ I ∈ SE.dictionary π, a I * SE.monomialValue k.src I) k.pub.N) := by
  classical
  let N := k.pub.N
  let s := SE.dictionary π
  let : NeZero N := ⟨(keyModulus_pos hk.modulus).ne'⟩
  let U := (ZMod (N ^ 2))ˣ
  have hrow (I : Finset (SE.Var π)) : ∃ u v : U,
      I ∈ s → k.pub.monomials I = encodeUnits u v := by
    by_cases hI : I ∈ s
    · obtain ⟨u, v, huv⟩ := exists_encodeUnits (hk.monomial_plaintext I hI).1
      exact ⟨u, v, fun _ => huv⟩
    · exact ⟨1, 1, fun h => (hI h).elim⟩
  choose u v huv using hrow
  let e (I : Finset (SE.Var π)) := res (a I) N
  have henc : SE.evalMonomials k.pub a =
      encodeUnits (∏ I ∈ s, u I ^ e I) (∏ I ∈ s, v I ^ e I) := by
    unfold SE.evalMonomials encodeUnits
    apply Prod.ext
    · change (∏ I ∈ s, (↑(k.pub.monomials I).1 : ZMod (N ^ 2)) ^ e I).val =
        (↑(∏ I ∈ s, u I ^ e I) : ZMod (N ^ 2)).val
      congr 1
      change _ = (Units.coeHom (ZMod (N ^ 2))) (∏ I ∈ s, u I ^ e I)
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro I hI
      rw [huv I hI]
      simp [encodeUnits, map_pow, Units.coeHom_apply]
    · change (∏ I ∈ s, (↑(k.pub.monomials I).2 : ZMod (N ^ 2)) ^ e I).val =
        (↑(∏ I ∈ s, v I ^ e I) : ZMod (N ^ 2)).val
      congr 1
      change _ = (Units.coeHom (ZMod (N ^ 2))) (∏ I ∈ s, v I ^ e I)
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro I hI
      rw [huv I hI]
      simp [encodeUnits, map_pow, Units.coeHom_apply]
  rw [henc]
  refine ⟨encodeUnits_valid _ _, res_lt_modulus _, ?_⟩
  rw [encodeUnits_core]
  change _ = (↑(messageUnit N ^ res (∑ I ∈ s, a I * SE.monomialValue k.src I) N) : ZMod (N ^ 2))
  apply congrArg (fun w : U => (w : ZMod (N ^ 2)))
  rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hpow (I : Finset (SE.Var π)) (hI : I ∈ s) : v I ^ e I * (u I ^ e I)⁻¹ ^ k.dst =
      messageUnit N ^ (a I * (SE.monomialValue k.src I : ℤ)) := by
    have hm := (hk.monomial_plaintext I hI).2.2
    rw [huv I hI, encodeUnits_core] at hm
    have hm' : v I * (u I)⁻¹ ^ k.dst = messageUnit N ^ SE.monomialValue k.src I :=
      Units.ext hm
    rw [← inv_pow, ← pow_mul, mul_comm (e I), pow_mul, ← mul_pow, hm', ← pow_mul,
      ← zpow_natCast, Nat.cast_mul, mul_comm, messageUnit_zpow]
    dsimp only [e]
    rw [res_mul_reduce, ← messageUnit_zpow]
  rw [Finset.prod_congr rfl hpow, prod_zpow_sum, messageUnit_zpow]

end LevelledHE.Lib.SEPairs

end
