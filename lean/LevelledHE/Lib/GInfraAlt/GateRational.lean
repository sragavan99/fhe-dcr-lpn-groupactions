module

public import LevelledHE.Lib.GInfraAlt.GateAmplify
import LevelledHE.Lib.GRead.PredicateLift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Data.Rat.Lemmas

/-! # Rounded rational predicate products and coefficient reduction -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev RatSparse := Sparse ℚ

abbrev encRatSparse := encSparse encRat

/-- Coefficients are fractional representatives with denominators dividing a common denominator. -/
def RatCoeffs (common : ℕ) (P : MultilinearPolynomial ℚ) : Prop :=
  ∀ k, 0 ≤ P.getD k 0 ∧ P.getD k 0 < 1 ∧ (P.getD k 0).den ∣ common

theorem ratCoeffs_empty (common : ℕ) : RatCoeffs common (∅ : MultilinearPolynomial ℚ) := by
  intro k
  simp

theorem RatCoeffs.of_dvd {common larger : ℕ} {P : MultilinearPolynomial ℚ}
    (h : RatCoeffs common P) (hd : common ∣ larger) : RatCoeffs larger P :=
  fun m => ⟨(h m).1, (h m).2.1, (h m).2.2.trans hd⟩

theorem ratCoeffs_encLength {p : Grid} {P : MultilinearPolynomial ℚ} {d common width : ℕ}
    (hP : P.Bounded p.b d) (hd : d ≤ p.g) (hc : 0 < common) (hcoeff : RatCoeffs common P)
    (hw : 3 * common.size + 3 ≤ width) :
    (encRatSparse P.toList).length ≤ gateStorage p width := by
  apply length_encSparse_le_gateStorage encRat p P (bounded_mono hP hd)
  intro e he
  have hb := hcoeff e.1
  rw [getD_of_mem_toList he] at hb
  obtain ⟨h0, h1, hden⟩ := hb
  have hden' : e.2.den ≤ common := Nat.le_of_dvd hc hden
  have hnum : e.2.num.natAbs ≤ e.2.den := by
    have h0' : 0 ≤ e.2.num := Rat.num_nonneg.mpr h0
    have h1' : e.2.num < (e.2.den : ℤ) := by
      have h := (Rat.lt_iff e.2 1).mp h1
      simpa using h
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg h0']
    exact h1'.le
  exact (length_encRat_le e.2 (hnum.trans hden') hden').trans (by omega)

theorem polyTime_roundDown_rat : ComputableInPolyTime roundDown encRat encIntBin := by
  have hsub : ComputableInPolyTime (fun q : ℚ => 1 / 2 - q) encRat encRat :=
    rat_sub' (.const (1 / 2)) id'
  refine (intBin_neg.comp (rat_floor' hsub)).of_enc_eq fun q => congrArg encIntBin ?_
  change ⌈q - 1 / 2⌉ = -⌊(1 / 2 : ℚ) - q⌋
  rw [← Int.ceil_neg, neg_sub]

/-- Convert a rational coefficient to its rounded numerator at the current denominator. -/
def roundedNumerator (denominator : ℕ) (q : ℚ) : ℤ :=
  modCoeff denominator (roundDown ((denominator : ℚ) * q))

private theorem polyTime_roundedNumerator :
    ComputableInPolyTime (fun a : ℕ × ℚ => roundedNumerator a.1 a.2)
      (encProd encNat encRat) encIntBin := by
  have hd := fst encNat encRat
  have hscaled := rat_mul' (rat_natCast.comp hd) (snd encNat encRat)
  exact polyTime_modCoeff.comp (hd.prod (polyTime_roundDown_rat.comp hscaled))

/-- Exact fraction with a reduced signed numerator. -/
def numeratorFraction (denominator : ℕ) (a : ℤ) : ℚ :=
  (a : ℚ) / (denominator : ℚ)

private theorem polyTime_numeratorFraction :
    ComputableInPolyTime (fun a : ℕ × ℤ => numeratorFraction a.1 a.2)
      (encProd encNat encIntBin) encRat :=
  rat_div' (rat_intCast.comp (snd encNat encIntBin)) (rat_natCast.comp (fst encNat encIntBin))

private theorem ratCoeffs_map_fraction {m : ℕ} (hm : 0 < m) {P : MultilinearPolynomial ℤ}
    (hP : ModCoeffs m P) : RatCoeffs m (P.mapCoefficients (numeratorFraction m)) := by
  intro k
  have h0 : numeratorFraction m 0 = 0 := by simp [numeratorFraction]
  rw [getD_mapCoefficients h0]
  obtain ⟨hP0, hP1⟩ := hP k
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hP0' : (0 : ℚ) ≤ (P.getD k 0 : ℤ) := by exact_mod_cast hP0
  have hP1' : ((P.getD k 0 : ℤ) : ℚ) < m := by exact_mod_cast hP1
  refine ⟨div_nonneg hP0' hm'.le, (div_lt_one hm').mpr hP1', ?_⟩
  exact_mod_cast (show ((numeratorFraction m (P.getD k 0)).den : ℤ) ∣ (m : ℤ) by
    simpa only [numeratorFraction, Rat.divInt_eq_div, Rat.intCast_natCast] using
      Rat.den_dvd (P.getD k 0) (m : ℤ))

/-- The raw weights and the Boolean residue table. -/
abbrev RawResiduePredicate := List ℤ × List Bool

abbrev encRawResiduePredicate : RawResiduePredicate ↪ List Bool :=
  encProd (encList encIntBin) encBits

/-- The machine predicate as a list of weights and a list of test bits. -/
def residuePredicateWord {b : ℕ} (pred : ResiduePredicate b) : RawResiduePredicate :=
  (List.ofFn pred.weights, List.ofFn pred.test)

/-- One rounded predicate product with numerator reduction modulo `prime ^ kappa`. -/
def sparseMultiplyPredicate (cap kappa : ℕ) (pred : RawResiduePredicate)
    (P : RatSparse) : RatSparse :=
  let denominator := pred.2.length ^ kappa
  let rounded := sparseMap (roundedNumerator denominator) P
  let fermat := sparseFermat denominator cap pred.1 pred.2
  let lift := sparseAmplify denominator cap kappa fermat
  sparseMap (numeratorFraction denominator) (sparseModMul denominator cap rounded lift)

theorem polyTime_sparseMultiplyPredicate :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × RawResiduePredicate × RatSparse =>
      sparseMultiplyPredicate a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encUnary encUnary) (encProd encRawResiduePredicate encRatSparse))
      encRatSparse := by
  have hl := fst (encProd encUnary encUnary) (encProd encRawResiduePredicate encRatSparse)
  have hr := snd (encProd encUnary encUnary) (encProd encRawResiduePredicate encRatSparse)
  have hprime := unary_to_binary.comp (length_bits.comp hr.fst'.snd')
  have hden := binary_pow' hprime hl.snd'
  have hmcap := hden.prod hl.fst'
  have hround := (polyTime_sparseMap encNat encRat encIntBin roundedNumerator
    polyTime_roundedNumerator intBin_isZero).comp (hden.prod hr.snd')
  have hfermat := polyTime_sparseFermat.comp (hmcap.prod hr.fst')
  have hlift := polyTime_sparseAmplify.comp (hmcap.prod (hl.snd'.prod hfermat))
  have hmul := polyTime_sparseModMul.comp (hmcap.prod (hround.prod hlift))
  exact (polyTime_sparseMap encNat encIntBin encRat numeratorFraction polyTime_numeratorFraction
    rat_isZero).comp (hden.prod hmul)

theorem sparseMultiplyPredicate_spec {p : Grid} (pred : ResiduePredicate p.b)
    {cap kappa d width : ℕ} (hprime : 2 ≤ pred.prime) (hk : 1 ≤ kappa)
    (hw : (pred.prime ^ kappa).size + 1 ≤ width)
    (hcap : gateStorage p width ≤ cap) {P : MultilinearPolynomial ℚ}
    (hP : P.Bounded p.b d) (hd : d + (2 * kappa - 1) * (pred.prime - 1) ≤ p.g) :
    let result := multiplyPredicateWith pred kappa (modCoeff (pred.prime ^ kappa)) P
    sparseMultiplyPredicate cap kappa (residuePredicateWord pred) P.toList = result.toList ∧
      result.Bounded p.b (d + (2 * kappa - 1) * (pred.prime - 1)) ∧
      RatCoeffs (pred.prime ^ kappa) result := by
  let m := pred.prime ^ kappa
  have hm : 0 < m := Nat.pow_pos (by omega)
  let round := P.mapCoefficients (roundedNumerator m)
  let V := pred.fermatLift (modCoeff m)
  let lift := amplifyPredicate kappa (modCoeff m) V
  let product := round.mul (modCoeff m) lift
  have hvdeg : pred.prime - 1 ≤ (2 * kappa - 1) * (pred.prime - 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (pred.prime - 1) (show 1 ≤ 2 * kappa - 1 by omega)
  have had : (2 * kappa - 1) * (pred.prime - 1) ≤ p.g := (Nat.le_add_left _ _).trans hd
  have hV := bounded_fermatLift pred (modCoeff m)
  have hlift := bounded_amplify (κ := kappa) (reduce := modCoeff m) hV
  have hround := bounded_mapCoefficients (f := roundedNumerator m) hP
  have hproduct := bounded_mul (reduce := modCoeff m) hround hlift
  have hfinal : multiplyPredicateWith pred kappa (modCoeff m) P =
      product.mapCoefficients (numeratorFraction m) := rfl
  refine ⟨?_, hfinal.symm ▸ bounded_mapCoefficients hproduct,
    hfinal.symm ▸ ratCoeffs_map_fraction hm (modCoeffs_mul hm round lift)⟩
  rw [hfinal]
  simp only [sparseMultiplyPredicate, residuePredicateWord, List.length_ofFn]
  change sparseMap (numeratorFraction m) (sparseModMul m cap (sparseMap (roundedNumerator m)
    P.toList) (sparseAmplify m cap kappa (sparseFermat m cap (List.ofFn pred.weights)
      (List.ofFn pred.test)))) = _
  rw [(sparseFermat_spec pred hm hprime (hvdeg.trans had) hw hcap).1,
    (sparseAmplify_spec hm hw hcap hV had).1, sparseMap_toList,
    sparseModMul_toList hm hcap hw hround hlift hd, sparseMap_toList]

/-- Reduce a rational coefficient to its fractional part. -/
def fractionalCoeff (q : ℚ) : ℚ := q - (⌊q⌋ : ℤ)

theorem polyTime_fractionalCoeff :
    ComputableInPolyTime fractionalCoeff encRat encRat :=
  rat_sub' id' (rat_intCast.comp rat_floor)

theorem ratCoeffs_addTerm (common : ℕ) {P : MultilinearPolynomial ℚ}
    (hP : RatCoeffs common P) (m : ℕ) {a : ℚ} (ha : a.den ∣ common) :
    RatCoeffs common (P.addTerm fractionalCoeff m a) := by
  intro k
  rw [getD_addTerm]
  by_cases hk : m = k
  · subst k
    rw [ite_eq_left rfl]
    refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    unfold fractionalCoeff
    rw [Rat.sub_intCast_den]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hP m).2.2 ha)
  · rw [ite_eq_right hk]
    exact hP k

theorem ratCoeffs_add (common : ℕ) {P Q : MultilinearPolynomial ℚ}
    (hP : RatCoeffs common P) (hQ : RatCoeffs common Q) :
    RatCoeffs common (P.add fractionalCoeff Q) := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  exact foldl_preserves _ _ _ hP (fun e he T hT =>
    ratCoeffs_addTerm common hT _ ((getD_of_mem_toList he).symm ▸ (hQ e.1).2.2))

/-- Add two rational polynomials while reducing coefficients into `[0, 1)`. -/
def sparseFractionalAdd (cap : ℕ) (P Q : RatSparse) : RatSparse :=
  sparseAccumulate encRat cap fractionalCoeff P Q

theorem polyTime_sparseFractionalAdd :
    ComputableInPolyTime (fun x : ℕ × RatSparse × RatSparse => sparseFractionalAdd x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encRatSparse encRatSparse)) encRatSparse := by
  have ht := snd encUnary (encProd encRatSparse encRatSparse)
  have hc := fst encUnary (encProd encRatSparse encRatSparse)
  exact (polyTime_sparseAccumulate encRat encBool (fun _ => fractionalCoeff)
    rat_isZero rat_add (polyTime_fractionalCoeff.comp (snd encBool encRat))).comp
    (((const false).prod hc).prod ht)

theorem sparseFractionalAdd_toList {p : Grid} {cap d common width : ℕ}
    (hc : 0 < common) (hw : 3 * common.size + 3 ≤ width) (hcap : gateStorage p width ≤ cap)
    {P Q : MultilinearPolynomial ℚ} (hP : P.Bounded p.b d) (hQ : Q.Bounded p.b d)
    (hd : d ≤ p.g) (hpc : RatCoeffs common P) (hqc : RatCoeffs common Q) :
    sparseFractionalAdd cap P.toList Q.toList = (P.add fractionalCoeff Q).toList := by
  rw [sparseFractionalAdd, MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  refine sparseAccumulate_toList _ _ _ _ _ (fun T => T.Bounded p.b d ∧ RatCoeffs common T)
    ⟨hP, hpc⟩ (fun T h => (ratCoeffs_encLength h.1 hd hc h.2 hw).trans hcap) ?_
  intro e he T hT
  obtain ⟨hmask, hdeg⟩ := bounded_iff.mp hQ _ (mem_of_toList he)
  exact ⟨bounded_addTerm hT.1 hmask hdeg,
    ratCoeffs_addTerm common hT.2 _ ((getD_of_mem_toList he).symm ▸ (hqc e.1).2.2)⟩

end LevelledHE.Lib.GInfraAlt
end
