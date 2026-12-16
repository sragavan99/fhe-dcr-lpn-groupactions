module

public import LevelledHE.Lib.GInfraAlt.GateDictionary
public import LevelledHE.Lib.GInfraAlt.GateExpansion
import LevelledHE.Lib.GRead.PrimeGrid

/-! # Dictionary-ordered rational coefficients from the Boolean gate monomials -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A uniform common denominator for the intermediate rational coefficients. -/
def gateCommon (p : Grid) : ℕ := 2 * p.Q ^ p.kappa (p.c * p.U)

/-- A bit width accommodating every reduced integer and rational coefficient. -/
def gateCoeffWidth (p : Grid) : ℕ := 3 * (gateCommon p).size + 3

theorem gateCommon_pos (p : Grid) : 0 < gateCommon p :=
  Nat.mul_pos (by decide) (Nat.pow_pos p.Q_pos)

private theorem degree_mono (p : Grid) : Monotone p.degree :=
  monotone_nat_of_le_succ (fun i => by rw [Grid.degree]; exact Nat.le_add_right _ _)

theorem gateKappa_mono (p : Grid) : Monotone p.kappa := by
  intro i j hij
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ (degree_mono p (Nat.sub_le_sub_right hij 1))

private theorem primePow_dvd_common (p : Grid) (k : Fin p.r) {i : ℕ}
    (hi : i ≤ p.c * p.U) : p.prime k ^ p.kappa i ∣ gateCommon p := by
  exact ((pow_dvd_pow_of_dvd (grid_prime_dvd_Q p k) _).trans
    (pow_dvd_pow _ (gateKappa_mono p hi))).trans (dvd_mul_left _ _)

/-- The precision schedule, beginning with `κ₁` and ending with `κ_(cU)`. -/
def gateKappas (p : Grid) : List ℕ :=
  (List.range (p.c * p.U)).map fun i => p.kappa (i + 1)

/-- The selected predicate of a formal gate variable. -/
def variablePredicate (p : Grid) (left right : Fin p.c → Lane p) (v : GateVariable p) :
    ResiduePredicate p.b :=
  (gateLaneAt left right v.1).predicate v.2.1 v.2.2

/-- Numeric tables corresponding to the predicates of one formal monomial. -/
def monomialPredicateWords (p : Grid) (left right : Fin p.c → Lane p)
    (term : List (GateVariable p)) : List RawResiduePredicate :=
  term.map (residuePredicateWord ∘ variablePredicate p left right)

/-- Multiply the predicates of one monomial in their given order, starting at one half. -/
def sparseLiftMonomial (cap : ℕ) (kappas : List ℕ)
    (monomial : List RawResiduePredicate) : RatSparse :=
  (kappas.zip monomial).foldl (fun P entry =>
    capUpdate encRatSparse cap P (sparseMultiplyPredicate cap entry.1 entry.2 P))
    [(0, 1 / 2)]

theorem polyTime_sparseLiftMonomial :
    ComputableInPolyTime (fun a : (ℕ × List ℕ) × List RawResiduePredicate =>
      sparseLiftMonomial a.1.1 a.1.2 a.2)
      (encProd (encProd encUnary (encList encUnary)) (encList encRawResiduePredicate))
      encRatSparse := by
  let ek := encList encUnary
  let er := encList encRawResiduePredicate
  let et := encProd encUnary encRawResiduePredicate
  have hl := fst (encProd encUnary ek) er
  have hr := snd (encProd encUnary ek) er
  have hterms := (zip encUnary encRawResiduePredicate).comp (hl.snd'.prod hr)
  have hs := fst (encProd encUnary encRatSparse) et
  have ht := snd (encProd encUnary encRatSparse) et
  have hstep := (polyTime_sparseMultiplyPredicate.comp
    ((hs.fst'.prod ht.fst').prod (ht.snd'.prod hs.snd')))
  have hs' : ComputableInPolyTime
      (fun x : (ℕ × RatSparse) × (ℕ × RawResiduePredicate) =>
        sparseMultiplyPredicate x.1.1 x.2.1 x.2.2 x.1.2)
      (encProd (encProd encUnary encRatSparse) et) encRatSparse :=
    hstep.of_enc_eq fun _ => rfl
  have h := polyTime_cappedFold (step := fun cap P entry =>
    sparseMultiplyPredicate cap entry.1 entry.2 P) hl.fst' hl.fst' hterms
    (const [(0, 1 / 2)]) hs'
  exact h.of_enc_eq fun _ => rfl

private def half : MultilinearPolynomial ℚ :=
  (∅ : MultilinearPolynomial ℚ).insert 0 (1 / 2)

private theorem half_bounded (p : Grid) : half.Bounded p.b 0 := by
  apply bounded_iff.mpr
  intro m hm
  have h : m = 0 := (_root_.compare_eq_iff_eq.mp
    ((TreeMap.mem_insert.mp hm).resolve_right TreeMap.not_mem_emptyc)).symm
  subst m
  simp

private theorem half_coeffs (p : Grid) : RatCoeffs (gateCommon p) half := by
  intro m
  simp only [half, TreeMap.getD_insert]
  split
  · have hd : (1 / 2 : ℚ).den ∣ 2 := by
      exact_mod_cast (show ((1 / 2 : ℚ).den : ℤ) ∣ 2 by
        simpa only [Rat.divInt_eq_div, Int.cast_one, Int.cast_ofNat] using Rat.den_dvd 1 2)
    simp only [gateCommon]
    exact ⟨by norm_num, by norm_num, hd.trans (dvd_mul_right _ _)⟩
  · simp

private def liftStep (p : Grid) (left right : Fin p.c → Lane p)
    (acc : ℕ × MultilinearPolynomial ℚ) (v : GateVariable p) : ℕ × MultilinearPolynomial ℚ :=
  let pred := variablePredicate p left right v
  let exponent := p.kappa acc.1
  (acc.1 + 1, multiplyPredicateWith pred exponent (· % (pred.prime : ℤ) ^ exponent) acc.2)

private theorem liftStep_machine_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (v : GateVariable p) (i : ℕ) (P : MultilinearPolynomial ℚ) (hP : P.Bounded p.b (p.degree i))
    (hi : i + 1 ≤ p.c * p.U) (cap : ℕ) (hcap : gateStorage p (gateCoeffWidth p) ≤ cap) :
    let Q := (liftStep p left right (i + 1, P) v).2
    sparseMultiplyPredicate cap (p.kappa (i + 1)) (residuePredicateWord
      (variablePredicate p left right v)) P.toList = Q.toList ∧
    Q.Bounded p.b (p.degree (i + 1)) ∧ RatCoeffs (gateCommon p) Q := by
  let pred := variablePredicate p left right v
  let κ := p.kappa (i + 1)
  let m := pred.prime ^ κ
  have hκ : 1 ≤ κ := by change 1 ≤ p.E + 1 + p.degree i * p.j; omega
  have hprime : 2 ≤ pred.prime := (grid_prime p v.2.1).two_le
  have hdiv : m ∣ gateCommon p := primePow_dvd_common p v.2.1 hi
  have hsize := Nat.size_le_size (Nat.le_of_dvd (gateCommon_pos p) hdiv)
  have hw : m.size + 1 ≤ gateCoeffWidth p := by unfold gateCoeffWidth; omega
  have hd : p.degree i + (2 * κ - 1) * (pred.prime - 1) ≤ p.degree (i + 1) := by
    have hm := Nat.mul_le_mul (Nat.sub_le (2 * κ) 1)
      ((Nat.sub_le pred.prime 1).trans (grid_prime_le_lastPrime p hp v.2.1))
    change _ ≤ p.degree i + 2 * p.lastPrime * κ
    rw [show 2 * p.lastPrime * κ = (2 * κ) * p.lastPrime by ac_rfl]
    exact Nat.add_le_add_left hm _
  have hglobal : p.degree (i + 1) ≤ p.g := degree_mono p hi
  obtain ⟨he, hb, hc⟩ := sparseMultiplyPredicate_spec pred hprime hκ hw hcap hP (hd.trans hglobal)
  have hmod : modCoeff m = (· % (pred.prime : ℤ) ^ κ) := by
    funext z
    simp [modCoeff, m, Nat.cast_pow]
  rw [hmod] at he hb hc
  exact ⟨he, bounded_mono hb hd, hc.of_dvd hdiv⟩

private def liftMachineStep (cap : ℕ) (P : RatSparse) (entry : ℕ × RawResiduePredicate) :
    RatSparse :=
  capUpdate encRatSparse cap P (sparseMultiplyPredicate cap entry.1 entry.2 P)

private theorem sparseLift_fold_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (term : List (GateVariable p)) (i fuel cap : ℕ)
    (hlen : term.length ≤ fuel) (hterm : i + term.length ≤ p.c * p.U)
    (hcap : gateStorage p (gateCoeffWidth p) ≤ cap)
    (P : MultilinearPolynomial ℚ) (hP : P.Bounded p.b (p.degree i)) (hC : RatCoeffs (gateCommon p) P) :
    let steps := ((List.range' i fuel).map fun j => p.kappa (j + 1)).zip
      (monomialPredicateWords p left right term)
    let R := (term.foldl (liftStep p left right) (i + 1, P)).2
    steps.foldl (liftMachineStep cap) P.toList = R.toList ∧
      R.Bounded p.b (p.degree (i + term.length)) ∧ RatCoeffs (gateCommon p) R := by
  induction term generalizing i fuel P with
  | nil =>
    simp only [monomialPredicateWords, List.map_nil, List.zip_nil_right, List.foldl_nil, List.length_nil,
      Nat.add_zero]
    exact ⟨True.intro, hP, hC⟩
  | cons v term ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      simp only [List.length_cons] at hlen hterm
      have hhead : i + 1 ≤ p.c * p.U := by omega
      let Q := (liftStep p left right (i + 1, P) v).2
      obtain ⟨he, hQ, hCQ⟩ := liftStep_machine_spec p hp left right v i P hP hhead cap hcap
      have hQsize := ratCoeffs_encLength hQ (degree_mono p hhead) (gateCommon_pos p) hCQ
        (width := gateCoeffWidth p) le_rfl
      have hstep : liftMachineStep cap P.toList
          (p.kappa (i + 1), residuePredicateWord (variablePredicate p left right v)) = Q.toList := by
        simp only [liftMachineStep, he, capUpdate, ite_eq_left (hQsize.trans hcap), Q]
      specialize ih (i + 1) fuel (by omega) (by omega) Q hQ hCQ
      have hsucc : liftStep p left right (i + 1, P) v = ((i + 1) + 1, Q) := rfl
      simp only [List.range', List.map_cons, monomialPredicateWords,
        Function.comp_apply, List.zip_cons_cons, List.foldl_cons, hstep, List.length_cons, hsucc]
      rw [show i + (term.length + 1) = i + 1 + term.length by omega]
      exact ih

theorem sparseLiftMonomial_spec (p : Grid) (hp : 1 ≤ p.b) (left right : Fin p.c → Lane p)
    (term : List (GateVariable p)) (hlen : term.length ≤ p.c * p.U) (cap : ℕ)
    (hcap : gateStorage p (gateCoeffWidth p) ≤ cap) :
    let R := liftGateMonomial p left right term
    sparseLiftMonomial cap (gateKappas p) (monomialPredicateWords p left right term) = R.toList ∧
      R.Bounded p.b p.g ∧ RatCoeffs (gateCommon p) R := by
  have hhalf : half.toList = [(0, 1 / 2)] := by
    unfold half
    have h := TreeMap.toList_insert_perm (t := (∅ : MultilinearPolynomial ℚ))
      (k := 0) (v := (1 / 2 : ℚ))
    rw [show (∅ : MultilinearPolynomial ℚ).toList = [] from rfl, List.filter_nil,
      List.perm_singleton] at h
    exact h
  obtain ⟨he, hb, hc⟩ := sparseLift_fold_spec p hp left right term 0 (p.c * p.U) cap hlen
    (by simpa using hlen) hcap half (half_bounded p) (half_coeffs p)
  change _ = ((term.foldl (liftStep p left right) (1, half)).2).toList ∧ _ ∧ _
  refine ⟨?_, bounded_mono hb (degree_mono p (by simpa using hlen)), hc⟩
  rw [gateKappas, sparseLiftMonomial, List.range_eq_range']
  change _root_.List.foldl (liftMachineStep cap) [(0, 1 / 2)] _ = _
  rw [← hhalf]
  exact he

/-- Sum the lifted monomials, reducing each coefficient into `[0, 1)`. -/
def sparseGateSum (cap : ℕ) (kappas : List ℕ)
    (terms : List (List RawResiduePredicate)) : RatSparse :=
  terms.foldl (fun P term =>
    capUpdate encRatSparse cap P (sparseFractionalAdd cap P (sparseLiftMonomial cap kappas term))) []

theorem polyTime_sparseGateSum :
    ComputableInPolyTime (fun a : (ℕ × List ℕ) × List (List RawResiduePredicate) =>
      sparseGateSum a.1.1 a.1.2 a.2)
      (encProd (encProd encUnary (encList encUnary)) (encList (encList encRawResiduePredicate))) encRatSparse := by
  let ep := encProd encUnary (encList encUnary)
  let er := encList encRawResiduePredicate
  have hl := fst ep (encList er)
  have hr := snd ep (encList er)
  have hpar := fst (encProd ep encRatSparse) er
  have hterm := snd (encProd ep encRatSparse) er
  have hlift := polyTime_sparseLiftMonomial.comp (hpar.fst'.prod hterm)
  have hsum := polyTime_sparseFractionalAdd.comp (hpar.fst'.fst'.prod (hpar.snd'.prod hlift))
  have hsum' : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × RatSparse) × List RawResiduePredicate =>
        sparseFractionalAdd x.1.1.1 x.1.2 (sparseLiftMonomial x.1.1.1 x.1.1.2 x.2))
      (encProd (encProd ep encRatSparse) er) encRatSparse :=
    hsum.of_enc_eq fun _ => rfl
  exact polyTime_cappedFold (step := fun p sum term =>
    sparseFractionalAdd p.1 sum (sparseLiftMonomial p.1 p.2 term))
    hl hl.fst' hr (const []) hsum'

/-- Collect the coefficients of the masks in their given order. -/
def sparseGateOutput (cap : ℕ) (kappas : List ℕ) (terms : List (List RawResiduePredicate))
    (masks : List ℕ) : List ℚ :=
  let P := sparseGateSum cap kappas terms
  masks.map (sparseGet P)

theorem polyTime_sparseGateOutput :
    ComputableInPolyTime (fun a : (ℕ × List ℕ) × List (List RawResiduePredicate) × List ℕ =>
      sparseGateOutput a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encUnary (encList encUnary))
        (encProd (encList (encList encRawResiduePredicate)) (encList encNat))) (encList encRat) := by
  let ep := encProd encUnary (encList encUnary)
  let et := encList (encList encRawResiduePredicate)
  have hl := fst ep (encProd et (encList encNat))
  have hr := snd ep (encProd et (encList encNat))
  exact mapWith (polyTime_sparseGet encRat) (polyTime_sparseGateSum.comp (hl.prod hr.fst')) hr.snd'

/-- The post-expansion machine returns the exact coefficients in the public dictionary order. -/
theorem sparseGateOutput_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (cap : ℕ) (hcap : gateStorage p (gateCoeffWidth p) ≤ cap) :
    sparseGateOutput cap (gateKappas p) ((gateExpansion p F left right).map
      (monomialPredicateWords p left right)) (p.dictionaryList.map monomialMask) =
      List.ofFn (gateCoefficients p F left right) := by
  obtain ⟨_, _, _, _, hdegree, _, _⟩ := gateExpansion_algebraic p hp F left right
  let spec := fun (P : MultilinearPolynomial ℚ) term =>
    P.add fractionalCoeff (liftGateMonomial p left right term)
  have hfold := (cappedFold_represents encRatSparse cap TreeMap.toList
    (fun P term => sparseFractionalAdd cap P (sparseLiftMonomial cap (gateKappas p)
      (monomialPredicateWords p left right term))) spec (gateExpansion p F left right) ∅
    (fun P : MultilinearPolynomial ℚ => P.Bounded p.b p.g ∧ RatCoeffs (gateCommon p) P)
    ⟨bounded_empty _ _, ratCoeffs_empty _⟩
    (fun _ h => (ratCoeffs_encLength h.1 le_rfl (gateCommon_pos p) h.2 le_rfl).trans hcap)
    (fun term ht P hP => by
      obtain ⟨he, hb, hc⟩ := sparseLiftMonomial_spec p hp left right term (hdegree term ht).2 cap hcap
      exact ⟨⟨bounded_add hP.1 hb, ratCoeffs_add _ hP.2 hc⟩,
        he.symm ▸ sparseFractionalAdd_toList (gateCommon_pos p) le_rfl hcap hP.1 hb le_rfl hP.2 hc⟩)).1
  change _ = List.ofFn (fun i => (gatePolynomial p F left right).getD
    (monomialMask (p.dictionaryList.get i)) 0)
  have hs : sparseGateSum cap (gateKappas p) ((gateExpansion p F left right).map
      (monomialPredicateWords p left right)) = (gatePolynomial p F left right).toList := by
    rw [sparseGateSum, List.foldl_map]
    exact hfold
  rw [sparseGateOutput, hs, List.map_map]
  have he : List.ofFn (fun i => (gatePolynomial p F left right).getD
      (monomialMask (p.dictionaryList.get i)) 0) =
      p.dictionaryList.map (fun I => (gatePolynomial p F left right).getD (monomialMask I) 0) := by
    change List.ofFn ((fun I => (gatePolynomial p F left right).getD (monomialMask I) 0) ∘
      p.dictionaryList.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he]
  simp only [Function.comp_def, sparseGet_toList]

end LevelledHE.Lib.GInfraAlt
end
