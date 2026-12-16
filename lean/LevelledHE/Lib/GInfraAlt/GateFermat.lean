module

public import LevelledHE.Lib.GInfraAlt.GateModArithmetic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.OfFn

/-! # Machine realization of the reduced Fermat polynomial -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Transport a fold through a state representation when every reached state fits the cap. -/
theorem cappedFold_represents {A S T : Type} (enc : S ↪ List Bool) (cap : ℕ)
    (encode : T → S) (step : S → A → S) (spec : T → A → T) (items : List A) (init : T)
    (inv : T → Prop) (hi : inv init)
    (hs : ∀ t, inv t → (enc (encode t)).length ≤ cap)
    (he : ∀ a ∈ items, ∀ t, inv t → inv (spec t a) ∧ step (encode t) a = encode (spec t a)) :
    (items.foldl (fun s a => capUpdate enc cap s (step s a)) (encode init) =
      encode (items.foldl spec init)) ∧ inv (items.foldl spec init) := by
  induction items generalizing init with
  | nil => exact ⟨rfl, hi⟩
  | cons a items ih =>
    obtain ⟨ht, ha⟩ := he a List.mem_cons_self init hi
    simp only [List.foldl_cons, capUpdate, ha, ite_eq_left (hs _ ht)]
    exact ih _ ht (fun a ha => he a (List.mem_cons_of_mem _ ha))

theorem polyTime_sparseModTerm :
    ComputableInPolyTime (fun a : (ℕ × ModSparse) × (ℕ × ℤ) =>
      sparseAddTerm (modCoeff a.1.1) a.1.2 a.2.1 a.2.2)
      (encProd (encProd encNat encModSparse) (encProd encNat encIntBin)) encModSparse :=
  polyTime_sparseAddTerm encIntBin encNat modCoeff intBin_isZero intBin_add polyTime_modCoeff

/-- Scale every stored coefficient and reduce it modulo the current denominator. -/
def sparseModScale (m : ℕ) (scalar : ℤ) (P : ModSparse) : ModSparse :=
  sparseMap (fun a => modCoeff m (scalar * a)) P

theorem polyTime_sparseModScale :
    ComputableInPolyTime (fun a : (ℕ × ℤ) × ModSparse => sparseModScale a.1.1 a.1.2 a.2)
      (encProd (encProd encNat encIntBin) encModSparse) encModSparse :=
  polyTime_sparseMap (encProd encNat encIntBin) encIntBin encIntBin
    (fun p a => modCoeff p.1 (p.2 * a))
    (polyTime_modCoeff.comp (((fst (encProd encNat encIntBin) encIntBin).fst').prod
      (intBin_mul' ((fst (encProd encNat encIntBin) encIntBin).snd')
        (snd (encProd encNat encIntBin) encIntBin)))) intBin_isZero

/-- Negate every stored coefficient and reduce it modulo the current denominator. -/
def sparseModNeg (m : ℕ) (P : ModSparse) : ModSparse :=
  sparseMap (fun a => modCoeff m (-a)) P

theorem polyTime_sparseModNeg :
    ComputableInPolyTime (fun a : ℕ × ModSparse => sparseModNeg a.1 a.2)
      (encProd encNat encModSparse) encModSparse :=
  polyTime_sparseMap encNat encIntBin encIntBin
    (fun m a => modCoeff m (-a))
    (polyTime_modCoeff.comp
      ((fst encNat encIntBin).prod (intBin_neg.comp (snd encNat encIntBin)))) intBin_isZero

/-- The terms of the residue linear form in increasing bit order. -/
def linearTerms (weights : List ℤ) : ModSparse :=
  (List.range weights.length).map fun i => (2 ^ i, weights.getD i 0)

private theorem polyTime_linearTerms :
    ComputableInPolyTime linearTerms (encList encIntBin) encModSparse := by
  let e := encList encIntBin
  have hi := snd e encUnary
  have hentry := (binary_two_pow.comp hi).prod
    (listGetDWithInput id'.fst' hi (0 : ℤ))
  exact mapWith hentry id' ((range).comp (length_list encIntBin))

private theorem range_eq_finRange_map (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp only [List.length_range, List.length_map, List.length_finRange]
  · intro i hi hj
    simp only [List.getElem_range, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem getD_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (fallback : A) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    Option.getD_some, List.getElem_ofFn]

private def residueLinear {b : ℕ} (pred : ResiduePredicate b) (m : ℕ) :
    MultilinearPolynomial ℤ :=
  (List.finRange b).foldl (fun sum i => sum.addTerm (modCoeff m) (2 ^ i.val) (pred.weights i)) ∅

private theorem residueLinear_bounded {b : ℕ} (pred : ResiduePredicate b) (m : ℕ) :
    (residueLinear pred m).Bounded b 1 :=
  foldl_preserves _ _ (P := fun T : MultilinearPolynomial ℤ => T.Bounded b 1)
    _ (bounded_empty _ _) (fun i _ _ h => bounded_oneTerm h i _)

private theorem sparseLinear_toList {p : Grid} (pred : ResiduePredicate p.b)
    {m cap width : ℕ} (hm : 0 < m) (hp : 1 ≤ p.g) (hw : m.size + 1 ≤ width)
    (hcap : gateStorage p width ≤ cap) :
    sparseAccumulate encIntBin cap (modCoeff m) [] (linearTerms (List.ofFn pred.weights)) =
      (residueLinear pred m).toList := by
  have ht : linearTerms (List.ofFn pred.weights) =
      (List.finRange p.b).map (fun i => (2 ^ i.val, pred.weights i)) := by
    simp only [linearTerms, List.length_ofFn, range_eq_finRange_map p.b, List.map_map,
      Function.comp_def, getD_ofFn]
  rw [ht, show ([] : ModSparse) = (∅ : MultilinearPolynomial ℤ).toList from rfl]
  rw [sparseAccumulate_toList _ _ _ _ _ (fun P => P.Bounded p.b 1 ∧ ModCoeffs m P)
    ⟨bounded_empty _ _, modCoeffs_empty hm⟩
    (fun P h => (modCoeffs_encLength h.1 hp h.2 hw).trans hcap)]
  · rw [residueLinear, List.foldl_map]
  · intro e he P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact ⟨bounded_oneTerm hP.1 i _, modCoeffs_addTerm hm hP.2 _ _⟩

/-- Add a single tested residue term to the Fermat polynomial. -/
def fermatUpdate (m cap exponent : ℕ) (linear sum : ModSparse) (y : ℕ) : ModSparse :=
  let shifted := sparseAddTerm (modCoeff m) linear 0 (-(y : ℤ))
  let power := (sparseModPowers m cap shifted exponent).getD exponent []
  sparseModAdd m cap (sparseAddTerm (modCoeff m) sum 0 1) (sparseModNeg m power)

private theorem polyTime_fermatUpdate :
    ComputableInPolyTime (fun a : (((ℕ × ℕ) × ℕ) × ModSparse × ModSparse) × ℕ =>
      fermatUpdate a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2.1 a.1.2.2 a.2)
      (encProd (encProd (encProd (encProd encNat encUnary) encUnary)
        (encProd encModSparse encModSparse)) encNat) encModSparse := by
  let em := encProd encNat encUnary
  let ep := encProd em encUnary
  let el := encProd encModSparse encModSparse
  have hl := fst (encProd ep el) encNat
  have hmcap := hl.fst'.fst'
  have hm := hmcap.fst'
  have hexp := hl.fst'.snd'
  have hy := snd (encProd ep el) encNat
  have hneg := intBin_neg.comp (intBin_natCast.comp hy)
  have hshift := polyTime_sparseModTerm.comp
    ((hm.prod hl.snd'.fst').prod ((const 0).prod hneg))
  have hpowers := polyTime_sparseModPowers.comp (hmcap.prod (hshift.prod hexp))
  have hpower := listGetDWithInput hpowers hexp []
  have hnegative := polyTime_sparseModNeg.comp (hm.prod hpower)
  have hsum := polyTime_sparseModTerm.comp ((hm.prod hl.snd'.snd').prod (const (0, 1)))
  exact polyTime_sparseModAdd.comp (hmcap.prod (hsum.prod hnegative))

/-- The Fermat computation, with weights and test values listed in public order. -/
def sparseFermat (m cap : ℕ) (weights : List ℤ) (test : List Bool) : ModSparse :=
  let linear := sparseAccumulate encIntBin cap (modCoeff m) [] (linearTerms weights)
  let exponent := test.length - 1
  (List.range test.length).foldl (fun sum y =>
    capUpdate encModSparse cap sum
      (if test.getD y false then fermatUpdate m cap exponent linear sum y else sum)) []

theorem polyTime_sparseFermat :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × List ℤ × List Bool =>
      sparseFermat a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encNat encUnary) (encProd (encList encIntBin) encBits)) encModSparse := by
  let em := encProd encNat encUnary
  let eb := encProd (encList encIntBin) encBits
  let ep := encProd (encProd (encProd em encUnary) encModSparse) encBits
  have hl := fst em eb
  have hr := snd em eb
  have hlen := length_bits.comp hr.snd'
  have hexp := unary_sub' hlen (const 1)
  have hlinear := (polyTime_sparseAccumulate encIntBin encNat modCoeff intBin_isZero
    intBin_add polyTime_modCoeff).comp
    (hl.prod ((const []).prod (polyTime_linearTerms.comp hr.fst')))
  have hpar := ((hl.prod hexp).prod hlinear).prod hr.snd'
  have hstepL := fst (encProd ep encModSparse) encNat
  have hstepR := snd (encProd ep encModSparse) encNat
  have hbool := listGetD_binary (encA := encBool) false hstepL.fst'.snd' hstepR
  have hupdate := polyTime_fermatUpdate.comp
    (((hstepL.fst'.fst'.fst').prod (hstepL.fst'.fst'.snd'.prod hstepL.snd')).prod hstepR)
  exact polyTime_cappedFold
    (step := fun x sum y => if x.2.getD y false then
      fermatUpdate x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 sum y else sum)
    hpar hl.snd' (range_binary.comp hlen) (const []) (hbool.ite' hupdate hstepL.snd')

private def fermatSpecStep {b : ℕ} (pred : ResiduePredicate b) (m : ℕ)
    (P : MultilinearPolynomial ℤ) (y : Fin pred.prime) : MultilinearPolynomial ℤ :=
  if pred.test y then
    let shifted := (residueLinear pred m).addTerm (modCoeff m) 0 (-(y.val : ℤ))
    let exponent := pred.prime - 1
    let power := (shifted.powers (modCoeff m) exponent)[exponent]?.getD ∅
    (P.addTerm (modCoeff m) 0 1).add (modCoeff m)
      (power.mapCoefficients (fun a => modCoeff m (-a)))
  else P

theorem sparseFermat_spec {p : Grid} (pred : ResiduePredicate p.b) {m cap width : ℕ}
    (hm : 0 < m) (hp : 2 ≤ pred.prime) (hd : pred.prime - 1 ≤ p.g)
    (hw : m.size + 1 ≤ width) (hcap : gateStorage p width ≤ cap) :
    sparseFermat m cap (List.ofFn pred.weights) (List.ofFn pred.test) =
      (pred.fermatLift (modCoeff m)).toList ∧
    ModCoeffs m (pred.fermatLift (modCoeff m)) := by
  have hd' : 1 ≤ p.g := (by omega : 1 ≤ pred.prime - 1).trans hd
  simp only [sparseFermat, List.length_ofFn, sparseLinear_toList pred hm hd' hw hcap,
    range_eq_finRange_map pred.prime, List.foldl_map, getD_ofFn]
  change _ = ((List.finRange pred.prime).foldl (fermatSpecStep pred m) ∅).toList ∧
    ModCoeffs m ((List.finRange pred.prime).foldl (fermatSpecStep pred m) ∅)
  refine (cappedFold_represents encModSparse cap TreeMap.toList _ _ _ _
    (fun P : MultilinearPolynomial ℤ => P.Bounded p.b (pred.prime - 1) ∧ ModCoeffs m P)
    ⟨bounded_empty _ _, modCoeffs_empty hm⟩
    (fun P h => (modCoeffs_encLength h.1 hd h.2 hw).trans hcap) ?_).imp id And.right
  intro y _ P hP
  unfold fermatSpecStep
  by_cases ht : pred.test y = true
  · simp only [ht, ite_true]
    let shifted := (residueLinear pred m).addTerm (modCoeff m) 0 (-(y.val : ℤ))
    let power := (shifted.powers (modCoeff m) (pred.prime - 1))[pred.prime - 1]?.getD ∅
    have hshift : shifted.Bounded p.b 1 :=
      bounded_addConstant (residueLinear_bounded pred m) _
    have hpow : power.Bounded p.b (pred.prime - 1) := by
      simpa only [Nat.mul_one] using bounded_powers hshift (n := pred.prime - 1) le_rfl
    have hadd := bounded_addConstant (reduce := modCoeff m) hP.1 1
    have hneg := bounded_mapCoefficients (f := fun a => modCoeff m (-a)) hpow
    have hmod := modCoeffs_addTerm hm hP.2 0 1
    refine ⟨⟨bounded_add hadd hneg, modCoeffs_add hm hmod⟩, ?_⟩
    unfold fermatUpdate sparseModNeg
    simp only [sparseAddTerm_toList]
    have hexp : (pred.prime - 1) * 1 ≤ p.g := by simpa only [Nat.mul_one] using hd
    rw [sparseModPowers_getD hm hcap hw hshift _ _ hexp, sparseMap_toList]
    exact sparseModAdd_toList hm hcap hw hadd hneg hd hmod
  · simp only [ht]
    exact ⟨hP, rfl⟩

end LevelledHE.Lib.GInfraAlt
end
