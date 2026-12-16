module

public import LevelledHE.Lib.GInfraAlt.GateFermat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! # Machine realization of the binomial amplifier -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Enumerate an interval with its endpoints and entries in unary. -/
theorem polyTime_unaryRangeFrom :
    ComputableInPolyTime (fun a : ℕ × ℕ => List.range' a.1 a.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  exact (mapWith unary_add (fst encUnary encUnary) (range.comp (snd encUnary encUnary))).of_enc_eq
    (fun a => congrArg (encList encUnary) List.range'_eq_map_range)

private abbrev PowerTables := List ModSparse × List ModSparse

private abbrev encPowerTables := encProd (encList encModSparse) (encList encModSparse)

/-- Add one binomial term using the two precomputed power tables. -/
def amplifierUpdate (m cap degree : ℕ) (powers complements : List ModSparse)
    (sum : ModSparse) (t : ℕ) : ModSparse :=
  let term := sparseModMul m cap (powers.getD t []) (complements.getD (degree - t) [])
  sparseModAdd m cap sum (sparseModScale m (degree.choose t : ℤ) term)

private theorem polyTime_amplifierUpdate :
    ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × PowerTables × ModSparse) × ℕ =>
      amplifierUpdate x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2)
      (encProd (encProd (encProd (encProd encNat encUnary) encUnary)
        (encProd encPowerTables encModSparse)) encUnary) encModSparse := by
  let em := encProd encNat encUnary
  let ep := encProd em encUnary
  let ei := encProd ep (encProd encPowerTables encModSparse)
  have hl := fst ei encUnary
  have ht := snd ei encUnary
  have hdegree := hl.fst'.snd'
  have hmod := hl.fst'.fst'
  have hterm := polyTime_sparseModMul.comp (hmod.prod
    ((listGetDWithInput hl.snd'.fst'.fst' ht []).prod
      (listGetDWithInput hl.snd'.fst'.snd' (unary_sub' hdegree ht) [])))
  have hscale := polyTime_sparseModScale.comp
    ((hmod.fst'.prod (intBin_natCast.comp (binary_choose' hdegree ht))).prod hterm)
  exact polyTime_sparseModAdd.comp (hmod.prod (hl.snd'.snd'.prod hscale))

/-- Amplification in the square-free ring modulo the current prime power. -/
def sparseAmplify (m cap kappa : ℕ) (V : ModSparse) : ModSparse :=
  let degree := 2 * kappa - 1
  let complement := sparseAddTerm (modCoeff m) (sparseModNeg m V) 0 1
  let powers := sparseModPowers m cap V degree
  let complements := sparseModPowers m cap complement degree
  (List.range' kappa (degree + 1 - kappa)).foldl (fun sum t =>
    capUpdate encModSparse cap sum (amplifierUpdate m cap degree powers complements sum t)) []

theorem polyTime_sparseAmplify :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ × ModSparse =>
      sparseAmplify x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encNat encUnary) (encProd encUnary encModSparse)) encModSparse := by
  let em := encProd encNat encUnary
  let er := encProd encUnary encModSparse
  let ep := encProd (encProd em encUnary) encPowerTables
  have hl := fst em er
  have hr := snd em er
  have hdegree := unary_sub' (unary_mul' (const 2) hr.fst') (const 1)
  have hcount := unary_sub' (unary_add' hdegree (const 1)) hr.fst'
  have hterms := polyTime_unaryRangeFrom.comp (hr.fst'.prod hcount)
  have hcomplement := polyTime_sparseModTerm.comp
    ((hl.fst'.prod (polyTime_sparseModNeg.comp (hl.fst'.prod hr.snd'))).prod (const (0, 1)))
  have hp := polyTime_sparseModPowers.comp (hl.prod (hr.snd'.prod hdegree))
  have hc := polyTime_sparseModPowers.comp (hl.prod (hcomplement.prod hdegree))
  let update (p : ((ℕ × ℕ) × ℕ) × PowerTables) (sum : ModSparse) (t : ℕ) :=
    amplifierUpdate p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 sum t
  have hstep : ComputableInPolyTime (fun x : ((((ℕ × ℕ) × ℕ) × PowerTables) × ModSparse) × ℕ =>
      update x.1.1 x.1.2 x.2) (encProd (encProd ep encModSparse) encUnary) encModSparse := by
    have hL := fst (encProd ep encModSparse) encUnary
    have hR := snd (encProd ep encModSparse) encUnary
    have hinput := (hL.fst'.fst'.prod (hL.fst'.snd'.prod hL.snd')).prod hR
    exact (polyTime_amplifierUpdate.comp hinput).of_enc_eq fun _ => rfl
  have hf := polyTime_cappedFold (encP := ep) (step := update)
    ((hl.prod hdegree).prod (hp.prod hc)) hl.snd' hterms (const []) hstep
  exact hf.of_enc_eq fun x => rfl

theorem sparseAmplify_spec {p : Grid} {m cap kappa d width : ℕ}
    (hm : 0 < m) (hw : m.size + 1 ≤ width) (hcap : gateStorage p width ≤ cap)
    {V : MultilinearPolynomial ℤ} (hV : V.Bounded p.b d)
    (hdegree : (2 * kappa - 1) * d ≤ p.g) :
    sparseAmplify m cap kappa V.toList = (amplifyPredicate kappa (modCoeff m) V).toList ∧
    ModCoeffs m (amplifyPredicate kappa (modCoeff m) V) := by
  let degree := 2 * kappa - 1
  let complement := (V.mapCoefficients (fun a => modCoeff m (-a))).addTerm (modCoeff m) 0 1
  let powers := V.powers (modCoeff m) degree
  let complements := complement.powers (modCoeff m) degree
  let spec := fun (P : MultilinearPolynomial ℤ) (t : ℕ) =>
    let left := powers[t]?.getD ∅
    let right := complements[degree - t]?.getD ∅
    let term := left.mul (modCoeff m) right
    P.add (modCoeff m) (term.mapCoefficients fun a => modCoeff m ((degree.choose t : ℤ) * a))
  have hcomplement : complement.Bounded p.b d :=
    bounded_addConstant (bounded_mapCoefficients hV) _
  simp only [sparseAmplify, sparseModNeg, sparseMap_toList, sparseAddTerm_toList]
  change _ = ((List.range' kappa (degree + 1 - kappa)).foldl spec ∅).toList ∧
    ModCoeffs m ((List.range' kappa (degree + 1 - kappa)).foldl spec ∅)
  refine (cappedFold_represents encModSparse cap TreeMap.toList _ spec _ _ (fun P : MultilinearPolynomial ℤ =>
    P.Bounded p.b (degree * d) ∧ ModCoeffs m P) ⟨bounded_empty _ _, modCoeffs_empty hm⟩
    (fun P h => (modCoeffs_encLength h.1 hdegree h.2 hw).trans hcap) ?_).imp id And.right
  intro t ht P hP
  obtain ⟨_, ht⟩ := List.mem_range'_1.mp ht
  have ht' : t ≤ degree := by omega
  have hleft : (powers[t]?.getD ∅).Bounded p.b (t * d) := bounded_powers hV ht'
  have hright : (complements[degree - t]?.getD ∅).Bounded p.b ((degree - t) * d) :=
    bounded_powers hcomplement (Nat.sub_le _ _)
  have hd : t * d + (degree - t) * d = degree * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ht']
  have hterm := bounded_mul (reduce := modCoeff m) hleft hright
  rw [hd] at hterm
  have hscaled := bounded_mapCoefficients
    (f := fun x : ℤ => modCoeff m ((degree.choose t : ℤ) * x)) hterm
  refine ⟨⟨bounded_add hP.1 hscaled, modCoeffs_add hm hP.2⟩, ?_⟩
  change amplifierUpdate m cap degree (sparseModPowers m cap V.toList degree)
    (sparseModPowers m cap complement.toList degree) P.toList t = (spec P t).toList
  simp only [amplifierUpdate, sparseModScale]
  rw [sparseModPowers_getD hm hcap hw hV degree t hdegree,
    sparseModPowers_getD hm hcap hw hcomplement degree (degree - t) hdegree]
  rw [sparseModMul_toList hm hcap hw hleft hright (hd.trans_le hdegree), sparseMap_toList]
  exact sparseModAdd_toList hm hcap hw hP.1 hscaled hdegree hP.2

end LevelledHE.Lib.GInfraAlt
end
