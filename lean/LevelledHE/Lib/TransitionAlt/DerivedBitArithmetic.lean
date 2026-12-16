module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Efficiency.MonomialStructure
public import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.PolyTime

/-! Evaluate a derived bit from the residue-one coefficient row of its lifted read. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Turing.MultiTapeTM MvPolynomial
open LevelledHE.Lib.Efficiency LevelledHE.Lib.EfficiencyAlt

/-- The transition data and the coefficients of one residue-one polynomial in dictionary order. -/
abbrev DerivedCombineInput := TransitionData × List ℤ
abbrev encDerivedCombineInput : DerivedCombineInput ↪ List Bool :=
  encProd encTransitionData (encList encIntBin)

/-- The exponent on one encrypted dictionary element. -/
def derivedExponent (d : TransitionData) (a : ℤ) : ℕ := res ((d.N / 2 : ℕ) * a) d.N'

/-- Multiply the ciphertext powers, pairing coefficients with their encrypted monomials. -/
def derivedCombine (a : DerivedCombineInput) : ℕ :=
  ((a.2.zipIdx.map fun (coeff, i) =>
    (a.1.monomials.getD i 1 : ZMod (a.1.N' ^ 2)) ^ derivedExponent a.1 coeff).prod).val

private theorem polytime_derivedExponent :
    ComputableInPolyTime (fun q : TransitionData × ℤ => derivedExponent q.1 q.2)
      (encProd encTransitionData encIntBin) encNat := by
  let h := ComputableInPolyTime.id' (encIn := encProd encTransitionData encIntBin)
  have hn := encTransitionData_N_polyTime h.fst'
  have hn' := encTransitionData_N'_polyTime h.fst'
  have hhalf := ComputableInPolyTime.binary_div' hn (.const 2)
  exact ComputableInPolyTime.intBin_emodNat'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_natCast.comp hhalf) h.snd') hn'

/-- The unary power budget is needed only on inputs with zero target modulus. -/
def derivedCombineBudget (a : DerivedCombineInput) : ℕ :=
  if a.1.N' = 0 then (a.2.map (derivedExponent a.1)).sum else 0

private theorem polytime_derivedCombineBudget :
    ComputableInPolyTime derivedCombineBudget encDerivedCombineInput encNat := by
  let h := ComputableInPolyTime.id' (encIn := encDerivedCombineInput)
  let hp := ComputableInPolyTime.id' (encIn := encProd encDerivedCombineInput encIntBin)
  have hsum := ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun (a : DerivedCombineInput) c => derivedExponent a.1 c) h.snd'
    (polytime_derivedExponent.comp (hp.fst'.fst'.prod hp.snd')))
  have hz := ComputableInPolyTime.decide_eq' (encTransitionData_N'_polyTime h.fst') (.const 0)
  unfold derivedCombineBudget
  simpa only [decide_eq_true_eq, Function.comp_def] using hz.ite' hsum (.const 0)

abbrev DerivedTermInput := (DerivedCombineInput × ℕ) × ℤ × ℕ
private abbrev encDerivedTermInput : DerivedTermInput ↪ List Bool :=
  encProd (encProd encDerivedCombineInput encUnary) (encProd encIntBin encUnary)

@[no_expose] def derivedCombineTerm (q : DerivedTermInput) : ℕ :=
  let d := q.1.1.1
  let e := derivedExponent d q.2.1
  let a := d.monomials.getD q.2.2 1
  if d.N' = 0 then a ^ min q.1.2 e else powMod (d.N' ^ 2) a e

private theorem polytime_derivedCombineTerm :
    ComputableInPolyTime derivedCombineTerm encDerivedTermInput encNat := by
  let h := ComputableInPolyTime.id' (encIn := encDerivedTermInput)
  have hd := h.fst'.fst'.fst'
  have he := polytime_derivedExponent.comp (hd.prod h.snd'.fst')
  have ha := ComputableInPolyTime.listGetDWithInput (encTransitionData_monomials_polyTime hd) h.snd'.snd' 1
  have hn := encTransitionData_N'_polyTime hd
  have hz := ComputableInPolyTime.decide_eq' hn (.const 0)
  have hraw := ComputableInPolyTime.binary_pow' ha
    (ComputableInPolyTime.binary_min_unary' h.fst'.snd' he)
  have hmod := computableInPolyTime_powMod (ComputableInPolyTime.binary_mul' hn hn) ha he
  unfold derivedCombineTerm
  simpa only [decide_eq_true_eq, pow_two, Function.comp_def] using hz.ite' hraw hmod

@[no_expose] def derivedCombineKernel (q : DerivedCombineInput × ℕ) : ℕ :=
  (q.1.2.zipIdx.map fun row => derivedCombineTerm (q, row)).prod % (q.1.1.N' ^ 2)

private theorem polytime_derivedCombineKernel :
    ComputableInPolyTime derivedCombineKernel (encProd encDerivedCombineInput encUnary) encNat := by
  let h := ComputableInPolyTime.id' (encIn := encProd encDerivedCombineInput encUnary)
  have hn := encTransitionData_N'_polyTime h.fst'.fst'
  have hrows := (ComputableInPolyTime.zipIdx encIntBin).comp h.fst'.snd'
  have hterms := ComputableInPolyTime.mapWithInput (f := fun q row => derivedCombineTerm (q, row))
    hrows polytime_derivedCombineTerm
  have hout := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_prod.comp hterms)
    (ComputableInPolyTime.binary_mul' hn hn)
  unfold derivedCombineKernel
  simpa only [Function.comp_def, pow_two] using hout

private theorem derivedCombineKernel_eq (a : DerivedCombineInput) :
    derivedCombineKernel (a, derivedCombineBudget a) = derivedCombine a := by
  unfold derivedCombineKernel derivedCombine
  rw [← ZMod.val_natCast, Nat.cast_list_prod, List.map_map]
  apply congrArg ZMod.val
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨coeff, i⟩ hi
  have hc : coeff ∈ a.2 := List.fst_mem_of_mem_zipIdx hi
  simp only [Function.comp_apply, derivedCombineTerm]
  by_cases hn : a.1.N' = 0
  · have ht : derivedExponent a.1 coeff ≤ derivedCombineBudget a := by
      rw [derivedCombineBudget, ite_eq_left hn]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := derivedExponent a.1) hc)
    rw [ite_eq_left hn, min_eq_right ht, Nat.cast_pow]
  · rw [ite_eq_right hn]
    exact natCast_powMod (pow_ne_zero 2 hn) _ _

/-- The exact combining machine for every typed input. A positive target modulus gives the
ordinary modular-power path and polynomial time in the encoded input. -/
theorem detTimedOn_derivedCombine : ∃ p : Polynomial ℕ,
    DetTimedOn encDerivedCombineInput encNat derivedCombine
      (fun _ : Unit => {a | 0 < a.1.N'}) (fun _ a => p.eval (encDerivedCombineInput a).length) := by
  obtain ⟨c, e, h⟩ := timeAndSpace_with_unary_budget polytime_derivedCombineBudget
    polytime_derivedCombineKernel 0
  have hfun : (fun a => derivedCombineKernel (a, derivedCombineBudget a)) = derivedCombine :=
    funext derivedCombineKernel_eq
  rw [hfun] at h
  refine ⟨Polynomial.C c * (3 * (Polynomial.X + 1) + 1) ^ e, _, _, h, ?_⟩
  intro _ a ha
  have hpos : 0 < a.1.N' := ha
  simp only [derivedCombineBudget, ite_eq_right hpos.ne', Nat.add_zero, Nat.zero_add, Nat.mul_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact le_rfl

private theorem exponent_support {σ : Type} [DecidableEq σ] (I : Finset σ) :
    (∑ v ∈ I, Finsupp.single v (1 : ℕ)).support = I := by
  ext v
  simp only [Finsupp.mem_support_iff, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases h : v ∈ I <;> simp [h]

private theorem monomialOf_as_single {σ : Type} [DecidableEq σ] (I : Finset σ) :
    monomialOf I = monomial (∑ v ∈ I, Finsupp.single v (1 : ℕ)) (1 : ℤ) := by
  rw [monomialOf]
  calc
    _ = ∏ v ∈ I, (X v : MvPolynomial σ ℤ) ^ (1 : ℕ) := by simp
    _ = _ := by
      rw [MvPolynomial.prod_X_pow]
      have he : Finsupp.indicator I (fun _ _ => (1 : ℕ)) = ∑ v ∈ I, Finsupp.single v 1 := by
        ext v
        simp only [Finsupp.indicator_apply, Finset.sum_apply', Finsupp.single_apply,
          Finset.sum_ite_eq', dite_eq_ite]
      rw [he]

private theorem coeff_boolean_sum {σ : Type} [DecidableEq σ] (terms : Finset (Finset σ))
    (F : (σ → Bool) → ℤ) {I : Finset σ} (hI : I ∈ terms) :
    (∑ J ∈ terms, C (mobiusCoeff F J) * monomialOf J : MvPolynomial σ ℤ).coeff
      (∑ v ∈ I, Finsupp.single v 1) = mobiusCoeff F I := by
  have hinj : Function.Injective (fun J : Finset σ => ∑ v ∈ J, Finsupp.single v (1 : ℕ)) := by
    intro A B h
    simpa only [exponent_support] using congrArg Finsupp.support h
  simp only [monomialOf_as_single, coeff_sum, coeff_C_mul, coeff_monomial, hinj.eq_iff]
  rw [Finset.sum_eq_single_of_mem I hI]
  · simp
  · intro J _ hJ
    simp [hJ]

/-- The ordinary residue-one polynomial and its dictionary restriction have the same selected
coefficients. -/
theorem derivedBit_coeffsOn_eq {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) :
    coeffsOn π (residuePoly π 3 1 (derivedBitRead pub i u)) =
      coeffsOn π (derivedBitPolynomial pub i u) := by
  rw [coeffsOn, coeffsOn]
  apply List.map_congr_left
  intro I hI
  let F := fun z => residueValue 3 1 (π.W 3) (boolEval z (derivedBitRead pub i u))
  change (multilinearOf F).coeff _ = (dictionaryPoly π F).coeff _
  exact (coeff_boolean_sum Finset.univ F (Finset.mem_univ I)).trans
    (coeff_boolean_sum (dictionary π) F (mem_monomialSets.mp hI)).symm

/-- Combining the coefficients of the read returns exactly the frozen derived ciphertext. -/
theorem derivedCombine_eq (π : TransitionParams) (d : TransitionData)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) :
    derivedCombine (d, coeffsOn π (residuePoly π 3 1 (derivedBitRead (d.toPublic π) i u))) =
      derivedBit (d.toPublic π) i u := by
  classical
  rw [derivedBit_coeffsOn_eq, derivedBit, evalMonomials, ← toFinset_monomialSets,
    List.prod_toFinset _ (nodup_monomialSets π), derivedCombine]
  apply congrArg ZMod.val
  apply congrArg List.prod
  let L := monomialSets π
  let coeff (I : Finset (Var π)) : ℤ :=
    (derivedBitPolynomial (d.toPublic π) i u).coeff (∑ v ∈ I, Finsupp.single v 1)
  let power (I : Finset (Var π)) : ZMod (d.N' ^ 2) :=
    (d.monomials.getD (L.idxOf I) 1 : ZMod (d.N' ^ 2)) ^ derivedExponent d (coeff I)
  change ((L.map coeff).zipIdx.map fun (c, j) =>
    (d.monomials.getD j 1 : ZMod (d.N' ^ 2)) ^ derivedExponent d c) = L.map power
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zipIdx]
  · intro j hleft hright
    have hj : j < L.length := by simpa only [List.length_map, List.length_zipIdx] using hleft
    have hi := (nodup_monomialSets π).idxOf_getElem j hj
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, power]
    change (d.monomials.getD j 1 : ZMod (d.N' ^ 2)) ^ _ =
      (d.monomials.getD (L.idxOf L[j]) 1 : ZMod (d.N' ^ 2)) ^ _
    rw [hi]

end LevelledHE.Lib.TransitionAlt

end
