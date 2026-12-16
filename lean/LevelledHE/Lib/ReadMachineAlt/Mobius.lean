module

public import LevelledHE.Lib.ReadMachineAlt.Affine
public import LevelledHE.Lib.ReadMachineAlt.Residue
public import LevelledHE.Lib.Efficiency.EligibleSublists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Compute one residue coefficient through a capped sum over the sublists of its monomial. -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM MvPolynomial
open LevelledHE.Lib.Efficiency

private theorem filter_mem_eq_of_sublist {α : Type} [DecidableEq α] {I L : List α}
    (h : I.Sublist L) (hn : L.Nodup) : L.filter (fun x => decide (x ∈ I)) = I := by
  induction h with
  | slnil => rfl
  | @cons I L a h ih =>
    have ha : a ∉ I := fun hm => (List.nodup_cons.mp hn).1 (h.subset hm)
    simp [ha, ih (List.nodup_cons.mp hn).2]
  | @cons_cons I L a _ ih =>
    have hf : L.filter (fun x => decide (x ∈ a :: I)) =
        L.filter (fun x => decide (x ∈ I)) := by
      apply List.filter_congr
      intro x hx
      have hxa : x ≠ a := fun he => (List.nodup_cons.mp hn).1 (he ▸ hx)
      simp [hxa]
    rw [List.filter_cons]
    change (if decide (a ∈ a :: I) then a :: _ else _) = _
    rw [ite_eq_left (by simp), hf, ih (List.nodup_cons.mp hn).2]

private theorem sum_sublists_eq_mobiusCoeff {α : Type} [DecidableEq α]
    (F : (α → Bool) → ℤ) (L : List α) (hn : L.Nodup) :
    (L.sublists.map (fun B => (-1 : ℤ) ^ (L.length - B.length) *
      F (indicatorPoint B.toFinset))).sum = mobiusCoeff F L.toFinset := by
  rw [← List.sum_toFinset _ hn.sublists, mobiusCoeff]
  refine Finset.sum_nbij' List.toFinset (fun B => L.filter (fun x => decide (x ∈ B)))
    ?_ ?_ ?_ ?_ ?_
  · intro B hB
    apply Finset.mem_powerset.mpr
    have h := List.mem_sublists.mp (List.mem_toFinset.mp hB)
    intro x hx
    exact List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx))
  · intro B _
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)
  · intro B hB
    simpa only [List.mem_toFinset] using
      filter_mem_eq_of_sublist (List.mem_sublists.mp (List.mem_toFinset.mp hB)) hn
  · intro B hB
    have hs := Finset.mem_powerset.mp hB
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hs hx), hx⟩⟩
  · intro B hB
    have hb := List.mem_sublists.mp (List.mem_toFinset.mp hB)
    have hs : B.toFinset ⊆ L.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hb.subset (List.mem_toFinset.mp hx))
    rw [Finset.card_sdiff_of_subset hs, List.toFinset_card_of_nodup hn,
      List.toFinset_card_of_nodup (hb.nodup hn)]

private theorem sum_single_one_apply {σ : Type*} [DecidableEq σ] (I : Finset σ) (v : σ) :
    (∑ w ∈ I, Finsupp.single w (1 : ℕ)) v = if v ∈ I then 1 else 0 := by
  simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']

private theorem monomialOf_eq_monomial {σ R : Type*} [DecidableEq σ] [CommSemiring R] (I : Finset σ) :
    monomialOf I = monomial (∑ w ∈ I, Finsupp.single w (1 : ℕ)) (1 : R) := by
  rw [monomialOf]
  calc
    _ = ∏ v ∈ I, (X v : MvPolynomial σ R) ^ (1 : ℕ) := by simp
    _ = _ := by
      rw [MvPolynomial.prod_X_pow]
      have he :
          Finsupp.indicator I (fun _ _ => (1 : ℕ)) = ∑ v ∈ I, Finsupp.single v 1 := by
        ext v
        simp only [sum_single_one_apply, Finsupp.indicator_apply, dite_eq_ite]
      rw [he]

/-- The coefficient selected by `coeffsOn` is exactly the alternating Boolean-point sum. -/
private theorem coeff_multilinearOf {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (F : (σ → Bool) → R) (I : Finset σ) :
    (multilinearOf F).coeff (∑ v ∈ I, Finsupp.single v (1 : ℕ)) = mobiusCoeff F I := by
  have hinj : Function.Injective (fun I : Finset σ => ∑ v ∈ I, Finsupp.single v (1 : ℕ)) := by
    intro A B h
    ext v
    have hv := DFunLike.congr_fun h v
    simp only [sum_single_one_apply] at hv
    by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp_all
  simp only [multilinearOf, monomialOf_eq_monomial, coeff_sum, coeff_C_mul, coeff_monomial,
    hinj.eq_iff]
  rw [Finset.sum_eq_single I]
  · simp
  · intro A _ hAI
    simp [hAI]
  · simp

/-- Apply the sign for one term in the alternating sum. -/
@[no_expose] def readAlternatingTerm (n : ℕ) (x : ℤ) : ℤ := if n % 2 = 0 then x else -x

private theorem readAlternatingTerm_eq (n : ℕ) (x : ℤ) :
    readAlternatingTerm n x = (-1 : ℤ) ^ n * x := by
  by_cases h : n % 2 = 0 <;> simp [readAlternatingTerm, neg_one_pow_eq_ite, Nat.even_iff, h]

/-- Evaluation data and unary cap, together with the residue and interval half-width. -/
abbrev encReadResidueData : (ReadAffineData × ℕ) × ℕ × ℕ ↪ List Bool :=
  encProd (encProd encReadAffineData encUnary) (encProd encNat encNat)

private def cappedReadSublists {α : Type} (cap : ℕ) (xs : List α) : List (List α) :=
  boundedEligibleSublists (fun (_ : Unit) _ _ => true) () cap xs

private theorem cappedReadSublists_eq {α : Type} (xs : List α) {cap : ℕ}
    (hcap : xs.sublists.length ≤ cap) : cappedReadSublists cap xs = xs.sublists := by
  have hEnum : eligibleSublists (fun (_ : α) _ => true) xs = xs.sublists := by
    simpa using eligibleSublists_eq_filter (fun (_ : α) _ => true) (fun _ => true) rfl
      (fun _ _ => rfl) xs
  unfold cappedReadSublists
  rw [boundedEligibleSublists_eq, hEnum]
  simpa only [hEnum] using hcap

private theorem polytime_cappedReadSublists {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a : ℕ × List α => cappedReadSublists a.1 a.2)
      (encProd encUnary (encList enc)) (encList (encList enc)) := by
  have h := polyTime_boundedEligibleSublists encUnit enc (fun _ _ _ => true) (ComputableInPolyTime.const true)
  have hcap := ComputableInPolyTime.fst encUnary (encList enc)
  exact h.comp (((ComputableInPolyTime.const ()).prod hcap).prod
    (ComputableInPolyTime.snd encUnary (encList enc)))

/-- The coefficient of a residue polynomial at a square-free monomial. -/
@[no_expose] def boundedReadResidueCoeff (data : ReadAffineData) (cap s W : ℕ)
    (monomial : List (ℕ × ℕ × ℕ)) : ℤ :=
  ((cappedReadSublists cap monomial).map fun B =>
    readAlternatingTerm (monomial.length - B.length)
      (boundedResidueValue data.r s W (boundedReadAffineEval data cap B) cap)).sum

theorem boundedReadResidueCoeff_eq (π : TransitionParams) (d : TransitionData) (r s : ℕ)
    (omega coins : List ℕ) {cap W : ℕ} (hwidth : 4 * π.t ≤ cap) (hW : 2 * W + 1 ≤ cap)
    {monomial : List (Var π)} (hn : monomial.Nodup) (hc : monomial.sublists.length ≤ cap) :
    boundedReadResidueCoeff (readAffineData π d r omega coins) cap s W
        (monomial.map Subtype.val) =
      (multilinearOf fun z => residueValue r s W (boolEval z (liftedRead (d.toPublic π) r
        (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) (readCoinsOf π r coins)))).coeff
          (∑ v ∈ monomial.toFinset, Finsupp.single v 1) := by
  have hcap : (monomial.map Subtype.val).sublists.length ≤ cap := by
    rwa [List.sublists_map, List.length_map]
  rw [boundedReadResidueCoeff, cappedReadSublists_eq _ hcap, List.sublists_map, List.map_map,
    coeff_multilinearOf, ← sum_sublists_eq_mobiusCoeff _ _ hn]
  congr 1
  apply List.map_congr_left
  intro B hB
  simp only [Function.comp_apply, readAlternatingTerm_eq, List.length_map]
  rw [boundedResidueValue_eq _ _ _ _ hW,
    boundedReadAffineEval_eq π d r omega coins hwidth ((List.mem_sublists.mp hB).nodup hn)]
  rfl

theorem polytime_boundedReadResidueCoeff :
    ComputableInPolyTime (fun p : ((ReadAffineData × ℕ) × ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      boundedReadResidueCoeff p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encReadResidueData (encList encReadTriple)) encIntBin := by
  let e := encProd encReadResidueData (encList encReadTriple)
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hl := ComputableInPolyTime.length_list_binary' hp.snd'
  have hs := (polytime_cappedReadSublists encReadTriple).comp
    (hp.fst'.fst'.snd'.prod hp.snd')
  have ht : ComputableInPolyTime
      (fun p : (((ReadAffineData × ℕ) × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ) =>
        readAlternatingTerm (p.1.2.length - p.2.length)
          (boundedResidueValue p.1.1.1.1.r p.1.1.2.1 p.1.1.2.2
            (boundedReadAffineEval p.1.1.1.1 p.1.1.1.2 p.2) p.1.1.1.2))
      (encProd e (encList encReadTriple)) encIntBin := by
    have h := ComputableInPolyTime.id' (encIn := encProd e (encList encReadTriple))
    have hexp := ComputableInPolyTime.binary_sub' (hl.comp h.fst')
      (ComputableInPolyTime.length_list_binary' h.snd')
    have hpar := ComputableInPolyTime.binary_mod' hexp (ComputableInPolyTime.const 2)
    have heven := ComputableInPolyTime.decide_eq' hpar (ComputableInPolyTime.const 0)
    have hx := polytime_boundedReadAffineEval.comp (h.fst'.fst'.fst'.prod h.snd')
    have hr := encReadAffineData_r_polyTime h.fst'.fst'.fst'.fst'
    have hv := polytime_boundedResidueValue.comp
      (hr.prod (h.fst'.fst'.snd'.fst'.prod (h.fst'.fst'.snd'.snd'.prod
        (hx.prod h.fst'.fst'.fst'.snd'))))
    exact (heven.ite' hv (ComputableInPolyTime.intBin_neg.comp hv)).of_enc_eq
      (fun p => by simp [readAlternatingTerm, Function.comp_apply])
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hs ht)

end LevelledHE.Lib.ReadMachineAlt

end
