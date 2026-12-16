module

public import LevelledHE.Lib.ReadMachineAlt.Mobius
public import LevelledHE.Lib.Efficiency.DictionaryOrder
import LevelledHE.Lib.TransitionAlt.SlotAlgebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-! Assemble the residue coefficient rows in the frozen dictionary order. -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Efficiency
open ComputableInPolyTime

/-- The data needed for all residue coefficient rows of one lifted read. -/
structure ReadMachineData where
  affine : ReadAffineData
  cap : ℕ
  halfWidth : ℕ
  monomials : List (List (ℕ × ℕ × ℕ))

enc_structure encReadMachineData : ReadMachineData where
  affine : encReadAffineData,
  cap : encUnary,
  halfWidth : encNat,
  monomials : (encList (encList encReadTriple))

/-- One coefficient row per residue, with the inner lists in dictionary order. -/
@[no_expose] def boundedReadRows (data : ReadMachineData) : List (List ℤ) :=
  (List.range (min data.cap data.affine.r)).map fun s =>
    data.monomials.map (boundedReadResidueCoeff data.affine data.cap s data.halfWidth)

/-- A sufficient cap yields every frozen coefficient in its specified position. -/
theorem boundedReadRows_eq (π : TransitionParams) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) {cap : ℕ}
    (hwidth : 4 * π.t ≤ cap) (hW : 2 * π.W r + 1 ≤ cap)
    (hmono : numMonomials π ≤ cap) (hr : r ≤ cap) :
    boundedReadRows ⟨readAffineData π d r omega coins, cap, π.W r, dictionaryRows π⟩ =
      let Y := liftedRead (d.toPublic π) r
        (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) (readCoinsOf π r coins)
      (List.range r).map fun s => coeffsOn π (residuePoly π r s Y) := by
  have hr' : (readAffineData π d r omega coins).r ≤ cap := hr
  simp only [boundedReadRows, Nat.min_eq_right hr', dictionaryRows, coeffsOn, monomialSets,
    List.map_map]
  apply List.map_congr_left
  intro s _
  apply List.map_congr_left
  intro I hI
  let vars := I.sort (tripleVarOrder π).le
  have hvars : vars.toFinset = I := Finset.sort_toFinset _ _
  have hnodup : vars.Nodup := Finset.sort_nodup _ _
  have hin : I ∈ dictionary π := mem_monomialSets.mp hI
  have hsublists : vars.sublists.length ≤ cap := by
    rw [List.length_sublists, Finset.length_sort, ← Finset.card_powerset,
      TransitionAlt.powerset_eq_dictionary_filter hin]
    exact (Finset.card_filter_le _ _).trans hmono
  have h := boundedReadResidueCoeff_eq π d r s omega coins hwidth hW hnodup hsublists
  rw [hvars] at h
  exact h

theorem polytime_boundedReadRows : ComputableInPolyTime boundedReadRows encReadMachineData encIntLists := by
  let eMonomial := encList encReadTriple
  have hp := id' (encIn := encReadMachineData)
  have hrcap := encReadMachineData_cap_polyTime hp
  have haffine := encReadMachineData_affine_polyTime hp
  have hmonomials := encReadMachineData_monomials_polyTime hp
  have hresidues := range.comp (binary_min_unary' hrcap (encReadAffineData_r_polyTime haffine))
  have hresidueRow : ComputableInPolyTime
      (fun p : ReadMachineData × ℕ => p.1.monomials.map
        (boundedReadResidueCoeff p.1.affine p.1.cap p.2 p.1.halfWidth))
      (encProd encReadMachineData encUnary) (encList encIntBin) := by
    let e := encProd (encProd encReadMachineData encUnary) eMonomial
    have h := id' (encIn := e)
    have hs := unary_to_binary.comp h.fst'.snd'
    have hdata := ((haffine.prod hrcap).comp h.fst'.fst').prod
      (hs.prod (encReadMachineData_halfWidth_polyTime h.fst'.fst'))
    exact mapWithInput
      (f := fun p L => boundedReadResidueCoeff p.1.affine p.1.cap p.2 p.1.halfWidth L)
      (hmonomials.comp id'.fst')
      (polytime_boundedReadResidueCoeff.comp (hdata.prod h.snd'))
  exact mapWithInput hresidues hresidueRow

end LevelledHE.Lib.ReadMachineAlt

end
