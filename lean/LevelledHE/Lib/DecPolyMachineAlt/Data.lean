module

public import LevelledHE.Lib.Security.MonomialValue
import LevelledHE.Lib.Efficiency.CoinPreparation
public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! List data and a unary budget for decryption-polynomial computations.
Adapted from the first version’s `Lib/EfficiencyAlt/DecPolyMachineData.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.DecPolyMachineAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency

set_option maxRecDepth 3000

/-- The unary budget covers every natural loop bound and the number of retained monomials. -/
def decPolyBudget (p : ParamTable) : ℕ :=
  4 * p.t + (p.T + 1) + p.J + p.Plist.sum + p.Rlist.sum + p.d.sum + (2 * p.W.sum + 1)

theorem decPolyBudget_polytime : ComputableInPolyTime decPolyBudget encParamTable encNat := by
  have hP := ComputableInPolyTime.binary_sum.comp
    (by polytime : ComputableInPolyTime ParamTable.Plist encParamTable (encList encNat))
  have hR := ComputableInPolyTime.binary_sum.comp
    (by polytime : ComputableInPolyTime ParamTable.Rlist encParamTable (encList encNat))
  have hd := ComputableInPolyTime.binary_sum.comp
    (by polytime : ComputableInPolyTime ParamTable.d encParamTable (encList encNat))
  have hW := ComputableInPolyTime.binary_sum.comp
    (by polytime : ComputableInPolyTime ParamTable.W encParamTable (encList encNat))
  polytime [decPolyBudget]

/-- Indexed lookup in a parameter column aligned with the list of read primes. -/
def lookupParam (p : ParamTable) (column : List ℕ) (r : ℕ) : ℕ :=
  column.getD (p.Rlist.idxOf r) 0

private theorem lookupParam_eq {S : LevelledSetup} {lam r : ℕ} {f : ℕ → ℕ}
    (hr : r ∈ (S.paramTable lam).Rlist) :
    lookupParam (S.paramTable lam) ((S.paramTable lam).Rlist.map f) r = f r := by
  unfold lookupParam
  have h := List.idxOf_lt_length_of_mem hr
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h),
    List.getElem_map, List.getElem_idxOf h]

theorem tp_pList_eq (S : LevelledSetup) (lam : ℕ) :
    pList (S.tp lam) = (S.paramTable lam).Plist := by
  simpa only [LevelledSetup.paramTable] using pList_tp_eq S lam

theorem tp_rList_eq (S : LevelledSetup) (lam : ℕ) :
    rList (S.tp lam) = (S.paramTable lam).Rlist := by
  simpa only [LevelledSetup.paramTable] using rList_tp_eq S lam

theorem paramTable_d_eq {S : LevelledSetup} {lam r : ℕ}
    (hr : r ∈ (S.paramTable lam).Rlist) :
    lookupParam (S.paramTable lam) (S.paramTable lam).d r = (S.tp lam).d r := by
  rw [show (S.paramTable lam).d = (S.paramTable lam).Rlist.map (S.tp lam).d by
    simp only [LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams]]
  exact lookupParam_eq hr

theorem paramTable_W_eq {S : LevelledSetup} {lam r : ℕ}
    (hr : r ∈ (S.paramTable lam).Rlist) :
    lookupParam (S.paramTable lam) (S.paramTable lam).W r = (S.tp lam).W r := by
  rw [show (S.paramTable lam).W = (S.paramTable lam).Rlist.map (S.tp lam).W by
    simp only [LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams]]
  exact lookupParam_eq hr

theorem paramTable_P_pos {S : LevelledSetup} {lam P : ℕ}
    (hP : P ∈ (S.paramTable lam).Plist) : 0 < P := by
  change P ∈ (params S.alpha S.theta S.delta' lam).Plist at hP
  rw [Sanity.Params.Plist_eq] at hP
  exact (List.mem_filter.mp ((Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist.subset hP)).2
    |> of_decide_eq_true |> Nat.Prime.pos

theorem paramTable_R_pos {S : LevelledSetup} {lam r : ℕ}
    (hr : r ∈ (S.paramTable lam).Rlist) : 0 < r := by
  simp only [LevelledSetup.paramTable, LevelledSetup.prm, Sanity.Params.Rlist_eq] at hr
  have he := (List.mem_filter.mp ((Sanity.Params.takeUntilProductExceeds_prefix _ _).sublist.subset hr)).1
  have hle := (List.mem_range'_1.mp he).1
  omega

/-- The triples of one read, with the loop limits read in unary from the supplied budget. -/
def cappedVarTriplesOf (cap d r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (min cap d)).flatMap fun j =>
    (List.range (min cap (r - 1))).map fun a => (r, j, 1 + a)

/-- The variable order shared by monomial and coin enumeration. -/
def cappedVarTriples (p : ParamTable) (cap : ℕ) : List (ℕ × ℕ × ℕ) :=
  p.Rlist.flatMap fun r => cappedVarTriplesOf cap (lookupParam p p.d r) r

/-- The coin-array order, first by checksum prime and then by variable. -/
def cappedCoinKeys (p : ParamTable) (cap : ℕ) : List (ℕ × ℕ × (ℕ × ℕ × ℕ)) :=
  p.Plist.flatMap fun P => (cappedVarTriples p cap).map fun v => (P, v.1, v)

private theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (by simp)

theorem paramTable_sufficient_budget (p : ParamTable) :
    4 * p.t ≤ decPolyBudget p ∧ p.T + 1 ≤ decPolyBudget p ∧ p.J ≤ decPolyBudget p ∧
      (∀ P ∈ p.Plist, P ≤ decPolyBudget p) ∧
      (∀ r ∈ p.Rlist, r ≤ decPolyBudget p) ∧
      (∀ d ∈ p.d, d ≤ decPolyBudget p) ∧ (∀ W ∈ p.W, 2 * W + 1 ≤ decPolyBudget p) := by
  unfold decPolyBudget
  refine ⟨by omega, by omega, by omega, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;>
    have := le_sum_of_mem h <;> omega

theorem cappedVarTriplesOf_eq {S : LevelledSetup} {lam r : ℕ}
    (hr : r ∈ (S.paramTable lam).Rlist) :
    cappedVarTriplesOf (decPolyBudget (S.paramTable lam))
      (lookupParam (S.paramTable lam) (S.paramTable lam).d r) r = varTriplesOf (S.tp lam) r := by
  have hb := paramTable_sufficient_budget (S.paramTable lam)
  have hd : (S.tp lam).d r ∈ (S.paramTable lam).d := by
    simp only [LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams] at hr ⊢
    exact List.mem_map_of_mem (f := (S.prm lam).d) hr
  simp only [cappedVarTriplesOf, varTriplesOf, paramTable_d_eq hr,
    min_eq_right (hb.2.2.2.2.2.1 _ hd), min_eq_right ((Nat.sub_le _ _).trans (hb.2.2.2.2.1 _ hr))]
  congr 1
  funext j
  rw [List.range'_eq_map_range, List.map_map]
  rfl

theorem cappedVarTriples_eq (S : LevelledSetup) (lam : ℕ) :
    cappedVarTriples (S.paramTable lam) (decPolyBudget (S.paramTable lam)) = varTriples (S.tp lam) := by
  rw [cappedVarTriples, varTriples, tp_rList_eq]
  exact List.flatMap_congr fun _ hr => cappedVarTriplesOf_eq hr

theorem cappedCoinKeys_eq (S : LevelledSetup) (lam : ℕ) :
    cappedCoinKeys (S.paramTable lam) (decPolyBudget (S.paramTable lam)) = decCoinKeys (S.tp lam) := by
  rw [cappedCoinKeys, cappedVarTriples_eq, decCoinKeys, tp_pList_eq]
  apply List.flatMap_congr
  intro P _
  rw [varTriples, List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  apply List.map_congr_left
  intro v hv
  rw [varTriplesOf] at hv
  obtain ⟨j, _, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  rfl

/-- Binary encoding of variable triples. -/
abbrev encDecPolyTriple := LevelledHE.Lib.Security.encTransitionVariable

/-- Binary encoding of decryption-polynomial coin keys. -/
abbrev encDecPolyCoinKey : (ℕ × ℕ × (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encProd encNat (encProd encNat encDecPolyTriple)

@[fun_prop]
theorem lookupParam_polytime :
    ComputableInPolyTime (fun q : ParamTable × List ℕ × ℕ => lookupParam q.1 q.2.1 q.2.2)
      (encProd encParamTable (encProd (encList encNat) encNat)) encNat := by
  let e := encProd encParamTable (encProd (encList encNat) encNat)
  have hr : ComputableInPolyTime (fun q : ParamTable × List ℕ × ℕ => q.1.Rlist)
      e (encList encNat) := by polytime [e]
  have helem : ComputableInPolyTime (fun q : ParamTable × List ℕ × ℕ => q.2.2) e encNat :=
    ComputableInPolyTime.id'.snd'.snd'
  have hi := ComputableInPolyTime.idxOfWithInput hr helem
  exact ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'.snd'.fst'
    hi 0

/-- A binary range computed from a binary size and a unary cap. -/
theorem cappedRange_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ => List.range (min q.1 q.2))
      (encProd encUnary encNat) (encList encNat) :=
  ComputableInPolyTime.range_binary.comp ComputableInPolyTime.binary_min_unary

@[fun_prop]
theorem cappedVarTriplesOf_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => cappedVarTriplesOf q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encNat encNat)) (encList encDecPolyTriple) := by
  let e := encProd encUnary (encProd encNat encNat)
  have hj : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => List.range (min q.1 q.2.1))
      e (encList encNat) := cappedRange_polytime.comp
        (ComputableInPolyTime.id'.fst'.prod ComputableInPolyTime.id'.snd'.fst')
  have hlim : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.2 - 1))
      (encProd e encNat) (encProd encUnary encNat) := by polytime [e]
  have ha := cappedRange_polytime.comp hlim
  have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      (q.1.1.2.2, q.1.2, 1 + q.2)) (encProd (encProd e encNat) encNat) encDecPolyTriple := by
    polytime [e]
  have hmap := ComputableInPolyTime.mapWithInput (f := fun q a => (q.1.2.2, q.2, 1 + a)) ha hv
  exact ComputableInPolyTime.flatMapWithInput hj hmap

@[fun_prop]
theorem cappedVarTriples_polytime :
    ComputableInPolyTime (fun q : ParamTable × ℕ => cappedVarTriples q.1 q.2)
      (encProd encParamTable encUnary) (encList encDecPolyTriple) := by
  let e := encProd encParamTable encUnary
  have hr : ComputableInPolyTime (fun q : ParamTable × ℕ => q.1.Rlist) e (encList encNat) :=
    (by polytime : ComputableInPolyTime ParamTable.Rlist encParamTable (encList encNat)).comp
      (ComputableInPolyTime.fst encParamTable encUnary)
  have hdata : ComputableInPolyTime (fun q : (ParamTable × ℕ) × ℕ =>
      (q.1.2, lookupParam q.1.1 q.1.1.d q.2, q.2))
      (encProd e encNat) (encProd encUnary (encProd encNat encNat)) := by polytime [e]
  exact ComputableInPolyTime.flatMapWithInput hr (cappedVarTriplesOf_polytime.comp hdata)

@[fun_prop]
theorem cappedCoinKeys_polytime :
    ComputableInPolyTime (fun q : ParamTable × ℕ => cappedCoinKeys q.1 q.2)
      (encProd encParamTable encUnary) (encList encDecPolyCoinKey) := by
  let e := encProd encParamTable encUnary
  have hp : ComputableInPolyTime (fun q : ParamTable × ℕ => q.1.Plist) e (encList encNat) :=
    (by polytime : ComputableInPolyTime ParamTable.Plist encParamTable (encList encNat)).comp
      (ComputableInPolyTime.fst encParamTable encUnary)
  have hv := cappedVarTriples_polytime.comp (ComputableInPolyTime.fst e encNat)
  have hkey : ComputableInPolyTime (fun q : ((ParamTable × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
      (q.1.2, q.2.1, q.2)) (encProd (encProd e encNat) encDecPolyTriple) encDecPolyCoinKey := by
    let h := ComputableInPolyTime.id' (encIn := encProd (encProd e encNat) encDecPolyTriple)
    exact h.fst'.snd'.prod (h.snd'.fst'.prod h.snd')
  have hmap := ComputableInPolyTime.mapWithInput (f := fun q v => (q.2, v.1, v)) hv hkey
  exact ComputableInPolyTime.flatMapWithInput hp hmap

end LevelledHE.Lib.DecPolyMachineAlt

end
