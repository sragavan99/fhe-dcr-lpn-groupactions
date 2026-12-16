module

public import LevelledHE.Lib.ReadMachineAlt.Rows
public import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Efficiency.CoinPreparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-! Extract the data for an exact lifted read from the parameter table and input.
Adapted from the first version’s `Lib/EfficiencyAlt/ReadMachinePrepare.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency

/-- The mask width from the table, using the list length as the rank for an absent modulus. -/
@[no_expose] def tableReadDimension (T : ParamTable) (r : ℕ) : ℕ :=
  4 * (T.nstar + T.Rlist.idxOf r) + 1

private theorem tableReadDimension_le (T : ParamTable) (r : ℕ) :
    tableReadDimension T r ≤ 4 * (T.nstar + T.Rlist.length) + 1 := by
  have hi : T.Rlist.idxOf r ≤ T.Rlist.length := List.idxOf_le_length
  unfold tableReadDimension
  omega

private theorem tableReadDimension_at_table (S : LevelledSetup) (lam r : ℕ) :
    tableReadDimension (S.paramTable lam) r = (S.prm lam).d r := by
  simp only [tableReadDimension, LevelledSetup.paramTable, SchemeParams.d, SchemeParams.n]

/-- A binary budget for the read width, indices, and one enumeration of the dictionary.
The half-width is computed after the modulus is available in unary. -/
def tableReadBudget (T : ParamTable) (r : ℕ) : ℕ :=
  4 * T.t + (4 * (T.nstar + T.Rlist.length) + 1) + T.J + r

theorem tableReadBudget_bounds (T : ParamTable) (r : ℕ) :
    4 * T.t ≤ tableReadBudget T r ∧
    4 * (T.nstar + T.Rlist.length) + 1 ≤ tableReadBudget T r ∧
    T.J ≤ tableReadBudget T r ∧ r ≤ tableReadBudget T r := by
  unfold tableReadBudget
  omega

private abbrev encTableModulus : ParamTable × ℕ ↪ List Bool := encProd encParamTable encNat

theorem polytime_tableReadBudget :
    ComputableInPolyTime (fun p : ParamTable × ℕ => tableReadBudget p.1 p.2)
      (encProd encParamTable encNat) encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encTableModulus)
  have ht := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
    (encParamTable_t_polyTime hp.fst')
  have hd := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_add' (encParamTable_nstar_polyTime hp.fst')
        (ComputableInPolyTime.length_list_binary' (encParamTable_Rlist_polyTime hp.fst'))))
    (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' ht hd)
      (encParamTable_J_polyTime hp.fst')) hp.snd'

private theorem polytime_tableReadDimension :
    ComputableInPolyTime (fun p : ParamTable × ℕ => tableReadDimension p.1 p.2)
      encTableModulus encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encTableModulus)
  have hi := ComputableInPolyTime.idxOfWithInput (encParamTable_Rlist_polyTime hp.fst') hp.snd'
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_add' (encParamTable_nstar_polyTime hp.fst')
        (ComputableInPolyTime.unary_to_binary.comp hi)))
    (ComputableInPolyTime.const 1)

private def boundedTableVarTriplesOf (T : ParamTable) (cap r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (min cap (tableReadDimension T r))).flatMap fun j =>
    (List.range (min cap (r - 1))).map fun a => (r, j, 1 + a)

private theorem boundedTableVarTriplesOf_eq (S : LevelledSetup) (lam cap r : ℕ)
    (hd : tableReadDimension (S.paramTable lam) r ≤ cap) (hr : r ≤ cap) :
    boundedTableVarTriplesOf (S.paramTable lam) cap r = varTriplesOf (S.tp lam) r := by
  have hDim : tableReadDimension (S.paramTable lam) r = (S.tp lam).d r :=
    tableReadDimension_at_table S lam r
  rw [boundedTableVarTriplesOf, Nat.min_eq_right hd]
  simp only [Nat.min_eq_right ((Nat.sub_le r 1).trans hr), varTriplesOf, hDim, List.range'_eq_map_range,
    List.map_map, Function.comp_def]

private abbrev encTableCap : ParamTable × ℕ ↪ List Bool := encProd encParamTable encUnary

private theorem polytime_boundedTableVarTriplesOf :
    ComputableInPolyTime
      (fun p : (ParamTable × ℕ) × ℕ => boundedTableVarTriplesOf p.1.1 p.1.2 p.2)
      (encProd encTableCap encNat) (encList encReadTriple) := by
  let e := encProd encTableCap encNat
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hd := polytime_tableReadDimension.comp (hp.fst'.fst'.prod hp.snd')
  have hj := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.binary_min_unary' hp.fst'.snd' hd)
  have hrow : ComputableInPolyTime
      (fun p : ((ParamTable × ℕ) × ℕ) × ℕ =>
        (List.range (min p.1.1.2 (p.1.2 - 1))).map fun a => (p.1.2, p.2, 1 + a))
      (encProd e encUnary) (encList encReadTriple) := by
    let ej := encProd e encUnary
    have h := ComputableInPolyTime.id' (encIn := ej)
    have hlen := ComputableInPolyTime.binary_sub' h.fst'.snd' (ComputableInPolyTime.const 1)
    have ha := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.binary_min_unary' h.fst'.fst'.snd' hlen)
    have hterm : ComputableInPolyTime
        (fun p : (((ParamTable × ℕ) × ℕ) × ℕ) × ℕ => (p.1.1.2, p.1.2, 1 + p.2))
        (encProd ej encUnary) encReadTriple := by
      have q := ComputableInPolyTime.id' (encIn := encProd ej encUnary)
      exact q.fst'.fst'.snd'.prod
        ((ComputableInPolyTime.unary_to_binary.comp q.fst'.snd').prod
          (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.unary_to_binary.comp q.snd')))
    exact ComputableInPolyTime.mapWithInput
      (f := fun p a => (p.1.2, p.2, 1 + a)) ha hterm
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun p j => (List.range (min p.1.2 (p.2 - 1))).map fun a => (p.2, j, 1 + a))
    hj hrow

abbrev ReadArgs := ℕ × TransitionData × ℕ × List ℕ × List ℕ

/-- Pack the security parameter, table, and cap with the arguments of a read. -/
abbrev encPrepareReadInput :
    (ℕ × ParamTable × ℕ) × TransitionData × ℕ × List ℕ × List ℕ ↪ List Bool :=
  encProd (encProd encUnary (encProd encParamTable encUnary)) (encProd encTransitionData (encProd encNat
    (encProd (encList encNat) (encList encNat))))

/-- Select the affine form, and extend the cap to cover Newton interpolation. -/
@[no_expose] def prepareRead
    (rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))) (halfWidth : ℕ × ℕ → ℕ)
    (p : (ℕ × ParamTable × ℕ) × TransitionData × ℕ × List ℕ × List ℕ) : ReadMachineData :=
  let ((lam, T, cap), d, r, omega, coins) := p
  let index := T.Rlist.idxOf r
  let affine : ReadAffineData :=
    ⟨4 * T.t, r, d.A.getD index [], d.y.getD index [], omega, coins,
      boundedTableVarTriplesOf T cap r⟩
  let W := halfWidth (lam, min cap r)
  ⟨affine, cap + (2 * W + 1), W, rows (lam, cap)⟩

theorem polytime_prepareRead {rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))} {halfWidth : ℕ × ℕ → ℕ}
    (hrows : ComputableInPolyTime rows (encProd encUnary encUnary) (encList (encList encReadTriple)))
    (hhalfWidth : ComputableInPolyTime halfWidth (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (prepareRead rows halfWidth) encPrepareReadInput encReadMachineData := by
  let hp := ComputableInPolyTime.id' (encIn := encPrepareReadInput)
  have hn := hp.fst'.fst'
  have hT := hp.fst'.snd'.fst'
  have hcap := hp.fst'.snd'.snd'
  have hR := encParamTable_Rlist_polyTime hT
  have hr := hp.snd'.snd'.fst'
  have hd := hp.snd'.fst'
  have hi := ComputableInPolyTime.idxOfWithInput hR hr
  have hA := (ComputableInPolyTime.listGetD (encA := encList (encList encNat)) []).comp
    ((encTransitionData_A_polyTime hd).prod hi)
  have hy := (ComputableInPolyTime.listGetD (encA := encList encNat) []).comp
    ((encTransitionData_y_polyTime hd).prod hi)
  have hw := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
    (encParamTable_t_polyTime hT)
  have hkeys := polytime_boundedTableVarTriplesOf.comp ((hT.prod hcap).prod hr)
  have ha := encReadAffineData_mk_polyTime hw hr hA hy hp.snd'.snd'.snd'.fst'
    hp.snd'.snd'.snd'.snd' hkeys
  have hW := hhalfWidth.comp (hn.prod (ComputableInPolyTime.binary_min_unary' hcap hr))
  have hcap' := ComputableInPolyTime.unary_add' hcap
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hW)
      (ComputableInPolyTime.const 1))
  exact encReadMachineData_mk_polyTime ha hcap'
    (ComputableInPolyTime.unary_to_binary.comp hW) (hrows.comp (hn.prod hcap))

private theorem prepareRead_eq
    (π : TransitionParams) (lam : ℕ) (T : ParamTable) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) (cap : ℕ)
    (rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))) (W : ℕ × ℕ → ℕ)
    (hr : r ≤ cap) (hR : rList π = T.Rlist) (ht : T.t = π.t)
    (hkeys : boundedTableVarTriplesOf T cap r = varTriplesOf π r) :
    prepareRead rows W ((lam, T, cap), d, r, omega, coins) =
      ⟨readAffineData π d r omega coins, cap + (2 * W (lam, r) + 1), W (lam, r), rows (lam, cap)⟩ := by
  simp only [prepareRead, readAffineData, Nat.min_eq_right hr, hkeys, hR, ht]

theorem prepareRead_at_table (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) {cap : ℕ} (hc : tableReadBudget (S.paramTable lam) r ≤ cap)
    (rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))) (hrows : rows (lam, cap) = dictionaryRows (S.tp lam)) :
    prepareRead rows (fun a => (S.tp a.1).W a.2) ((lam, S.paramTable lam, cap), d, r, omega, coins) =
      ⟨readAffineData (S.tp lam) d r omega coins, cap + (2 * (S.tp lam).W r + 1),
        (S.tp lam).W r, dictionaryRows (S.tp lam)⟩ := by
  let T := S.paramTable lam
  let n := tableReadBudget T r
  have hBudget : n ≤ cap := hc
  obtain ⟨_, hDim, _, hModulus⟩ := tableReadBudget_bounds T r
  change r ≤ n at hModulus
  change 4 * (T.nstar + T.Rlist.length) + 1 ≤ n at hDim
  have hr := hModulus.trans hBudget
  have hd : tableReadDimension T r ≤ cap :=
    (tableReadDimension_le T r).trans (hDim.trans hBudget)
  have hkeys : boundedTableVarTriplesOf T cap r = varTriplesOf (S.tp lam) r :=
    boundedTableVarTriplesOf_eq S lam cap r hd hr
  have hR : rList (S.tp lam) = T.Rlist := by
    simpa only [T, LevelledSetup.paramTable] using rList_tp_eq S lam
  have ht : T.t = (S.tp lam).t := by
    simp only [T, LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams]
  let W := fun a : ℕ × ℕ => (S.tp a.1).W a.2
  change prepareRead rows W ((lam, T, cap), d, r, omega, coins) =
    ⟨readAffineData (S.tp lam) d r omega coins, cap + (2 * W (lam, r) + 1),
      W (lam, r), dictionaryRows (S.tp lam)⟩
  calc
    _ = ⟨readAffineData (S.tp lam) d r omega coins, cap + (2 * W (lam, r) + 1),
        W (lam, r), rows (lam, cap)⟩ :=
      prepareRead_eq (S.tp lam) lam T d r omega coins cap rows W hr hR ht hkeys
    _ = _ := congrArg (ReadMachineData.mk (readAffineData (S.tp lam) d r omega coins)
      (cap + (2 * W (lam, r) + 1)) (W (lam, r))) hrows

end LevelledHE.Lib.ReadMachineAlt

end
