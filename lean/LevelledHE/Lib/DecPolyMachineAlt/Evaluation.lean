module

public import LevelledHE.Lib.DecPolyMachineAlt.Data
public import LevelledHE.Lib.ReadMachineAlt.Affine
public import LevelledHE.Lib.ReadMachineAlt.Residue
public import LevelledHE.Lib.TransitionAlt.ChecksumMachine
import LevelledHE.Lib.Efficiency.MonomialStructure
import LevelledHE.Sanity.Transition
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-! Budgeted Boolean evaluation of a decryption polynomial with the revised representatives.
Adapted from the first version’s `Lib/EfficiencyAlt/DecPolyMachineEval.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.DecPolyMachineAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency LevelledHE.Lib.TransitionAlt LevelledHE.Lib.ReadMachineAlt

/-- The decryption-polynomial input after the parameter table and unary budget have been computed. -/
structure DecPolyData where
  params : ParamTable
  key : TransitionData
  c : ℕ
  coins : List ℕ
  cap : ℕ

enc_structure encDecPolyData : DecPolyData where
  params : encParamTable,
  key : encTransitionData,
  c : encNat,
  coins : (encList encNat),
  cap : encUnary

/-- The data for one lifted read, with coins projected out in the corresponding block order. -/
def decReadAffineData (a : DecPolyData) (P r : ℕ) : ReadAffineData :=
  let vars := cappedVarTriplesOf a.cap (lookupParam a.params a.params.d r) r
  let idx := a.params.Rlist.idxOf r
  let keys := cappedCoinKeys a.params a.cap
  ⟨4 * a.params.t, r, a.key.A.getD idx [], a.key.y.getD idx [],
    checksumWeightsNat a.cap a.params.t a.key.N a.c (min a.cap P) a.params.Plist,
    vars.map (fun v => a.coins.getD (keys.idxOf (P, r, v)) 0), vars⟩

private theorem decReadAffineData_polytime :
    ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ => decReadAffineData q.1 q.2.1 q.2.2)
      (encProd encDecPolyData (encProd encNat encNat)) encReadAffineData := by
  let e := encProd encDecPolyData (encProd encNat encNat)
  have hvars : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ =>
      cappedVarTriplesOf q.1.cap (lookupParam q.1.params q.1.params.d q.2.2) q.2.2)
      e (encList encDecPolyTriple) := by polytime [e]
  have hkeys : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ =>
      cappedCoinKeys q.1.params q.1.cap) e (encList encDecPolyCoinKey) := by polytime [e]
  have hlocal : ComputableInPolyTime (fun q : (DecPolyData × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      q.1.1.coins.getD ((cappedCoinKeys q.1.1.params q.1.1.cap).idxOf (q.1.2.1, q.1.2.2, q.2)) 0)
      (encProd e encDecPolyTriple) (encNat) := by
    have hkeys' := hkeys.comp (ComputableInPolyTime.fst e encDecPolyTriple)
    have hkey : ComputableInPolyTime (fun q : (DecPolyData × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        (q.1.2.1, q.1.2.2, q.2)) (encProd e encDecPolyTriple) encDecPolyCoinKey := by polytime [e]
    exact ComputableInPolyTime.listGetDWithInput (by polytime [e])
      (ComputableInPolyTime.idxOfWithInput hkeys' hkey) 0
  have hcoins := ComputableInPolyTime.mapWithInput
    (f := fun q v => q.1.coins.getD ((cappedCoinKeys q.1.params q.1.cap).idxOf (q.2.1, q.2.2, v)) 0)
    hvars hlocal
  have hRlist : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ => q.1.params.Rlist)
      e (encList encNat) := by polytime [e]
  have hr : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ => q.2.2) e encNat :=
    ComputableInPolyTime.id'.snd'.snd'
  have hi := ComputableInPolyTime.idxOfWithInput hRlist hr
  have hA : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ =>
      q.1.key.A.getD (q.1.params.Rlist.idxOf q.2.2) []) e (encList (encList encNat)) :=
    ComputableInPolyTime.listGetDWithInput (by polytime [e]) hi []
  have hy : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ =>
      q.1.key.y.getD (q.1.params.Rlist.idxOf q.2.2) []) e (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (by polytime [e]) hi []
  have hw : ComputableInPolyTime (fun q : DecPolyData × ℕ × ℕ =>
      checksumWeightsNat q.1.cap q.1.params.t q.1.key.N q.1.c (min q.1.cap q.2.1) q.1.params.Plist)
      e (encList encNat) := by
    let h := ComputableInPolyTime.id' (encIn := e)
    have hpt := encDecPolyData_params_polyTime h.fst'
    have hcap := encDecPolyData_cap_polyTime h.fst'
    have ht := encParamTable_t_polyTime hpt
    have hN := encTransitionData_N_polyTime (encDecPolyData_key_polyTime h.fst')
    have hc := encDecPolyData_c_polyTime h.fst'
    have hP := ComputableInPolyTime.binary_min_unary' hcap h.snd'.fst'
    have hPrimes := encParamTable_Plist_polyTime hpt
    exact checksumWeightsNat_polytime.comp (hcap.prod (ht.prod (hN.prod (hc.prod (hP.prod hPrimes)))))
  have ht := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
    (encParamTable_t_polyTime (encDecPolyData_params_polyTime
      (ComputableInPolyTime.fst encDecPolyData (encProd encNat encNat))))
  exact encReadAffineData_mk_polyTime ht hr hA hy hw hcoins hvars

/-- Evaluate the Newton residue factor at a Boolean point supplied by its active variables. -/
def decResidueEval (a : DecPolyData) (I : List (ℕ × ℕ × ℕ)) (P s r : ℕ) : ℤ :=
  boundedResidueValue r (s % r) (lookupParam a.params a.params.W r)
    (boundedReadAffineEval (decReadAffineData a P r) a.cap I) a.cap

abbrev encDecPolyPoint : (DecPolyData × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encProd encDecPolyData (encList encDecPolyTriple)

@[fun_prop]
private theorem decResidueEval_polytime :
    ComputableInPolyTime (fun q : ((DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ × ℕ) × ℕ =>
      decResidueEval q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encDecPolyPoint (encProd encNat encNat)) encNat) encIntBin := by
  let e := encProd (encProd encDecPolyPoint (encProd encNat encNat)) encNat
  let h := ComputableInPolyTime.id' (encIn := e)
  have hdata := h.fst'.fst'.fst'
  have hr := h.snd'
  have hs := ComputableInPolyTime.binary_mod' h.fst'.snd'.snd' hr
  have hP := h.fst'.snd'.fst'
  have hparams := encDecPolyData_params_polyTime hdata
  have hcap := encDecPolyData_cap_polyTime hdata
  have hW := lookupParam_polytime.comp (hparams.prod ((encParamTable_W_polyTime hparams).prod hr))
  have ha := decReadAffineData_polytime.comp (hdata.prod (hP.prod hr))
  have heval := polytime_boundedReadAffineEval.comp ((ha.prod hcap).prod h.fst'.fst'.snd')
  exact polytime_boundedResidueValue.comp (hr.prod (hs.prod (hW.prod (heval.prod hcap))))

/-- Evaluate the contribution of one checksum at one checksum prime. -/
def decBetaTerm (a : DecPolyData) (I : List (ℕ × ℕ × ℕ)) (P s : ℕ) : ℤ :=
  (tabNat a.params.Q a.key.N (min a.cap P) s : ℤ) *
    (a.params.Rlist.map (decResidueEval a I P s)).prod

attribute [local irreducible] decResidueEval

private theorem decBetaTerm_polytime :
    ComputableInPolyTime (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ × ℕ =>
      decBetaTerm q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd encDecPolyPoint (encProd encNat encNat)) encIntBin := by
  let e := encProd encDecPolyPoint (encProd encNat encNat)
  have hr : ComputableInPolyTime (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ × ℕ =>
      q.1.1.params.Rlist) e (encList encNat) := by polytime [e]
  have hprod := ComputableInPolyTime.intBin_prod.comp
    (ComputableInPolyTime.mapWithInput
      (f := fun q r => decResidueEval q.1.1 q.1.2 q.2.1 q.2.2 r)
      hr decResidueEval_polytime)
  have htab : ComputableInPolyTime (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ × ℕ =>
      tabNat q.1.1.params.Q q.1.1.key.N (min q.1.1.cap q.2.1) q.2.2)
      e encNat := by
    let h := ComputableInPolyTime.id' (encIn := e)
    have ha := h.fst'.fst'
    have hpt := encDecPolyData_params_polyTime ha
    have hQ := encParamTable_Q_polyTime hpt
    have hN := encTransitionData_N_polyTime (encDecPolyData_key_polyTime ha)
    have hP := ComputableInPolyTime.binary_min_unary' (encDecPolyData_cap_polyTime ha) h.snd'.fst'
    exact tabNat_polytime.comp (hQ.prod (hN.prod (hP.prod h.snd'.snd')))
  exact ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_natCast.comp htab) hprod

/-- Sum the checksum contributions for a single checksum prime. -/
def decBetaEval (a : DecPolyData) (I : List (ℕ × ℕ × ℕ)) (P : ℕ) : ℤ :=
  ((List.range (min a.cap (a.params.T + 1))).map (decBetaTerm a I P)).sum

attribute [local irreducible] decBetaTerm

set_option maxHeartbeats 600000 in
private theorem decBetaEval_polytime :
    ComputableInPolyTime (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ => decBetaEval q.1.1 q.1.2 q.2)
      (encProd encDecPolyPoint encNat) encIntBin := by
  let e := encProd encDecPolyPoint encNat
  have hlim : ComputableInPolyTime (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ =>
      (q.1.1.cap, q.1.1.params.T + 1)) e (encProd encUnary encNat) := by polytime [e]
  have hlist := cappedRange_polytime.comp hlim
  let h := ComputableInPolyTime.id' (encIn := encProd e encNat)
  have hterm : ComputableInPolyTime (fun q : ((DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ =>
      decBetaTerm q.1.1.1 q.1.1.2 q.1.2 q.2) (encProd e encNat) encIntBin := by
    exact decBetaTerm_polytime.comp (h.fst'.fst'.prod (h.fst'.snd'.prod h.snd'))
  have hmap : ComputableInPolyTime
      (fun q : (DecPolyData × List (ℕ × ℕ × ℕ)) × ℕ =>
        (List.range (min q.1.1.cap (q.1.1.params.T + 1))).map (decBetaTerm q.1.1 q.1.2 q.2))
      e (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (encB := encIntBin)
      (f := fun q s => decBetaTerm q.1.1 q.1.2 q.2 s) hlist hterm
  unfold decBetaEval
  exact ComputableInPolyTime.intBin_sum.comp hmap

/-- The Boolean evaluation oracle used by each alternating coefficient sum. -/
def decPolyEval (a : DecPolyData) (I : List (ℕ × ℕ × ℕ)) : ℤ :=
  (a.params.Plist.map (decBetaEval a I)).sum - (invNat a.params.Q (a.key.N ^ 2) : ℤ)

attribute [local irreducible] decBetaEval

set_option maxHeartbeats 600000 in
@[fun_prop]
theorem decPolyEval_polytime :
    ComputableInPolyTime (fun q : DecPolyData × List (ℕ × ℕ × ℕ) => decPolyEval q.1 q.2)
      encDecPolyPoint encIntBin := by
  have hp : ComputableInPolyTime (fun q : DecPolyData × List (ℕ × ℕ × ℕ) => q.1.params.Plist)
      encDecPolyPoint (encList encNat) := by polytime [encDecPolyPoint]
  have hmap : ComputableInPolyTime (fun q : DecPolyData × List (ℕ × ℕ × ℕ) =>
      q.1.params.Plist.map (decBetaEval q.1 q.2)) encDecPolyPoint (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (encB := encIntBin)
      (f := fun q P => decBetaEval q.1 q.2 P) hp decBetaEval_polytime
  have hsum := ComputableInPolyTime.intBin_sum.comp hmap
  have hinv : ComputableInPolyTime (fun q : DecPolyData × List (ℕ × ℕ × ℕ) =>
      invNat q.1.params.Q (q.1.key.N ^ 2)) encDecPolyPoint encNat := by
    let h := ComputableInPolyTime.id' (encIn := encDecPolyPoint)
    have hQ := encParamTable_Q_polyTime (encDecPolyData_params_polyTime h.fst')
    have hN := encTransitionData_N_polyTime (encDecPolyData_key_polyTime h.fst')
    exact invNat_polytime.comp (hQ.prod (ComputableInPolyTime.binary_pow' hN (ComputableInPolyTime.const 2)))
  exact ComputableInPolyTime.intBin_sub' hsum (ComputableInPolyTime.intBin_natCast.comp hinv)

open MvPolynomial

set_option maxRecDepth 3000

/-- Pair the typed input with the computed table and its unary budget. -/
noncomputable def decPolyDataAt (S : LevelledSetup)
    (x : ℕ × TransitionData × ℕ × List ℕ) (cap : ℕ) : DecPolyData :=
  ⟨S.paramTable x.1, x.2.1, x.2.2.1, x.2.2.2, cap⟩

private noncomputable def decLocalCoins (π : TransitionParams) (P r : ℕ) (coins : List ℕ) : List ℕ :=
  (varTriplesOf π r).map fun v => coins.getD ((decCoinKeys π).idxOf (P, r, v)) 0

private theorem readCoinsOf_decLocalCoins {π : TransitionParams} (P : π.P) (r : π.R)
    (coins : List ℕ) (v : Var π) (hv : v.r = (r : ℕ)) :
    readCoinsOf π r (decLocalCoins π P r coins) v = decCoinsOf π coins P r v := by
  have hmem : v.1 ∈ varTriplesOf π r := by
    obtain ⟨⟨r', j, x⟩, hv'⟩ := v
    have hj := (TransitionParams.mem_varSet.mp hv').2
    change r' = r.val at hv
    rw [mem_varTriplesOf]
    exact ⟨hv, hv ▸ hj.1, hj.2.1, hv ▸ hj.2.2⟩
  have hi := List.idxOf_lt_length_of_mem hmem
  apply Fin.ext
  rw [readCoinsOf, decCoinsOf, Fin.val_mk, Fin.val_mk, decLocalCoins,
    List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
    List.getElem_map, List.getElem_idxOf hi]

private theorem decReadAffineData_at (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (P r : ℕ) (hP : P ∈ (S.paramTable lam).Plist)
    (hr : r ∈ (S.paramTable lam).Rlist) :
    decReadAffineData
      (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))) P r =
      readAffineData (S.tp lam) d r
        (checksumWeightsNat (decPolyBudget (S.paramTable lam)) (S.tp lam).t d.N c P (S.paramTable lam).Plist)
        (decLocalCoins (S.tp lam) P r coins) := by
  have hp := (paramTable_sufficient_budget (S.paramTable lam)).2.2.2.1 P hP
  simp only [decReadAffineData, decPolyDataAt, cappedVarTriplesOf_eq hr, cappedCoinKeys_eq,
    min_eq_right hp, readAffineData, decLocalCoins, tp_rList_eq]
  rfl

private theorem decReadEval_at (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (P : (S.tp lam).P) (r : (S.tp lam).R)
    (I : List (Var (S.tp lam))) (hI : I.Nodup) :
    boundedReadAffineEval
        (decReadAffineData (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))) P r)
        (decPolyBudget (S.paramTable lam)) (I.map Subtype.val) =
      boolEval (indicatorPoint I.toFinset)
        (decRead (d.toPublic (S.tp lam)) (c : ZMod ((d.toPublic (S.tp lam)).N ^ 2)) P r (decCoinsOf (S.tp lam) coins)) := by
  have hP : (P : ℕ) ∈ (S.paramTable lam).Plist := by
    rw [← tp_pList_eq, pList, Finset.mem_sort]
    exact P.2
  have hr : (r : ℕ) ∈ (S.paramTable lam).Rlist := by
    rw [← tp_rList_eq, rList, Finset.mem_sort]
    exact r.2
  have ht : 4 * (S.tp lam).t ≤ decPolyBudget (S.paramTable lam) :=
    (paramTable_sufficient_budget (S.paramTable lam)).1
  rw [decReadAffineData_at S lam d c coins P r hP hr]
  rw [boundedReadAffineEval_eq (S.tp lam) d r
    (checksumWeightsNat (decPolyBudget (S.paramTable lam)) (S.tp lam).t d.N c P (S.paramTable lam).Plist)
    (decLocalCoins (S.tp lam) P r coins) ht hI]
  let π := S.tp lam
  let pub := d.toPublic π
  let c₀ : ZMod (pub.N ^ 2) := c
  let Wgt := checksumWeightsNat (decPolyBudget (S.paramTable lam)) π.t d.N c P (S.paramTable lam).Plist
  have hwgt (i : Fin (4 * π.t)) :
      Wgt.getD i 0 = checksumWeights π pub.N c₀ P i :=
    checksumWeightsNat_getD_eq π _ d.N c P (S.paramTable lam).Plist ht
      (paramTable_P_pos (S := S) (lam := lam) hP)
      ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' lam).1.imp Nat.ne_of_lt)
      (by rw [← tp_pList_eq, pList, Finset.sort_toFinset]) i
  have hω : (fun i : Fin (4 * π.t) => (Wgt.getD i 0 : ZMod r.val)) =
      (fun i : Fin (4 * π.t) => (checksumWeights π pub.N c₀ P i : ZMod r.val)) := by
    funext i
    exact congrArg (fun n : ℕ => (n : ZMod r.val)) (hwgt i)
  let z := indicatorPoint I.toFinset
  change boolEval z (liftedRead pub r (fun i => (Wgt.getD i 0 : ZMod r.val))
    (readCoinsOf π r (decLocalCoins π P r coins))) = boolEval z (decRead pub c₀ P r (decCoinsOf π coins))
  rw [hω]
  apply congrArg (boolEval z)
  unfold decRead liftedRead
  refine congrArg (fun q : MvPolynomial (Var π) ℤ => C _ + q) ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v.r = (r : ℕ)
  · have hc := readCoinsOf_decLocalCoins (π := S.tp lam) P r coins v hv
    simp only [π, dite_eq_left hv, hc]
  · simp only [dite_eq_right hv]

private theorem decResidueEval_at (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (P : (S.tp lam).P) (r : (S.tp lam).R) (s : ℕ)
    (I : List (Var (S.tp lam))) (hI : I.Nodup) :
    decResidueEval (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam)))
        (I.map Subtype.val) P s r =
      boolEval (indicatorPoint I.toFinset) (residuePoly (S.tp lam) r (s % r)
        (decRead (d.toPublic (S.tp lam)) (c : ZMod ((d.toPublic (S.tp lam)).N ^ 2)) P r (decCoinsOf (S.tp lam) coins))) := by
  have hr : (r : ℕ) ∈ (S.paramTable lam).Rlist := by
    rw [← tp_rList_eq, rList, Finset.mem_sort]
    exact r.2
  have hW : (S.tp lam).W r ∈ (S.paramTable lam).W := by
    simp only [LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams] at hr ⊢
    exact List.mem_map_of_mem (f := (S.prm lam).W) hr
  have hb := (paramTable_sufficient_budget (S.paramTable lam)).2.2.2.2.2.2 _ hW
  rw [decResidueEval, residuePoly, Sanity.Transition.boolEval_multilinearOf_eq]
  simp only [decPolyDataAt, paramTable_W_eq hr]
  change boundedResidueValue _ _ _ (boundedReadAffineEval
    (decReadAffineData (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))) P r)
    (decPolyBudget (S.paramTable lam)) (I.map Subtype.val)) _ = _
  rw [decReadEval_at S lam d c coins P r I hI, boundedResidueValue_eq _ _ _ _ hb]

private theorem decBetaEval_at (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (P : (S.tp lam).P)
    (I : List (Var (S.tp lam))) (hI : I.Nodup) :
    decBetaEval (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam)))
        (I.map Subtype.val) P =
      boolEval (indicatorPoint I.toFinset)
        (betaP (d.toPublic (S.tp lam)) (c : ZMod ((d.toPublic (S.tp lam)).N ^ 2)) P (decCoinsOf (S.tp lam) coins)) := by
  let a := decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))
  let π := S.tp lam
  let pub := d.toPublic π
  let u := decCoinsOf π coins
  let z := indicatorPoint I.toFinset
  have ht : π.T + 1 ≤ a.cap := (paramTable_sufficient_budget (S.paramTable lam)).2.1
  have hP : (P : ℕ) ∈ (S.paramTable lam).Plist := by
    rw [← tp_pList_eq, pList, Finset.mem_sort]
    exact P.2
  have hp := (paramTable_sufficient_budget (S.paramTable lam)).2.2.2.1 _ hP
  have hterm (s : ℕ) :
      decBetaTerm a (I.map Subtype.val) P s =
        (tab π d.N P s : ℤ) * ∏ r : π.R,
          boolEval z (residuePoly π r (s % r) (decRead pub (c : ZMod (pub.N ^ 2)) P r u)) := by
    let f (r : ℕ) := decResidueEval a (I.map Subtype.val) P s r
    have htab : tabNat π.Q d.N (min (decPolyBudget (S.paramTable lam)) P.val) s =
        tab π d.N P.val s :=
      (congrArg (fun n => tabNat π.Q d.N n s) (min_eq_right hp)).trans
        (tabNat_eq π d.N P.val s (paramTable_P_pos (S := S) (lam := lam) hP))
    have hlist : ((S.paramTable lam).Rlist.map f).prod = ∏ r : π.R, f r := by
      rw [← tp_rList_eq, rList]
      calc
        _ = ∏ r ∈ π.R.sort (· ≤ ·) |>.toFinset, f r :=
          (List.prod_toFinset f (Finset.sort_nodup π.R (· ≤ ·))).symm
        _ = _ := by rw [Finset.sort_toFinset, Finset.prod_coe_sort]
    have hterms : (∏ r : π.R, f r) = ∏ r : π.R,
        boolEval z (residuePoly π r (s % r) (decRead pub (c : ZMod (pub.N ^ 2)) P r u)) :=
      Finset.prod_congr rfl fun r _ => decResidueEval_at S lam d c coins P r s I hI
    unfold decBetaTerm
    have hQ' : a.params.Q = π.Q := by simp only [a, decPolyDataAt, LevelledSetup.paramTable, π]
    have htab' : tabNat a.params.Q a.key.N (min a.cap P.val) s = tab π d.N P.val s := by
      rw [hQ']
      exact htab
    have hprod : (a.params.Rlist.map f).prod = ∏ r : π.R,
        boolEval z (residuePoly π r (s % r) (decRead pub (c : ZMod (pub.N ^ 2)) P r u)) :=
      hlist.trans hterms
    exact congrArg₂ (· * ·) (congrArg (fun n : ℕ => (n : ℤ)) htab') hprod
  change decBetaEval a (I.map Subtype.val) P = boolEval z (betaP pub (c : ZMod (pub.N ^ 2)) P u)
  rw [decBetaEval]
  change ((List.range (min a.cap (π.T + 1))).map _).sum = _
  rw [min_eq_right ht]
  let f (s : ℕ) := decBetaTerm a (I.map Subtype.val) P s
  calc
    _ = (List.range (π.T + 1)).toFinset.sum f :=
      (List.sum_toFinset f List.nodup_range).symm
    _ = _ := by
      rw [List.toFinset_range]
      simp only [boolEval, betaP, map_sum, map_mul, eval_C, map_prod]
      exact Finset.sum_congr rfl fun s _ => hterm s

/-- The budgeted oracle gives the exact Boolean value on all typed inputs. -/
theorem decPolyEval_at (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (I : List (Var (S.tp lam))) (hI : I.Nodup) :
    decPolyEval (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam)))
        (I.map Subtype.val) =
      boolEval (indicatorPoint I.toFinset)
        (decPoly (d.toPublic (S.tp lam)) (c : ZMod ((d.toPublic (S.tp lam)).N ^ 2)) (decCoinsOf (S.tp lam) coins)) := by
  let π := S.tp lam
  let a := decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))
  simp only [decPolyEval, boolEval, decPoly, map_sub, map_sum, eval_C]
  change (((S.paramTable lam).Plist.map (decBetaEval a (I.map Subtype.val))).sum -
    (invNat π.Q (d.N ^ 2) : ℤ)) = _
  let f (P : ℕ) := decBetaEval a (I.map Subtype.val) P
  have hlist : ((S.paramTable lam).Plist.map f).sum = ∑ P : π.P, f P := by
    rw [← tp_pList_eq, pList]
    calc
      _ = ∑ P ∈ π.P.sort (· ≤ ·) |>.toFinset, f P :=
        (List.sum_toFinset f (Finset.sort_nodup π.P (· ≤ ·))).symm
      _ = _ := by rw [Finset.sort_toFinset, Finset.sum_coe_sort]
  have hsum : (∑ P : π.P, f P) = ∑ P : π.P, boolEval (indicatorPoint I.toFinset)
      (betaP (d.toPublic π) (c : ZMod ((d.toPublic π).N ^ 2)) P (decCoinsOf π coins)) :=
    Finset.sum_congr rfl fun P _ => decBetaEval_at S lam d c coins P I hI
  rw [hlist, hsum, invNat_eq]
  simp only [boolEval, π]
  rfl

end LevelledHE.Lib.DecPolyMachineAlt

end
