module

public import LevelledHE.Lib.Efficiency.ParameterInput
public import LevelledHE.Lib.Efficiency.FieldBounds
public import LevelledHE.Lib.Efficiency.PrimeEndpoint
public import LevelledHE.Defs.SlotCost
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

/-! Prepare the modulus of each field draw in the frozen order of the lift coins.
Adapted from the first version's `Lib/Efficiency/CoinPreparation.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

theorem rList_tp_eq (S : LevelledSetup) (lam : ℕ) :
    rList (S.tp lam) = (S.prm lam).Rlist := by
  have hs : List.SortedLT (S.prm lam).Rlist :=
    (Sanity.Params.lists_sorted S.alpha S.theta S.delta' lam).2.sortedLT
  exact hs.sort_toFinset

theorem pList_tp_eq (S : LevelledSetup) (lam : ℕ) :
    pList (S.tp lam) = (S.prm lam).Plist := by
  have hs : List.SortedLT (S.prm lam).Plist :=
    (Sanity.Params.lists_sorted S.alpha S.theta S.delta' lam).1.sortedLT
  exact hs.sort_toFinset

private def readCoinCountFromTable (a : ParamTable × ℕ) : ℕ :=
  (4 * (a.1.nstar + a.1.Rlist.idxOf a.2) + 1) * (a.2 - 1)

private theorem polyTime_readCoinCountFromTable :
    ComputableInPolyTime readCoinCountFromTable (encProd encParamTable encNat) encNat := by
  let htab := ComputableInPolyTime.fst encParamTable encNat
  let hr := ComputableInPolyTime.snd encParamTable encNat
  have hidx := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.idxOfWithInput (encParamTable_Rlist_polyTime htab) hr)
  have hn := ComputableInPolyTime.binary_add' (encParamTable_nstar_polyTime htab) hidx
  have hd := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (.const 4) hn) (.const 1)
  exact ComputableInPolyTime.binary_mul' hd (ComputableInPolyTime.binary_sub' hr (.const 1))

private theorem readCoinCountFromTable_at (S : LevelledSetup) (lam r : ℕ) :
    readCoinCountFromTable (S.paramTable lam, r) = (S.tp lam).d r * (r - 1) := by
  simp only [readCoinCountFromTable, LevelledSetup.paramTable,
    LevelledSetup.tp, SchemeParams.toTransitionParams, SchemeParams.d, SchemeParams.n]

/-- Compute the lift-coin count of any natural modulus in binary. -/
theorem polyTime_readCoinCount (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × ℕ => (S.tp a.1).d a.2 * (a.2 - 1))
      (encProd encUnary encNat) encNat := by
  have h := polyTime_readCoinCountFromTable.comp
    ((htable.comp (ComputableInPolyTime.fst encUnary encNat)).prod
      (ComputableInPolyTime.snd encUnary encNat))
  exact h.of_enc_eq fun ⟨lam, r⟩ => congrArg encNat (readCoinCountFromTable_at S lam r).symm

/-- Upper bound on the number of coin requests in one read at a parameter prime. -/
noncomputable def readCoinCap (S : LevelledSetup) (lam : ℕ) : ℕ :=
  (4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1) * (2 * (S.prm lam).y')

theorem readCoinCount_le_cap (S : LevelledSetup) {lam r : ℕ} (hr : r ∈ (S.prm lam).Rlist) :
    (S.tp lam).d r * (r - 1) ≤ readCoinCap S lam := by
  have hr' : r < 2 * (S.prm lam).y' := Sanity.Params.Rlist_lt_two_y' _ _ _ _ _ hr
  exact Nat.mul_le_mul (d_le (S.prm lam) r) ((Nat.sub_le _ _).trans hr'.le)

theorem polynomiallyBounded_readCoinCap (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    PolynomiallyBounded (readCoinCap S) := by
  let c := PolynomiallyBounded.const
  exact ((((c 4).mul ((polynomiallyBounded_nstar S).add
    (polynomiallyBounded_Rlist_length S))).add (c 1))).mul
      ((c 2).mul (polynomiallyBounded_y' S hθ))

private theorem polyTime_unaryPowSucc (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => (n + 1) ^ d) encUnary encUnary := by
  induction d with
  | zero => simpa only [pow_zero] using
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
  | succ d ih =>
    have h : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' .id' (.const 1)
    simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih h

private abbrev encCappedTable := encProd encUnary encParamTable

private def cappedReadModuli (a : (ℕ × ParamTable) × ℕ) : List ℕ :=
  List.replicate (min a.1.1 (readCoinCountFromTable (a.1.2, a.2))) a.2

private theorem polyTime_cappedReadModuli :
    ComputableInPolyTime cappedReadModuli (encProd encCappedTable encNat) (encList encNat) := by
  have h := ComputableInPolyTime.id' (encIn := encProd encCappedTable encNat)
  exact ComputableInPolyTime.replicate
    (ComputableInPolyTime.binary_min_unary' h.fst'.fst'
      (polyTime_readCoinCountFromTable.comp (h.fst'.snd'.prod h.snd')))
    h.snd'

private def decCoinModuliFromTable (a : ℕ × ParamTable) : List ℕ :=
  a.2.Plist.flatMap fun _ => a.2.Rlist.flatMap fun r => cappedReadModuli (a, r)

private theorem polyTime_decCoinModuliFromTable :
    ComputableInPolyTime decCoinModuliFromTable encCappedTable (encList encNat) := by
  have ha := ComputableInPolyTime.id' (encIn := encCappedTable)
  have hblock := ComputableInPolyTime.flatMapWith polyTime_cappedReadModuli ha
    (encParamTable_Rlist_polyTime ha.snd')
  exact ComputableInPolyTime.flatMapWith (hblock.comp (ComputableInPolyTime.fst encCappedTable encNat))
    ha (encParamTable_Plist_polyTime ha.snd')

private theorem decCoinModuli_eq (π : TransitionParams) :
    (decCoinKeys π).map (fun k => k.2.1) =
      (pList π).flatMap fun _ =>
        (rList π).flatMap fun r => List.replicate (π.d r * (r - 1)) r := by
  simp only [decCoinKeys, List.map_flatMap, List.map_map, Function.comp_def,
    List.map_const', length_varTriplesOf]

private theorem decCoinModuliFromTable_at (S : LevelledSetup) (lam cap : ℕ)
    (hcap : readCoinCap S lam ≤ cap) :
    decCoinModuliFromTable (cap, S.paramTable lam) = (decCoinKeys (S.tp lam)).map (fun k => k.2.1) := by
  rw [decCoinModuli_eq, pList_tp_eq, rList_tp_eq]
  have hP : (S.paramTable lam).Plist = (S.prm lam).Plist := by
    simp only [LevelledSetup.paramTable]
  have hR : (S.paramTable lam).Rlist = (S.prm lam).Rlist := by
    simp only [LevelledSetup.paramTable]
  simp only [decCoinModuliFromTable, hP, hR]
  apply List.flatMap_congr
  intro P hP
  apply List.flatMap_congr
  intro r hr
  dsimp only [cappedReadModuli]
  rw [readCoinCountFromTable_at, Nat.min_eq_right ((readCoinCount_le_cap S hr).trans hcap)]

theorem polyTime_decCoinModuli (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (decCoinKeys (S.tp lam)).map
      (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1)) encUnary (encList encNat) := by
  obtain ⟨c, d, hbound⟩ := polynomiallyBounded_iff_le.mp (polynomiallyBounded_readCoinCap S hθ)
  have hcap : ComputableInPolyTime (fun lam => c * (lam + 1) ^ d) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const c) (polyTime_unaryPowSucc d)
  have h := polyTime_decCoinModuliFromTable.comp (hcap.prod htable)
  exact h.of_enc_eq fun lam => congrArg (encList encNat)
    (decCoinModuliFromTable_at S lam _ (hbound lam)).symm

theorem isPPTOn_drawDecCoinList (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encUnary (encList encNat) (fun lam => (drawDecCoinList (S.tp lam)).run) := by
  let prepare (lam : ℕ) : ℕ × List ℕ :=
    ((S.prm lam).t, (decCoinKeys (S.tp lam)).map (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1))
  have hprep : ComputableInPolyTime prepare encUnary (encProd encUnary (encList encNat)) :=
    (unary_t_at_lambda S htable).prod (polyTime_decCoinModuli S hθ htable)
  refine (isPPTOn_drawFieldList.preprocess (prepare := prepare) hprep).congr fun lam => ?_
  simp only [prepare, drawDecCoinList, List.mapM_map]
  rfl

theorem polyTime_zeroCoinList (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => zeroCoinList (S.tp lam)) encUnary (encList encNat) := by
  have hz : ComputableInPolyTime
      (fun lam => ((decCoinKeys (S.tp lam)).map
        (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1)).map fun _ => (0 : ℕ))
      encUnary (encList encNat) :=
    ComputableInPolyTime.mapWithInput (polyTime_decCoinModuli S hθ htable)
      (f := fun (_ _ : ℕ) => (0 : ℕ))
      (ComputableInPolyTime.const (encOut := encNat) 0)
  exact hz.of_enc_eq fun lam => by simp only [zeroCoinList, List.map_map, Function.comp_def]

end LevelledHE.Lib.Efficiency

end
