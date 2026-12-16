module

public import LevelledHE.Lib.Evidence.AcyclicPaillier
public import LevelledHE.Statements.lem_mask_hybrid
import LevelledHE.Sanity.Amend.Acyclic
import LevelledHE.Sanity.Hybrids
import LevelledHE.Sanity.Levelled
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.Efficiency.FieldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Finset.Max

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime Security
open scoped NNReal Matrix

private noncomputable abbrev maskAuxWidth (S : LevelledSetup) (n : ℕ) :=
  4 * (S.prm n).t + acyclicFieldsWidthBound S n

private noncomputable abbrev MaskAux (S : LevelledSetup) (n : ℕ) :=
  BoundedWord (maskAuxWidth S n) × (BoundedWord (maskAuxWidth S n) × (Fin (4 * (S.prm n).t) → Bool))

private def maskReplayRow (width : ℕ) (leading trailing : List Bool) (row : MaskOutput) : List Bool :=
  leading ++ (row.1.flatten ++ row.2).flatMap (writeBits width) ++ trailing

private noncomputable def maskExpBits (P : SchemeParams) (N : ℕ) (i : ℕ) : Bool :=
  (decExp N P.toTransitionParams.Q).testBit i

private noncomputable def mkMaskAux (S : LevelledSetup) (n N c : ℕ)
    (preFields postFields : List ℕ) (preRows postRows : List MaskOutput) : MaskAux S n :=
  let w := 4 * (S.prm n).t
  (toBoundedWord (maskAuxWidth S n) (writeBits w N ++ acyclicFieldsWord preFields preRows),
    toBoundedWord (maskAuxWidth S n) (acyclicFieldsWord postFields postRows ++ writeBits w c),
    fun i => maskExpBits (S.prm n) N i)

private noncomputable def acyclicMaskAuxLaw (S : LevelledSetup) (n h : ℕ) (b : Bool) :
    PMF (MaskAux S n) :=
  let P := S.prm n
  let rs := rList (S.tp n)
  let preFields := rs.take h
  let postFields := rs.drop (h + 1)
  (dcrModulusLaw P.t).bind fun m =>
    (drawAcyclicRows P (fun _ => false) preFields preFields.length).exactEval.bind fun preRows =>
      (drawAcyclicRows P (maskExpBits P m.modulus) postFields 0).exactEval.bind fun postRows =>
        (drawCleanBit P.t m.modulus b).exactEval.map
          (fun c => mkMaskAux S n m.modulus c preFields postFields preRows postRows)

private abbrev MaskCoins (r k d : ℕ) :=
  Matrix (Fin k) (Fin d) (ZMod r) × ((Fin d → ZMod r) × (Fin k → ZMod r))

private noncomputable def maskCoins (r k d : ℕ) [NeZero r] (τ : ℝ) (w : ℕ) :
    PMF (MaskCoins r k d) :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A =>
    (cappedMask r τ d w).bind fun f =>
      (PMF.uniformOfFintype (Fin k → ZMod r)).map (fun u => (A, f, u))

private def maskResponse {r k d : ℕ} (kept : Bool) (shift : List ℕ) (coins : MaskCoins r k d) :
    Fin k → ZMod r :=
  if kept then coins.1 *ᵥ coins.2.1 + vecOfList r k shift else coins.2.2

private theorem maskOutputLaw_eq_coins (r k d : ℕ) [NeZero r] (τ : ℝ) (w : ℕ)
    (kept : Bool) (shift : List ℕ) :
    maskOutputLaw r k d τ w kept shift =
      (maskCoins r k d τ w).map (fun coins => maskOutputOfField r k d
        (coins.1, maskResponse kept shift coins)) := by
  cases kept
  · simp only [maskOutputLaw, maskCoins, PMF.map_bind, PMF.map_comp, Function.comp_def,
      maskResponse, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  · simp only [maskOutputLaw, maskCoins, PMF.map_bind, PMF.map_comp, Function.comp_def,
      maskResponse, ↓reduceIte]
    apply congrArg (PMF.bind _)
    funext A
    have h (f : Fin d → ZMod r) :
        (PMF.uniformOfFintype (Fin k → ZMod r)).map
          (fun _ => maskOutputOfField r k d (A, A *ᵥ f + vecOfList r k shift)) =
        PMF.pure (maskOutputOfField r k d (A, A *ᵥ f + vecOfList r k shift)) :=
      PMF.map_const _ _
    simp only [h]
    rfl

private noncomputable def shiftOfMaskAux {S : LevelledSetup} {n : ℕ} (z : MaskAux S n) : List ℕ :=
  List.ofFn (fun i => if z.2.2 i then 1 else 0)

private noncomputable def maskWordOfCoins (S : LevelledSetup) (n r : ℕ) (kept : Bool)
    (z : MaskAux S n) (coins : MaskCoins r (4 * (S.prm n).t) ((S.prm n).d r)) : List Bool :=
  maskReplayRow (Nat.clog 2 r) z.1.val z.2.1.val
    (maskOutputOfField r (4 * (S.prm n).t) ((S.prm n).d r)
      (coins.1, maskResponse kept (shiftOfMaskAux z) coins))

private theorem drawAcyclicRows_split (P : SchemeParams) (x : ℕ → Bool) (rs : List ℕ) (h : ℕ)
    (hh : h < rs.length) (kept : Bool) :
    drawAcyclicRows P x rs (h + (!kept).toNat) = (do
      let ls ← drawAcyclicRows P (fun _ => false) (rs.take h) (rs.take h).length
      let row ← drawAcyclicRow P (rs.getD h 3) x kept
      let tail ← drawAcyclicRows P x (rs.drop (h + 1)) 0
      pure (ls ++ row :: tail)) := by
  have hd : rs.drop h = rs.getD h 3 :: rs.drop (h + 1) := by
    rw [List.getD_eq_getElem _ _ hh]
    exact List.cons_getElem_drop_succ.symm
  have hlen : (rs.take h).length = h := by rw [List.length_take, Nat.min_eq_left hh.le]
  conv_lhs => rw [← List.take_append_drop h rs, drawAcyclicRows_append]
  rw [drawAcyclicRows_eq_of_length_le P x (fun _ => false) (rs.take h) (by omega), hd, hlen]
  cases kept <;>
    simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.add_zero,
      Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_sub,
      Nat.one_ne_zero, decide_false, decide_true, drawAcyclicRows, bind_assoc, pure_bind]

private theorem acyclicFieldsWord_split (rs : List ℕ) (h : ℕ) (hh : h < rs.length)
    {preRows postRows : List MaskOutput} (hpre : preRows.length = (rs.take h).length)
    (row : MaskOutput) :
    acyclicFieldsWord rs (preRows ++ row :: postRows) =
      acyclicFieldsWord (rs.take h) preRows ++ acyclicFieldWord (rs.getD h 3) row ++
        acyclicFieldsWord (rs.drop (h + 1)) postRows := by
  have hd : rs.drop h = rs.getD h 3 :: rs.drop (h + 1) := by
    rw [List.getD_eq_getElem _ _ hh]
    exact List.cons_getElem_drop_succ.symm
  conv_lhs => rw [← List.take_append_drop h rs, hd, acyclicFieldsWord_append _ _ _ _ hpre.symm]
  simp only [acyclicFieldsWord, List.zip_cons_cons, List.flatMap_cons, List.append_assoc]

private theorem maskAuxWord_replay (hs : Statements.lem_samplers) (S : LevelledSetup) (n : ℕ)
    (ht : S.Tests n) {h : ℕ} (hh : h < (rList (S.tp n)).length) (N c : ℕ)
    {preRows postRows : List MaskOutput}
    (hpre : preRows ∈ (drawAcyclicRows (S.prm n) (fun _ => false) ((rList (S.tp n)).take h)
      ((rList (S.tp n)).take h).length).exactEval.support)
    (hpost : postRows ∈ (drawAcyclicRows (S.prm n) (maskExpBits (S.prm n) N)
      ((rList (S.tp n)).drop (h + 1)) 0).exactEval.support)
    (row : MaskOutput) :
    let rs := rList (S.tp n)
    let z := mkMaskAux S n N c (rs.take h) (rs.drop (h + 1)) preRows postRows
    maskReplayRow (Nat.clog 2 (rs.getD h 3)) z.1.val z.2.1.val row =
      writeBits (4 * (S.prm n).t) N ++ acyclicFieldsWord rs (preRows ++ row :: postRows) ++
        writeBits (4 * (S.prm n).t) c := by
  let rs := rList (S.tp n)
  let P := S.prm n
  have hpreBound : (acyclicFieldsWord (rs.take h) preRows).length ≤ acyclicFieldsWidthBound S n :=
    (acyclicFieldsWord_length_le_of_mem hs S n ht (fun _ => false) (rs.take h) (rs.take h).length
      (fun _ hr => List.mem_of_mem_take hr) hpre).trans (Nat.mul_le_mul_right _
        ((List.length_take_le _ _).trans hh.le))
  have hpostBound : (acyclicFieldsWord (rs.drop (h + 1)) postRows).length ≤
      acyclicFieldsWidthBound S n :=
    (acyclicFieldsWord_length_le_of_mem hs S n ht (maskExpBits P N) (rs.drop (h + 1)) 0
      (fun _ hr => List.mem_of_mem_drop hr) hpost).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_drop]; exact Nat.sub_le _ _))
  have hleft : (writeBits (4 * P.t) N ++ acyclicFieldsWord (rs.take h) preRows).length ≤
      maskAuxWidth S n := by
    simpa only [List.length_append, Sanity.Levelled.length_writeBits] using
      Nat.add_le_add_left hpreBound (4 * P.t)
  have hright : (acyclicFieldsWord (rs.drop (h + 1)) postRows ++ writeBits (4 * P.t) c).length ≤
      maskAuxWidth S n := by
    simp only [List.length_append, Sanity.Levelled.length_writeBits, maskAuxWidth]
    exact (Nat.add_le_add_right hpostBound (4 * P.t)).trans_eq (Nat.add_comm _ _)
  have he := drawAcyclicRows_length_of_mem P (fun _ => false) (rs.take h) (rs.take h).length hpre
  dsimp only
  rw [acyclicFieldsWord_split rs h hh he row]
  change maskReplayRow (Nat.clog 2 (rs.getD h 3))
    (toBoundedWord (maskAuxWidth S n) (writeBits (4 * P.t) N ++ acyclicFieldsWord (rs.take h) preRows)).val
    (toBoundedWord (maskAuxWidth S n) (acyclicFieldsWord (rs.drop (h + 1)) postRows ++ writeBits (4 * P.t) c)).val row = _
  simp only [toBoundedWord_val_of_le hleft, toBoundedWord_val_of_le hright,
    maskReplayRow, acyclicFieldWord, List.append_assoc]
  rfl

/-- Each adjacent mask pair shares its auxiliary input and differs only in the response to
independent mask challenge coins. -/
private theorem acyclicGame_eq_mask_product (hs : Statements.lem_samplers)
    (S : LevelledSetup) (n h r : ℕ) [NeZero r] (ht : S.Tests n)
    (hh : h < (rList (S.tp n)).length) (hr : r = (rList (S.tp n)).getD h 3) (b kept : Bool) :
    S.acyclicGame n (h + (!kept).toNat) b =
      (acyclicMaskAuxLaw S n h b).bind (fun z => (maskCoins r (4 * (S.prm n).t) ((S.prm n).d r)
        ((S.prm n).tau r) ((S.prm n).w r)).map (maskWordOfCoins S n r kept z)) := by
  let P := S.prm n
  let rs := rList (S.tp n)
  have hh' : h < rs.length := hh
  have hcut : ¬ rs.length < h + (!kept).toNat := by cases kept <;> simp <;> omega
  have hrMem : r ∈ rs := by rw [hr, List.getD_eq_getElem _ _ hh]; exact List.getElem_mem _
  rw [Sanity.Amend.Acyclic.passing_exact_game _ _ _ _ ht]
  simp only [acyclicMaskAuxLaw, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply congrArg (PMF.bind _)
  funext m
  let x := maskExpBits P m.modulus
  rw [exactEval_drawAcyclicHybrid_eq_rows]
  change (drawAcyclicRows P x rs (h + (!kept).toNat)).exactEval.bind
    (fun rows => (if rs.length < h + (!kept).toNat then drawUnit P.t m.modulus
      else drawCleanBit P.t m.modulus b).exactEval.map _) = _
  rw [ite_eq_right hcut, drawAcyclicRows_split P x rs h hh kept, ← hr]
  simp only [exactEval_bind, exactEval_pure, PMF.bind_bind, PMF.pure_bind]
  apply PMF.bind_congr_on_support
  intro preRows hpre
  rw [drawAcyclicRow, exactEval_drawHybridMask_public hs S n r ht hrMem x kept, maskOutputLaw_eq_coins,
    PMF.bind_map]
  let q := maskCoins r (4 * P.t) (P.d r) (P.tau r) (P.w r)
  let post := (drawAcyclicRows P x (rs.drop (h + 1)) 0).exactEval
  let ct := (drawCleanBit P.t m.modulus b).exactEval
  simp only [Function.comp_def]
  rw [PMF.bind_comm q post]
  apply PMF.bind_congr_on_support
  intro postRows hpost
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm q ct]
  congr 1
  funext c
  congr 1
  funext coins
  unfold maskWordOfCoins
  rw [congrArg (Nat.clog 2) hr, maskAuxWord_replay hs S n ht hh _ _ hpre hpost]
  rfl

private abbrev MaskReplayAux := ℕ × List Bool × List Bool
private abbrev encReplayAux : MaskReplayAux ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

private abbrev MaskReplayChallenge := MaskReplayAux × List (List ℤ) × List ℤ
private abbrev encReplayChallenge : MaskReplayChallenge ↪ List Bool :=
  encProd encReplayAux (encProd (encList (encList encIntBin)) (encList encIntBin))

private theorem exists_acyclicMaskReplay_test {D : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hD : IsPPTOn encAdvisedInput encBool D) :
    ∃ B : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool B ∧
      ∀ (r k d : ℕ) [NeZero r] (n : ℕ) (adv : List Bool) (aux : MaskReplayAux)
        (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r),
        B ((n, adv), encMaskInput r k d (encReplayAux aux, A, y)) =
          D ((n, adv), maskReplayRow aux.1 aux.2.1 aux.2.2 (maskOutputOfField r k d (A, y))) := by
  let header := encProd encUnary encBits
  let ei := encProd header encReplayChallenge
  let replay (p : (ℕ × List Bool) × MaskReplayChallenge) :=
    D (p.1, maskReplayRow p.2.1.1 p.2.1.2.1 p.2.1.2.2
      (p.2.2.1.map (List.map Int.toNat), p.2.2.2.map Int.toNat))
  have hChallenge := snd header encReplayChallenge
  have haux := hChallenge.fst'
  have hA := (map (map intBin_toNat)).comp hChallenge.snd'.fst'
  have hy := (map intBin_toNat).comp hChallenge.snd'.snd'
  have hvalues := (listAppend encNat).comp (((flatten encNat).comp hA).prod hy)
  have hwidth := haux.fst'
  have hcells := flatMapToBitsWithInput (f := fun p a => writeBits p.2.1.1 a) hvalues
    (Main.writeBits_polyTime (hwidth.comp (fst ei encNat)) (snd ei encNat))
  have hp : IsPPTOn ei encBool replay := hD.preprocess
    ((fst header encReplayChallenge).prod (bitsAppend (bitsAppend haux.snd'.fst' hcells) haux.snd'.snd'))
  obtain ⟨B, hB, heq⟩ := hp.exists_bool_factor (words := encAdvisedInput)
    (toWords := fun p => (p.1, encReplayChallenge p.2)) fun _ => rfl
  refine ⟨B, hB, ?_⟩
  intro r k d _ n adv aux A y
  let rows : List (List ℤ) := List.ofFn fun i : Fin k => List.ofFn fun j : Fin d => ZMod.cast (A i j)
  let vector : List ℤ := List.ofFn fun i : Fin k => ZMod.cast (y i)
  change B ((n, adv), encReplayChallenge (aux, rows, vector)) = _
  rw [← heq ((n, adv), aux, rows, vector)]
  simp only [replay, rows, vector, List.map_ofFn, Function.comp_def, ZMod.cast_eq_val,
    Int.toNat_natCast, maskOutputOfField]

private def acyclicMaskSim (p : (ℕ × List Bool) × List Bool) : ProbComp (List Bool × List ℕ) :=
  pure ((Decoder.pair Decoder.bits Decoder.nat.list).decode p.1.2)

private theorem acyclicMaskSim_ppt :
    IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) acyclicMaskSim :=
  ((Decoder.pair Decoder.bits Decoder.nat.list).computableInPolyTime.comp
    (fst (encProd encUnary encBits) encBits).snd').isPPTOn

private noncomputable def packMaskAux (S : LevelledSetup) (n r : ℕ) (z : MaskAux S n) :
    List Bool × List ℕ :=
  (encReplayAux (Nat.clog 2 r, z.1.val, z.2.1.val), shiftOfMaskAux z)

open Classical in
private theorem maskAuxAdvice_poly (S : LevelledSetup) (r : ℕ → ℕ) (aux : ∀ n, MaskAux S n)
    (hr : ∀ n, S.Tests n → r n ∈ (S.prm n).Rlist) (hs : Statements.lem_samplers) :
    PolynomiallyBounded (fun n => (if S.Tests n then
      encProd encBits (encList encNat) (packMaskAux S n (r n) (aux n)) else []).length) := by
  let bound n := 32 * (S.prm n).t + 12 * maskAuxWidth S n + 8
  have ht := Efficiency.polynomiallyBounded_t S
  have hw : PolynomiallyBounded (maskAuxWidth S) :=
    ((PolynomiallyBounded.const 4).mul ht).add (acyclicFieldsWidthBound_poly S)
  have hp : PolynomiallyBounded bound :=
    (((PolynomiallyBounded.const 32).mul ht).add ((PolynomiallyBounded.const 12).mul hw)).add
      (PolynomiallyBounded.const 8)
  apply hp.mono_of_le
  intro n
  by_cases hn : S.Tests n
  · simp only [ite_eq_left hn]
    have hrle : Nat.clog 2 (r n) ≤ (S.prm n).t := Nat.clog_le_of_le_pow
      ((hs.2.2.2.1 S.alpha S.theta S.delta' n hn.t_ge _ (hr n hn)).le)
    have hleft := (aux n).1.property
    have hright := (aux n).2.1.property
    have hlen : (encList encNat (shiftOfMaskAux (aux n))).length ≤ (4 * (S.prm n).t) * 3 := by
      have he := Turing.MultiTapeTM.length_encList_le encNat (shiftOfMaskAux (aux n)) (b := 1)
        (fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          cases (aux n).2.2 i <;> decide)
      simpa only [shiftOfMaskAux, List.length_ofFn] using he
    simp only [packMaskAux, encReplayAux, Cslib.Encoding.length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate]
    dsimp only [bound]
    omega
  · simp only [ite_eq_right hn, List.length_nil, Nat.zero_le]

private theorem maskCoins_replay (S : LevelledSetup) (n r : ℕ) [NeZero r] (kept : Bool)
    (z : MaskAux S n) (A B : List Bool → ProbComp Bool)
    (hB : ∀ (M : Matrix (Fin (4 * (S.prm n).t)) (Fin ((S.prm n).d r)) (ZMod r))
      (y : Fin (4 * (S.prm n).t) → ZMod r),
      B (encMaskInput r (4 * (S.prm n).t) ((S.prm n).d r) ((packMaskAux S n r z).1, M, y)) =
      A (maskReplayRow (Nat.clog 2 r) z.1.val z.2.1.val
        (maskOutputOfField r (4 * (S.prm n).t) ((S.prm n).d r) (M, y)))) :
    let P := S.prm n
    distinguishingGame ((maskCoins r (4 * P.t) (P.d r) (P.tau r) (P.w r)).map
      (maskWordOfCoins S n r kept z)) A = distinguishingGame
        (if kept then maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) (PMF.pure (packMaskAux S n r z))
        else maskRandomWord r (4 * P.t) (P.d r) (PMF.pure (packMaskAux S n r z))) B := by
  let P := S.prm n
  let k := 4 * P.t
  have hword : (maskCoins r k (P.d r) (P.tau r) (P.w r)).map (maskWordOfCoins S n r kept z) =
      (maskOutputLaw r k (P.d r) (P.tau r) (P.w r) kept (shiftOfMaskAux z)).map
        (maskReplayRow (Nat.clog 2 r) z.1.val z.2.1.val) := by
    rw [maskOutputLaw_eq_coins, PMF.map_comp]
    rfl
  dsimp only
  rw [hword]
  cases kept <;> simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, maskOutputLaw,
    maskRealWord, maskRandomWord, PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp,
    Function.comp_def, Bool.false_eq_true, ↓reduceIte, hB] <;> rfl

open Classical in
private theorem acyclic_mask_selected (hs : Statements.lem_samplers)
    (hm : Statements.lem_mask_hybrid) {εD δ εL : ℝ} (S : LevelledSetup)
    (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') (hLPN : LPNAssumption εL δ)
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D)
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (advice n).length))
    (h : ℕ → ℕ) (b : ℕ → Bool) :
    ∃ e : ℕ → ℝ≥0, Negligible e ∧ ∀ n, S.Tests n → h n < (rList (S.tp n)).length →
      acyclicStepGap S D advice n (h n) (b n) ≤ e n := by
  let r n := (rList (S.tp n)).getD (h n) 3
  have hr n : r n ∈ (S.prm n).Rlist := by
    by_cases hh : h n < (rList (S.tp n)).length
    · apply (mem_parameter_Rlist_iff S n _).mp
      dsimp only [r]
      rw [List.getD_eq_getElem _ _ hh]
      exact List.getElem_mem hh
    · simpa only [r, List.getD_eq_default _ _ (Nat.le_of_not_gt hh), LevelledSetup.prm] using
        Sanity.Hybrids.three_mem_Rlist S.alpha S.theta S.delta' n
  let hNZ (n : ℕ) : NeZero (r n) :=
    ⟨(prime_of_mem_transition_rList S n _ ((mem_parameter_Rlist_iff S n _).mpr (hr n))).ne_zero⟩
  let test n w := D ((n, advice n), w)
  let auxLaw n := acyclicMaskAuxLaw S n (h n) (b n)
  let law n (kept : Bool) (z : MaskAux S n) :=
    (maskCoins (r n) (4 * (S.prm n).t) ((S.prm n).d (r n)) ((S.prm n).tau (r n))
      ((S.prm n).w (r n))).map (maskWordOfCoins S n (r n) kept z)
  have hselect n : ∃ z ∈ (auxLaw n).support,
      Game.advantage (distinguishingGame ((auxLaw n).bind (law n true)) (test n))
        (distinguishingGame ((auxLaw n).bind (law n false)) (test n)) ≤
      Game.advantage (distinguishingGame (law n true z) (test n))
        (distinguishingGame (law n false z) (test n)) :=
    exists_hardwired_advantage (auxLaw n) _ _ (test n) (maskWordOfCoins S n (r n) true)
      (maskWordOfCoins S n (r n) false)
  choose z _ hz using hselect
  let simAdvice n := if S.Tests n then
    encProd encBits (encList encNat) (packMaskAux S n (r n) (z n)) else []
  have hsimAdvice : PolynomiallyBounded (fun n => (simAdvice n).length) :=
    maskAuxAdvice_poly S r z (fun n _ => hr n) hs
  have hsimLaw n (hn : S.Tests n) : (acyclicMaskSim ((n, simAdvice n), [])).eval =
      PMF.pure (packMaskAux S n (r n) (z n)) := by
    simp only [acyclicMaskSim, simAdvice, ite_eq_left hn, Decoder.decode_enc, ProbComp.eval_pure]
  obtain ⟨B, hB, hReplay⟩ := exists_acyclicMaskReplay_test hD
  let replayTest n w := B ((n, advice n), w)
  let X n := if S.Tests n then
    maskRealWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n)) ((S.prm n).tau (r n))
      ((S.prm n).w (r n)) (acyclicMaskSim ((n, simAdvice n), [])).eval
    else maskRandomWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
      (acyclicMaskSim ((n, simAdvice n), [])).eval
  let Y n := maskRandomWord (r n) (4 * (S.prm n).t) ((S.prm n).d (r n))
      (acyclicMaskSim ((n, simAdvice n), [])).eval
  have hind : NonuniformlyIndistinguishable X Y :=
    (hm εD δ εL S.alpha S.theta S.delta' ht hLPN r (fun n _ => hr n)).1
      acyclicMaskSim acyclicMaskSim_ppt simAdvice hsimAdvice
  refine ⟨fun n => Game.advantage (distinguishingGame (X n) (replayTest n))
    (distinguishingGame (Y n) (replayTest n)), hind advice hadv B hB, ?_⟩
  intro n hn hh
  have hgames kept := acyclicGame_eq_mask_product hs S n (h n) (r n) hn hh rfl (b n) kept
  have hreal : S.acyclicGame n (h n) (b n) = (auxLaw n).bind (law n true) := by
    simpa only [Bool.not_true, Bool.toNat_false, Nat.add_zero] using hgames true
  have hrandom : S.acyclicGame n (h n + 1) (b n) = (auxLaw n).bind (law n false) := by
    simpa only [Bool.not_false, Bool.toNat_true] using hgames false
  change Game.advantage (distinguishingGame (S.acyclicGame n (h n) (b n)) (test n))
    (distinguishingGame (S.acyclicGame n (h n + 1) (b n)) (test n)) ≤ _
  rw [hreal, hrandom]
  refine (hz n).trans_eq ?_
  have he kept := maskCoins_replay S n (r n) kept (z n) (test n) (replayTest n) (fun A y =>
    hReplay (r n) (4 * (S.prm n).t) ((S.prm n).d (r n)) n (advice n)
      (Nat.clog 2 (r n), (z n).1.val, (z n).2.1.val) A y)
  change Game.advantage (distinguishingGame (law n true (z n)) (test n))
    (distinguishingGame (law n false (z n)) (test n)) = _
  dsimp only [law]
  rw [he true, he false]
  simp only [X, Y, ite_eq_left hn, hsimLaw n hn, Bool.false_eq_true, ↓reduceIte]

/-- A single negligible bound covers every mask cut and both challenge bits. -/
theorem acyclic_mask_step (hs : Statements.lem_samplers) (hm : Statements.lem_mask_hybrid)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D)
    (advice : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (advice n).length))
    (hLPN : LPNAssumption εL δ) :
    ∃ e : ℕ → ℝ≥0, Negligible e ∧ ∀ n, S.Tests n → ∀ b h, h < (rList (S.tp n)).length →
      acyclicStepGap S D advice n h b ≤ e n := by
  let choices n := Bool × Fin ((rList (S.tp n)).length + 1)
  let score (n : ℕ) (p : choices n) := if p.2.val < (rList (S.tp n)).length then
    acyclicStepGap S D advice n p.2.val p.1 else 0
  have hmax n : ∃ p : choices n, ∀ q : choices n, score n q ≤ score n p := by
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (score n)
      ⟨(false, ⟨0, Nat.zero_lt_succ _⟩), Finset.mem_univ _⟩
    exact ⟨p, fun q => hp q (Finset.mem_univ _)⟩
  choose p hp using hmax
  obtain ⟨e, hne, he⟩ := acyclic_mask_selected hs hm S ht hLPN D hD advice hadv
    (fun n => (p n).2.val) (fun n => (p n).1)
  refine ⟨e, hne, fun n hn b h hh => ?_⟩
  have hle := hp n (b, ⟨h, Nat.lt_succ_of_lt hh⟩)
  change (if h < (rList (S.tp n)).length then acyclicStepGap S D advice n h b else 0) ≤
    score n (p n) at hle
  rw [ite_eq_left hh] at hle
  refine hle.trans ?_
  by_cases hvalid : (p n).2.val < (rList (S.tp n)).length
  · simpa only [score, ite_eq_left hvalid] using he n hn hvalid
  · simp only [score, ite_eq_right hvalid, zero_le]

end LevelledHE.Lib.Evidence

end
