module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleActions
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Deterministic action generation and data movement in the serial Eval machine. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev encWireBundles : WireBundles ↪ List Bool := encList (encList encNat)

private theorem actionsForWire_polytime {α : Type} {enc : α ↪ List Bool}
    {nu nuInternal L out k w : α → ℕ} {node : α → ScheduledNode}
    (hnu : ComputableInPolyTime nu enc encUnary)
    (hnuInternal : ComputableInPolyTime nuInternal enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hout : ComputableInPolyTime out enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encNat)
    (hnode : ComputableInPolyTime node enc encScheduledNode) :
    ComputableInPolyTime (fun a => actionsForWire (nu a) (nuInternal a) (L a) (out a) (k a) (w a)
      (node a)) enc (encList encEvalAction) := by
  let encPayload := encProd encBool (encList encNat)
  have hcount := ite_decide (decide_and (decide_eq' hw hout)
      (decide_eq' (unary_add' hk (const 1)) hL)) hnu hnuInternal
  have hp := fst enc encPayload
  have hpay := snd enc encPayload
  have hrep := replicate (hcount.comp hp) (encEvalAction_lane_polyTime (hk.comp hp) hpay.fst' hpay.snd')
  have hbranch := optionElimWithInput
    (body := fun a (p : Bool × List ℕ) =>
      List.replicate (if w a = out a ∧ k a + 1 = L a then nu a else nuInternal a)
        (EvalAction.lane (k a) p.1 p.2)) hnode (const []) hrep
  exact (listAppend' hbranch (const [EvalAction.commitWire])).of_enc_eq fun a => by cases node a <;> rfl

private theorem actionsForLayer_polytime {α : Type} {enc : α ↪ List Bool}
    {nu nuInternal L out k : α → ℕ} {row : α → List ScheduledNode}
    (hnu : ComputableInPolyTime nu enc encUnary)
    (hnuInternal : ComputableInPolyTime nuInternal enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hout : ComputableInPolyTime out enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hrow : ComputableInPolyTime row enc (encList encScheduledNode)) :
    ComputableInPolyTime (fun a => actionsForLayer (nu a) (nuInternal a) (L a) (out a) (k a) (row a))
      enc (encList encEvalAction) := by
  have hp := fst enc encUnary
  have hw := snd enc encUnary
  have hnode := listGetDWithInput (hrow.comp hp) hw none
  exact listAppend' (flatMapWithInput (range.comp (length_list' hrow))
    (actionsForWire_polytime (hnu.comp hp) (hnuInternal.comp hp) (hL.comp hp) (hout.comp hp)
      (hk.comp hp) (unary_to_binary.comp hw) hnode)) (const [EvalAction.commitLayer])

/-- Enumerate exactly the scheduled lane calls and commits from unary counts and numeric rows. -/
theorem evalActions_polytime {α : Type} {enc : α ↪ List Bool}
    {nu nuInternal L out : α → ℕ} {rows : α → List (List ScheduledNode)}
    (hnu : ComputableInPolyTime nu enc encUnary)
    (hnuInternal : ComputableInPolyTime nuInternal enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hout : ComputableInPolyTime out enc encNat)
    (hrows : ComputableInPolyTime rows enc encEvalSchedule) :
    ComputableInPolyTime (fun a => evalActions (nu a) (nuInternal a) (L a) (out a) (rows a))
      enc (encList encEvalAction) := by
  have hp := fst enc encUnary
  have hk := snd enc encUnary
  have hrow := listGetDWithInput (hrows.comp hp) hk []
  exact flatMapWithInput (range.comp hL)
    (actionsForLayer_polytime (hnu.comp hp) (hnuInternal.comp hp) (hL.comp hp) (hout.comp hp) hk hrow)

theorem readCiphertext_polytime : ComputableInPolyTime natOfBits encBits encNat := by
  apply bitsToNat.of_enc_eq
  intro w
  congr 1
  have h := ofBits_ofFn (fun i : Fin w.length => w[i.val])
  rw [List.ofFn_getElem, BitString.val_equivFin_eq_ofBits] at h
  exact h.symm

theorem writeCiphertext_polytime {α : Type} {enc : α ↪ List Bool} {width val : α → ℕ}
    (hw : ComputableInPolyTime width enc encUnary) (hv : ComputableInPolyTime val enc encNat) :
    ComputableInPolyTime (fun a => writeBits (width a) (val a)) enc encBits := by
  apply (bitsLow hw hv).of_enc_eq
  intro a
  congr 1
  apply List.ext_getElem (by simp [writeBits, BitString.lowBits])
  intro i hi hi'
  simp [writeBits, BitString.lowBits]

/-- Store one initial lane for each input, with defaults for absent ciphertexts. -/
theorem initialWireBundles_polytime {α : Type} {enc : α ↪ List Bool}
    {t N n gates : α → ℕ} {cs : α → List (List Bool)}
    (ht : ComputableInPolyTime t enc encUnary) (hN : ComputableInPolyTime N enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hg : ComputableInPolyTime gates enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encBits)) :
    ComputableInPolyTime (fun a => initialWireBundles (t a) (N a) (n a) (gates a) (cs a))
      enc encWireBundles := by
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hword := listGetDWithInput (hcs.comp ha) hi []
  have hbits := bitsTakeWithInput hword (unary_mul' (const 4) (ht.comp ha))
  have hb := hN.comp ha
  have hread : ComputableInPolyTime
      (fun p : α × ℕ => readInputResidue (t p.1) (N p.1) ((cs p.1).getD p.2 []))
      (encProd enc encUnary) encNat := by
    simpa only [readInputResidue, pow_two, Function.comp_def] using
      binary_mod' (readCiphertext_polytime.comp hbits) (binary_mul' hb hb)
  exact listAppend' (mapWithInput (range.comp hn) (cons' hread (const [])))
    (replicate hg (const []))

/-- Emit `count` output lanes, supplying zero for every missing lane. -/
def writeOutputBundle (width count : ℕ) (values : List ℕ) : List Bool :=
  ((List.range count).map fun i => writeBits width (values.getD i 0)).flatten

theorem writeOutputBundle_eq (width count : ℕ) (values : List ℕ) :
    writeOutputBundle width count values =
      (List.ofFn fun i : Fin count => values.getD i 0).flatMap (writeBits width) := by
  have h : (List.finRange count).map Fin.val = List.range count :=
    List.ext_getElem (by simp) (fun j _ _ => by simp)
  rw [writeOutputBundle, ← h, List.map_map, List.ofFn_eq_map, List.flatten_eq_flatMap,
    List.flatMap_map]
  simp only [List.flatMap_map, Function.comp_apply, id_eq]

/-- Formatting the output is polynomial in the requested unary width and lane count. -/
theorem writeOutputBundle_polytime {α : Type} {enc : α ↪ List Bool} {width count : α → ℕ}
    {values : α → List ℕ}
    (hw : ComputableInPolyTime width enc encUnary) (hc : ComputableInPolyTime count enc encUnary)
    (hv : ComputableInPolyTime values enc (encList encNat)) :
    ComputableInPolyTime (fun a => writeOutputBundle (width a) (count a) (values a)) enc encBits := by
  exact bitsFlatten (mapWithInput (f := fun a i => writeBits (width a) ((values a).getD i 0))
    (range.comp hc) (writeCiphertext_polytime (hw.comp (fst enc encUnary))
      (listGetDWithInput (hv.comp (fst enc encUnary)) (snd enc encUnary) 0)))

/-- The selected layer's fields and indexed operand bundles form the input to the lane machine. -/
theorem evalLaneInput_polytime {α : Type} {enc : α ↪ List Bool}
    {lam width levels k : α → ℕ} {key : α → EvalKey} {state : α → EvalActionState}
    {nand : α → Bool} {ops : α → List ℕ}
    (hlam : ComputableInPolyTime lam enc encUnary) (hw : ComputableInPolyTime width enc encUnary)
    (hl : ComputableInPolyTime levels enc encUnary) (hkey : ComputableInPolyTime key enc encEvalKey)
    (hs : ComputableInPolyTime state enc encEvalActionState) (hk : ComputableInPolyTime k enc encUnary)
    (hnand : ComputableInPolyTime nand enc encBool) (hops : ComputableInPolyTime ops enc (encList encNat)) :
    ComputableInPolyTime (fun a => evalLaneInput (lam a) (width a) (levels a) (key a) (state a)
      (k a) (nand a) (ops a)) enc encLaneInput := by
  have hb := listGetDWithInput (encEvalKey_boundary_polyTime hkey) hk 0
  have ht := listGetDWithInput (encEvalKey_transitions_polyTime hkey) hk []
  have hkbits := listGetDWithInput (encEvalKey_keyBits_polyTime hkey) hk []
  have hprev := encEvalActionState_previous_polyTime hs
  have hselected := mapWithInput (f := fun a i => (state a).previous.getD i []) hops
    (listGetD_binary (encA := encList encNat) [] (hprev.comp (fst enc encNat)) (snd enc encNat))
  exact encLaneInput_mk_polyTime hlam hw hl hb ht hkbits hnand hselected

end LevelledHE.Lib.EfficiencyAlt

end
