module

public import LevelledHE.Lib.Security.PaillierStepInsert
public import LevelledHE.Lib.Secure.Adaptive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Polynomial-time replacement of one ciphertext in a typed public view. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepTestInsert.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib LevelledHE.Lib.Secure Turing.MultiTapeTM
open ComputableInPolyTime

/-- Format for the simulator's typed view, including the selected ciphertext placeholder. -/
enc_structure encPaillierAux : View where
  pk : encPublicKey,
  evk : encEvaluationKey,
  challenge : encBits

/-- The selected ciphertext position. Every list index is binary encoded. -/
enc_inductive encPaillierTestSlot : PaillierSlot where
  | challenge
  | keyBit : encNat, encNat
  | monomial : encNat, encNat, encNat

attribute [nolint defsWithUnderscore] encPaillierTestSlot_toSum encPaillierTestSlot_elim

private theorem updateAt_eq_set_getD {α : Type} (xs : List α) (i : ℕ) (f : α → α) (d : α) :
    updateAt i f xs = xs.set i (f (xs.getD i d)) := by
  apply List.ext_getElem
  · simp only [updateAt, List.length_mapIdx, List.length_set]
  · intro j hj hk
    by_cases h : j = i
    · subst j
      have hi : i < xs.length := by simpa only [updateAt, List.length_mapIdx] using hj
      simp only [updateAt, List.getElem_mapIdx, eq_self, ite_true, List.getElem_set_self,
        List.getD_eq_getElem _ _ hi]
    · have hij : i ≠ j := Ne.symm h
      simp only [updateAt, List.getElem_mapIdx, ite_eq_right h, List.getElem_set_ne hij]

private theorem writeCiphertext_polyTime {α : Type} {encIn : α ↪ List Bool}
    {width c : α → ℕ} (hw : ComputableInPolyTime width encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => writeBits (4 * width a) (c a)) encIn encBits := by
  apply (bitsLow (unary_mul' (const 4) hw) hc).of_enc_eq
  intro a
  congr 1
  apply List.ext_getElem (by simp [writeBits, BitString.lowBits])
  intro i hi hi'
  simp [writeBits, BitString.lowBits]

private theorem updateKeyBits_polyTime {α : Type} {encIn : α ↪ List Bool}
    {key : α → EvalKey} {i j c : α → ℕ}
    (hk : ComputableInPolyTime key encIn encEvalKey)
    (hi : ComputableInPolyTime i encIn encNat) (hj : ComputableInPolyTime j encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime
      (fun a => { key a with keyBits := updateAt (i a) (updateAt (j a) (fun _ => c a)) (key a).keyBits })
      encIn encEvalKey := by
  have hbits := encEvalKey_keyBits_polyTime hk
  have hrow := listGetD_binary (encA := encList encNat) [] hbits hi
  have hnew := listSet_binary_with hbits hi (listSet_binary_with hrow hj hc)
  refine (encEvalKey_mk_polyTime (encEvalKey_boundary_polyTime hk)
    (encEvalKey_inner_polyTime hk) hnew (encEvalKey_transitions_polyTime hk)).of_enc_eq fun a => ?_
  rw [updateAt_eq_set_getD _ (i a) _ [], updateAt_eq_set_getD _ (j a) _ 0]

private theorem updateMonomials_polyTime {α : Type} {encIn : α ↪ List Bool}
    {key : α → EvalKey} {i h j c : α → ℕ}
    (hk : ComputableInPolyTime key encIn encEvalKey)
    (hi : ComputableInPolyTime i encIn encNat) (hh : ComputableInPolyTime h encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => { key a with
      transitions := updateAt (i a) (updateAt (h a) (fun tr : TransitionData =>
        { tr with monomials := updateAt (j a) (fun _ => c a) tr.monomials })) (key a).transitions })
      encIn encEvalKey := by
  have htrans := encEvalKey_transitions_polyTime hk
  have hlayer := listGetD_binary (encA := encList encTransitionData) [] htrans hi
  have hdata := listGetD_binary (encA := encTransitionData) default hlayer hh
  have hm := listSet_binary_with (encTransitionData_monomials_polyTime hdata) hj hc
  have hnew := encTransitionData_mk_polyTime (encTransitionData_N_polyTime hdata)
    (encTransitionData_N'_polyTime hdata) (encTransitionData_A_polyTime hdata)
    (encTransitionData_y_polyTime hdata) hm
  have hreplace := listSet_binary_with htrans hi (listSet_binary_with hlayer hh hnew)
  refine (encEvalKey_mk_polyTime (encEvalKey_boundary_polyTime hk)
    (encEvalKey_inner_polyTime hk) (encEvalKey_keyBits_polyTime hk) hreplace).of_enc_eq fun a => ?_
  rw [updateAt_eq_set_getD _ (i a) _ [], updateAt_eq_set_getD _ (h a) _ default,
    updateAt_eq_set_getD _ (j a) _ 0]

private abbrev KeyInsertInput := (ℕ × ℕ) × (PublicKey × List Bool) × EvalKey
private abbrev encKeyInsertInput : KeyInsertInput ↪ List Bool :=
  encProd (encProd encUnary encNat) (encProd (encProd encPublicKey encBits) encEvalKey)

private theorem keyedInsertion_polyTime :
    ComputableInPolyTime (fun a : KeyInsertInput × PaillierSlot =>
      insertPaillierCiphertext a.2 a.1.1.1 a.1.1.2 ⟨a.1.2.1.1, .key a.1.2.2, a.1.2.1.2⟩)
      (encProd encKeyInsertInput encPaillierTestSlot) encPaillierAux := by
  let encHeader := encProd encUnary encNat
  let encPublic := encProd encPublicKey encBits
  have hp := (snd encHeader (encProd encPublic encEvalKey)).fst'.fst'
  have hv := (snd encHeader (encProd encPublic encEvalKey)).fst'.snd'
  have hk := (snd encHeader (encProd encPublic encEvalKey)).snd'
  have ht := (fst encHeader (encProd encPublic encEvalKey)).fst'
  have hc := (fst encHeader (encProd encPublic encEvalKey)).snd'
  have hChallenge := encPaillierAux_mk_polyTime (hp.comp (fst encKeyInsertInput encUnit))
    (encEvaluationKey_key_polyTime (hk.comp (fst encKeyInsertInput encUnit)))
    (writeCiphertext_polyTime (ht.comp (fst encKeyInsertInput encUnit))
      (hc.comp (fst encKeyInsertInput encUnit)))
  let encPair := encProd encNat encNat
  let encTriple := encProd encNat encPair
  have hpair := snd encKeyInsertInput encPair
  have hfirst := fst encKeyInsertInput encPair
  have hBit := encPaillierAux_mk_polyTime (hp.comp hfirst)
    (encEvaluationKey_key_polyTime
      (updateKeyBits_polyTime (hk.comp hfirst) hpair.fst' hpair.snd' (hc.comp hfirst)))
    (hv.comp hfirst)
  have htriple := snd encKeyInsertInput encTriple
  have hfirst := fst encKeyInsertInput encTriple
  have hMono := encPaillierAux_mk_polyTime (hp.comp hfirst)
    (encEvaluationKey_key_polyTime
      (updateMonomials_polyTime (hk.comp hfirst) htriple.fst' htriple.snd'.fst' htriple.snd'.snd'
        (hc.comp hfirst)))
    (hv.comp hfirst)
  refine (encPaillierTestSlot_elim_polyTime hChallenge hBit hMono).of_enc_eq fun a => ?_
  cases a.2 <;> rfl

/-- The typed ciphertext insertion only traverses lists that actually occur in the view. In the
challenge branch its running time includes the unary size of the fixed-width output. -/
theorem insertPaillierCiphertext_polyTime :
    ComputableInPolyTime (fun a : ((ℕ × ℕ) × View) × PaillierSlot =>
      insertPaillierCiphertext a.2 a.1.1.1 a.1.1.2 a.1.2)
      (encProd (encProd (encProd encUnary encNat) encPaillierAux) encPaillierTestSlot) encPaillierAux := by
  let encHeader := encProd encUnary encNat
  let encInsert := encProd (encProd encHeader encPaillierAux) encPaillierTestSlot
  have hv := (fst (encProd encHeader encPaillierAux) encPaillierTestSlot).snd'
  have hk := encPaillierAux_evk_polyTime hv
  have hsame := hv.comp (fst encInsert encUnit)
  have hin := fst encInsert encEvalKey
  have hView := hv.comp hin
  have hHeader := (fst (encProd encHeader encPaillierAux) encPaillierTestSlot).fst'.comp hin
  have hSlot := (snd (encProd encHeader encPaillierAux) encPaillierTestSlot).comp hin
  have hKey := keyedInsertion_polyTime.comp
    ((hHeader.prod (((encPaillierAux_pk_polyTime hView).prod (encPaillierAux_challenge_polyTime hView)).prod
      (snd encInsert encEvalKey))).prod hSlot)
  refine ((encEvaluationKey_elim_polyTime hsame hsame hKey).comp (id'.prod hk)).of_enc_eq fun a => ?_
  cases h : a.1.2.evk <;> simp [Function.comp_apply, insertPaillierCiphertext, mapPaillierCiphertext,
    encEvaluationKey_elim, encEvaluationKey_toSum, h]

end LevelledHE.Lib.Security

end
