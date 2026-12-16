module

public import LevelledHE.Lib.Security.Slots
public import LevelledHE.Lib.Secure.Adaptive

/-! Reconstruct the public view from a selected mask block and the surrounding encoded words. -/

/-! Adapted from the first version’s `Lib/SecureAlt/MaskReplayWord.lean`. -/

@[expose] public section

open LevelledHE.Lib.Secure

namespace LevelledHE.Lib.Security

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Secure

/-- The encoded pieces around one missing matrix and exponent vector in the public view.
A passthrough context stores the entire view in `publicBefore`. -/
structure MaskWordContext where
  passthrough : Bool
  publicBefore : List Bool
  layersAfter : List Bool
  transitionsBefore : List Bool
  transitionsAfter : List Bool
  transitionHeader : List Bool
  matricesBefore : List Bool
  matricesAfter : List Bool
  vectorsBefore : List Bool
  vectorsAfter : List Bool
  transitionTail : List Bool
  challenge : List Bool
  deriving Inhabited

enc_structure encMaskWordContext : MaskWordContext where
  passthrough : encBool,
  publicBefore : encBits,
  layersAfter : encBits,
  transitionsBefore : encBits,
  transitionsAfter : encBits,
  transitionHeader : encBits,
  matricesBefore : encBits,
  matricesAfter : encBits,
  vectorsBefore : encBits,
  vectorsAfter : encBits,
  transitionTail : encBits,
  challenge : encBits

/-- Save the pieces of the encoded view that are outside the selected slot. -/
def MaskWordContext.ofView (v : View) (slot : MaskSlot) : MaskWordContext :=
  match v.evk with
  | .key key =>
    let layer := key.transitions.getD slot.layer []
    let data := layer.getD slot.transition default
    let encLayers := encList (encList encTransitionData)
    let encMatrices := encList (encList (encList encNat))
    let encVectors := encList (encList encNat)
    { passthrough := false
      publicBefore := delimit (encPublicKey v.pk) ++ [true, true] ++
        delimit (encList encNat key.boundary) ++ delimit (encVectors key.inner) ++
        delimit (encVectors key.keyBits) ++ encLayers (key.transitions.take slot.layer)
      layersAfter := encLayers (key.transitions.drop (slot.layer + 1))
      transitionsBefore := encList encTransitionData (layer.take slot.transition)
      transitionsAfter := encList encTransitionData (layer.drop (slot.transition + 1))
      transitionHeader := delimit (encNat data.N) ++ delimit (encNat data.N')
      matricesBefore := encMatrices (data.A.take slot.primeIndex)
      matricesAfter := encMatrices (data.A.drop (slot.primeIndex + 1))
      vectorsBefore := encVectors (data.y.take slot.primeIndex)
      vectorsAfter := encVectors (data.y.drop (slot.primeIndex + 1))
      transitionTail := encList encNat data.monomials
      challenge := v.challenge }
  | _ => { (default : MaskWordContext) with passthrough := true, publicBefore := encodeView v }

/-- Insert a matrix and vector using the framing of the existing public-view encoding. -/
def replayMaskWord (ctx : MaskWordContext) (A : List (List ℕ)) (y : List ℕ) : List Bool :=
  if ctx.passthrough then ctx.publicBefore else
    let matrices := ctx.matricesBefore ++ delimit (encList (encList encNat) A) ++ ctx.matricesAfter
    let vectors := ctx.vectorsBefore ++ delimit (encList encNat y) ++ ctx.vectorsAfter
    let transition :=
      ctx.transitionHeader ++ delimit matrices ++ delimit vectors ++ ctx.transitionTail
    let layer := ctx.transitionsBefore ++ delimit transition ++ ctx.transitionsAfter
    delimit (ctx.publicBefore ++ delimit layer ++ ctx.layersAfter) ++ ctx.challenge

/-- Replace the selected transition's matrix and exponent vector. The clear and dummy keys
keep their original view. -/
def patchMaskView (v : View) (slot : MaskSlot) (A : List (List ℕ)) (y : List ℕ) : View :=
  let evk := match v.evk with
    | .key key =>
      let transitions := key.transitions.modify slot.layer fun layer =>
        layer.modify slot.transition fun data =>
          { data with A := data.A.set slot.primeIndex A, y := data.y.set slot.primeIndex y }
      .key { key with transitions := transitions }
    | other => other
  { v with evk := evk }

private theorem mask_modify_eq_parts {α : Type*} (xs : List α) {i : ℕ}
    (d : α) (f : α → α) (hi : i < xs.length) :
    xs.modify i f = xs.take i ++ f (xs.getD i d) :: xs.drop (i + 1) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all [List.modify]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      have hi' : i < as.length := by simpa using hi
      simpa [List.modify] using congrArg (List.cons a) (ih as hi')

private theorem mask_set_eq_parts {α : Type*} (xs : List α) {i : ℕ} (a : α)
    (hi : i < xs.length) :
    xs.set i a = xs.take i ++ a :: xs.drop (i + 1) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons b bs =>
      have hi' : i < bs.length := by simpa using hi
      simpa using congrArg (List.cons b) (ih bs hi')

/-- On an ordinary key, the word replay agrees with replacing the in-bounds entries in the view. -/
theorem replayMaskWord_ofView {v : View} {slot : MaskSlot} {key : EvalKey}
    (hkey : v.evk = .key key)
    (hl : slot.layer < key.transitions.length)
    (ht : slot.transition < (key.transitions.getD slot.layer []).length)
    (hA : slot.primeIndex <
      ((key.transitions.getD slot.layer []).getD slot.transition default).A.length)
    (hy : slot.primeIndex <
      ((key.transitions.getD slot.layer []).getD slot.transition default).y.length)
    (A : List (List ℕ)) (y : List ℕ) :
    replayMaskWord (MaskWordContext.ofView v slot) A y = encodeView (patchMaskView v slot A y) := by
  simp only [MaskWordContext.ofView, hkey, replayMaskWord, Bool.false_eq_true, ite_false,
    encodeView, patchMaskView, encPublicPart, encProd_apply, encBits_apply, encEvaluationKey_apply,
    encEvaluationKey_toSum, encSum_inr, encEvalKey_apply]
  rw [mask_modify_eq_parts _ [] _ hl, mask_modify_eq_parts _ default _ ht]
  simp only [encList_append, encList_cons, encTransitionData_apply, encProd_apply]
  rw [mask_set_eq_parts _ A hA, mask_set_eq_parts _ y hy]
  simp only [encList_append, encList_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- Replaying the empty or dummy key returns the original view word. -/
theorem replayMaskWord_ofView_of_noKey {v : View} {slot : MaskSlot}
    (hkey : ¬ ∃ key, v.evk = .key key) (A : List (List ℕ)) (y : List ℕ) :
    replayMaskWord (MaskWordContext.ofView v slot) A y = encodeView (patchMaskView v slot A y) := by
  rcases v with ⟨pk, evk, challenge⟩
  cases evk with
  | empty => rfl
  | zero => rfl
  | key key => exact (hkey ⟨key, rfl⟩).elim

/-- The exhausted-prime dummy view is independent of the replacement matrix and vector. -/
@[simp] theorem replayMaskWord_ofView_zero (pk : PublicKey) (challenge : List Bool)
    (slot : MaskSlot) (A : List (List ℕ)) (y : List ℕ) :
    replayMaskWord (MaskWordContext.ofView ⟨pk, .zero, challenge⟩ slot) A y =
      encodeView ⟨pk, .zero, challenge⟩ := rfl

end LevelledHE.Lib.Security

end
