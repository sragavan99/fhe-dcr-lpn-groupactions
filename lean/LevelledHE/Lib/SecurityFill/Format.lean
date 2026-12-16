module

public import LevelledHE.Lib.SecurityFill.Positions
public import LevelledHE.Lib.Security.PaillierStepTest
public import LevelledHE.Lib.Security.MaskReplayWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Turing.MultiTapeTM Lib.Security ComputableInPolyTime

private theorem updateAt_eq_modify {α : Type} (xs : List α) (i : ℕ) (f : α → α) :
    updateAt i f xs = xs.modify i f := by
  apply List.ext_getElem
  · simp only [updateAt, List.length_mapIdx, List.length_modify]
  · intro j hj hj'
    simp only [updateAt, List.getElem_mapIdx, List.getElem_modify, eq_comm (a := i)]

theorem insertPaillierCiphertext_eq (s : PaillierSlot) (t c : ℕ) (v : View) :
    insertPaillierCiphertext s t c v = v.setChainCiphertext t (paillierPosition s) c := by
  have hc (xs : List ℕ) (i : ℕ) : xs.modify i (fun _ => c) = xs.set i c :=
    List.modify_eq_set (fun _ => c) i xs
  have hu {α : Type} (i : ℕ) (f : α → α) : updateAt i f = fun xs => xs.modify i f :=
    funext fun xs => updateAt_eq_modify xs i f
  cases hv : v.evk <;> cases s <;>
    simp only [insertPaillierCiphertext, mapPaillierCiphertext, paillierPosition,
      View.setChainCiphertext, hv, hu, hc]

theorem patchMaskView_eq (v : View) (s : MaskSlot) (A : List (List ℕ)) (y : List ℕ) :
    patchMaskView v s A y = v.setChainMask s.layer s.transition s.primeIndex A y := by
  rcases v with ⟨pk, evk, ct⟩
  cases evk <;> rfl

theorem setChainCiphertext_replace (v : View) (t : ℕ) (s : ChainPosition) (a b : ℕ) :
    (v.setChainCiphertext t s a).setChainCiphertext t s b = v.setChainCiphertext t s b := by
  rcases v with ⟨pk, evk, c⟩
  cases evk <;> cases s <;>
    simp only [View.setChainCiphertext, List.modify_modify_eq, List.set_set, Function.comp_def]

theorem setChainMask_replace (v : View) (i h j : ℕ) (A B : List (List ℕ)) (x y : List ℕ) :
    (v.setChainMask i h j A x).setChainMask i h j B y = v.setChainMask i h j B y := by
  rcases v with ⟨pk, evk, c⟩
  cases evk <;>
    simp only [View.setChainMask, List.modify_modify_eq, List.set_set, Function.comp_def]

abbrev ViewFields := (PublicKey × EvaluationKey) × List Bool
abbrev encViewFields : ViewFields ↪ List Bool := encProd encPublicPart encBits

def viewFields (v : View) : ViewFields := ((v.pk, v.evk), v.challenge)

def viewFromFields (f : ViewFields) : View := ⟨f.1.1, f.1.2, f.2⟩

@[simp] theorem viewFromFields_viewFields (v : View) : viewFromFields (viewFields v) = v := rfl

theorem viewFromFields_polyTime :
    ComputableInPolyTime viewFromFields encViewFields encPaillierAux := by
  have h := fst encPublicPart encBits
  exact encPaillierAux_mk_polyTime h.fst' h.snd' (snd encPublicPart encBits)

theorem encChainView_polyTime : ComputableInPolyTime encChainView encPaillierAux encBits := by
  have h : ComputableInPolyTime (id : View → View) encPaillierAux encPaillierAux := id'
  have hkey := (encPaillierAux_pk_polyTime h).prod (encPaillierAux_evk_polyTime h)
  exact encoding_comp ((encoding_comp hkey).prod (encPaillierAux_challenge_polyTime h))

abbrev MaskCoordinates := ℕ × ℕ × ℕ
abbrev encMaskCoordinates : MaskCoordinates ↪ List Bool := encProd encNat (encProd encNat encNat)
abbrev MaskData := List (List ℕ) × List ℕ
abbrev encMaskData : MaskData ↪ List Bool := encProd (encList (encList encNat)) (encList encNat)

private abbrev MaskUpdateInput := MaskCoordinates × EvalKey × MaskData
private abbrev encMaskUpdateInput : MaskUpdateInput ↪ List Bool :=
  encProd encMaskCoordinates (encProd encEvalKey encMaskData)

private def maskUpdate (p : MaskUpdateInput) : EvalKey :=
  { p.2.1 with transitions := p.2.1.transitions.modify p.1.1 fun layer =>
      layer.modify p.1.2.1 fun d =>
        { d with
          A := d.A.set p.1.2.2 p.2.2.1
          y := d.y.set p.1.2.2 p.2.2.2 } }

set_option maxHeartbeats 500000 in
private theorem maskUpdate_polyTime : ComputableInPolyTime maskUpdate encMaskUpdateInput encEvalKey := by
  let encTail := encProd encEvalKey encMaskData
  let hi := (fst encMaskCoordinates encTail).fst'
  let hh := (fst encMaskCoordinates encTail).snd'.fst'
  let hj := (fst encMaskCoordinates encTail).snd'.snd'
  let hk := (snd encMaskCoordinates encTail).fst'
  let hz := (snd encMaskCoordinates encTail).snd'
  have htrans := encEvalKey_transitions_polyTime hk
  have hlayer := listGetD_binary (encA := encList encTransitionData) [] htrans hi
  have hdata := listGetD_binary (encA := encTransitionData) default hlayer hh
  have hA := listSet_binary_with (encTransitionData_A_polyTime hdata) hj hz.fst'
  have hy := listSet_binary_with (encTransitionData_y_polyTime hdata) hj hz.snd'
  have hnew := encTransitionData_mk_polyTime (encTransitionData_N_polyTime hdata)
    (encTransitionData_N'_polyTime hdata) hA hy (encTransitionData_monomials_polyTime hdata)
  have hreplace := listSet_binary_with htrans hi (listSet_binary_with hlayer hh hnew)
  refine (encEvalKey_mk_polyTime (encEvalKey_boundary_polyTime hk)
    (encEvalKey_inner_polyTime hk) (encEvalKey_keyBits_polyTime hk) hreplace).of_enc_eq fun p => ?_
  simp only [maskUpdate, List.modify_eq_set, List.getD]
  rfl

abbrev MaskPatchInput := MaskCoordinates × View × MaskData
abbrev encMaskPatchInput : MaskPatchInput ↪ List Bool :=
  encProd encMaskCoordinates (encProd encPaillierAux encMaskData)

/-- Fill one masked-exponent position of a typed view. -/
def patchMask (p : MaskPatchInput) : View :=
  p.2.1.setChainMask p.1.1 p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2

theorem patchMask_polyTime : ComputableInPolyTime patchMask encMaskPatchInput encPaillierAux := by
  let e := encMaskPatchInput
  have hc := fst encMaskCoordinates (encProd encPaillierAux encMaskData)
  have hd := (snd encMaskCoordinates (encProd encPaillierAux encMaskData)).snd'
  have hv := (snd encMaskCoordinates (encProd encPaillierAux encMaskData)).fst'
  have he := encPaillierAux_evk_polyTime hv
  have hInput := fst e encEvalKey
  have hKey := encEvaluationKey_key_polyTime (maskUpdate_polyTime.comp
    ((hc.comp hInput).prod ((snd e encEvalKey).prod (hd.comp hInput))))
  have hnone : ComputableInPolyTime (fun _ : MaskPatchInput × Unit => EvaluationKey.empty)
      (encProd e encUnit) encEvaluationKey := const EvaluationKey.empty
  have hzero : ComputableInPolyTime (fun _ : MaskPatchInput × Unit => EvaluationKey.zero)
      (encProd e encUnit) encEvaluationKey := const EvaluationKey.zero
  have hupdated := (encEvaluationKey_elim_polyTime hnone hzero hKey).comp (id'.prod he)
  refine (encPaillierAux_mk_polyTime (encPaillierAux_pk_polyTime hv) hupdated
    (encPaillierAux_challenge_polyTime hv)).of_enc_eq fun a => ?_
  cases a with
  | mk coords data =>
    rcases data with ⟨⟨pk, evk, ct⟩, A, y⟩
    cases evk <;> rfl

abbrev ChainInput := (ℕ × List Bool) × List Bool
abbrev PaillierFormatInput := (ℕ × ℕ × PaillierSlot × List Bool) × (ℕ × ViewFields × ℕ)
abbrev encPaillierFormatInput : PaillierFormatInput ↪ List Bool :=
  encProd (encProd encUnary encPaillierTestAdvice) (encProd encNat (encProd encViewFields encNat))

private def paillierFormat (a : PaillierFormatInput) : List Bool :=
  encChainView (insertPaillierCiphertext a.1.2.2.1 a.1.2.1 a.2.2.2 (viewFromFields a.2.2.1))

theorem exists_paillierFormatter :
    ∃ format : ChainInput → List Bool, ComputableInPolyTime format encAdvisedInput encBits ∧
      ∀ lam t s adv N v c,
        format ((lam, encPaillierTestAdvice (t, s, adv)), encPaillierInput (N, encChainView v, c)) =
          encChainView (v.setChainCiphertext t (paillierPosition s) c) := by
  let e := encPaillierFormatInput
  let eh := encProd encUnary encPaillierTestAdvice
  let ec := encProd encNat (encProd encViewFields encNat)
  have hh := fst eh ec
  have hc := (snd eh ec).snd'
  have hview := insertPaillierCiphertext_polyTime.comp
    (((hh.snd'.fst'.prod hc.snd').prod (viewFromFields_polyTime.comp hc.fst')).prod
      hh.snd'.snd'.fst')
  have h : ComputableInPolyTime paillierFormat e encBits := encChainView_polyTime.comp hview
  obtain ⟨g, hg, hgo⟩ := h.exists_bits_extension
  refine ⟨fun a => g (encAdvisedInput a), hg.comp (encoding_comp id'), ?_⟩
  intro lam t s adv N v c
  change g (e ((lam, t, s, adv), N, viewFields v, c)) = _
  rw [hgo]
  simp only [encBits_apply, paillierFormat, viewFromFields_viewFields, insertPaillierCiphertext_eq]

abbrev encMaskTestAdvice : MaskCoordinates × List Bool ↪ List Bool :=
  encProd encMaskCoordinates encBits

abbrev MaskWords := List (List ℤ) × List ℤ
abbrev encMaskWords : MaskWords ↪ List Bool := encProd (encList (encList encIntBin)) (encList encIntBin)

abbrev MaskFormatInput := (ℕ × MaskCoordinates × List Bool) × (ViewFields × MaskWords)
abbrev encMaskFormatInput : MaskFormatInput ↪ List Bool :=
  encProd (encProd encUnary encMaskTestAdvice) (encProd encViewFields encMaskWords)

private def maskFormat (a : MaskFormatInput) : List Bool :=
  encChainView (patchMask (a.1.2.1, viewFromFields a.2.1,
    a.2.2.1.map (List.map Int.toNat), a.2.2.2.map Int.toNat))

theorem exists_maskFormatter :
    ∃ format : ChainInput → List Bool, ComputableInPolyTime format encAdvisedInput encBits ∧
      ∀ lam (s : MaskSlot) adv v r k d [NeZero r]
        (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r),
        format ((lam, encMaskTestAdvice ((s.layer, s.transition, s.primeIndex), adv)),
            encMaskInput r k d (encChainView v, A, y)) =
          encChainView (v.setChainMask s.layer s.transition s.primeIndex
            (List.ofFn fun i => List.ofFn fun j => (A i j).val) (List.ofFn fun i => (y i).val)) := by
  let eh := encProd encUnary encMaskTestAdvice
  let ed := encProd encViewFields encMaskWords
  have hs := (fst eh ed).snd'.fst'
  have hd := snd eh ed
  have hA := (map (map intBin_toNat)).comp hd.snd'.fst'
  have hy := (map intBin_toNat).comp hd.snd'.snd'
  have hp := patchMask_polyTime.comp (hs.prod
    ((viewFromFields_polyTime.comp hd.fst').prod (hA.prod hy)))
  have h : ComputableInPolyTime maskFormat encMaskFormatInput encBits := encChainView_polyTime.comp hp
  obtain ⟨g, hg, hgo⟩ := h.exists_bits_extension
  refine ⟨fun a => g (encAdvisedInput a), hg.comp (encoding_comp id'), ?_⟩
  intro lam s adv v r k d inst A y
  let rows : List (List ℤ) := List.ofFn fun i : Fin k => List.ofFn fun j : Fin d => ZMod.cast (A i j)
  let vector : List ℤ := List.ofFn fun i : Fin k => ZMod.cast (y i)
  change g (encMaskFormatInput ((lam, (s.layer, s.transition, s.primeIndex), adv), viewFields v,
    rows, vector)) = _
  rw [hgo]
  simp only [encBits_apply, maskFormat, patchMask, viewFromFields_viewFields, rows, vector,
    List.map_ofFn, Function.comp_def, ZMod.cast_eq_val, Int.toNat_natCast]

end LevelledHE.Lib.SecurityFill

end
