module

public import LevelledHE.Lib.SecurityFill.Format
import Mathlib.Data.List.GetD

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Probability Lib.Security

/-- Forget the prime attached to a mask's chain position. -/
def positionSlot : ChainPosition → PaillierSlot ⊕ MaskSlot
  | .challenge => .inl .challenge
  | .keyBit i j => .inl (.keyBit i j)
  | .monomial i h j => .inl (.monomial i h j)
  | .masked i h j _ => .inr ⟨i, h, j⟩

theorem positionSlot_paillier (s : PaillierSlot) : positionSlot (paillierPosition s) = .inl s := by
  cases s <;> rfl

theorem positionSlot_mask (P : SchemeParams) (s : MaskSlot) :
    positionSlot (maskPosition P s) = .inr s := rfl

theorem getD_positions_slotAt (P : SchemeParams) (L k : ℕ) (hk : k < chainSlots P L) :
    (positions P L).getD k .challenge =
      (slotAt P k).elim paillierPosition (maskPosition P) := by
  have hs := slotAt_valid P L k hk
  cases he : slotAt P k with
  | inl s =>
    rw [he] at hs
    exact hs.2 ▸ getD_positions_paillier P L s hs.1
  | inr s =>
    rw [he] at hs
    exact hs.2 ▸ getD_positions_mask P L s hs.1

private theorem eq_of_positionSlot_eq {P : SchemeParams} {L : ℕ} {s s' : ChainPosition}
    (hs : s ∈ positions P L) (hs' : s' ∈ positions P L) (h : positionSlot s = positionSlot s') :
    s = s' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
  have hi' : i < chainSlots P L := (length_positions P L) ▸ hi
  have hj' : j < chainSlots P L := (length_positions P L) ▸ hj
  rw [← List.getD_eq_getElem _ .challenge hi, ← List.getD_eq_getElem _ .challenge hj,
    getD_positions_slotAt P L i hi', getD_positions_slotAt P L j hj'] at h ⊢
  have hinv (a : PaillierSlot ⊕ MaskSlot) :
      positionSlot (a.elim paillierPosition (maskPosition P)) = a := by
    cases a
    · exact positionSlot_paillier _
    · exact positionSlot_mask P _
  rw [hinv, hinv] at h
  exact congrArg (Sum.elim paillierPosition (maskPosition P)) h

/-- The receiving modulus used by the frozen replacement at a ciphertext position. -/
def replacementModulus (s : ChainPosition) (ek : EvalKey) : ℕ :=
  match s with
  | .challenge => ek.boundary.getD 0 0
  | .keyBit i _ => (ek.inner.getD i []).getD 0 (ek.boundary.getD (i + 1) 0)
  | .monomial i h _ => ((ek.transitions.getD i []).getD h default).N'
  | .masked _ _ _ _ => 0

private def setVector (v : View) (i h j : ℕ) (y : List ℕ) : View :=
  match v.evk with
  | .key ek =>
    let transitions := ek.transitions.modify i fun layer =>
      layer.modify h fun d => { d with y := d.y.set j y }
    { v with evk := .key { ek with transitions := transitions } }
  | _ => v

private theorem set_getD (xs : List (List (List ℕ))) (i : ℕ) : xs.set i (xs.getD i []) = xs := by
  change xs.set i (xs[i]?.getD default) = xs
  simpa only [id_eq, List.modify_id] using (List.modify_eq_set id i xs).symm

private theorem setChainMask_setVector (v : View) (i h j : ℕ) (y : List ℕ) (ek : EvalKey)
    (he : v.evk = .key ek) :
    v.setChainMask i h j (((ek.transitions.getD i []).getD h default).A.getD j []) y =
      setVector v i h j y := by
  have hset (d : TransitionData) : d.A.set j (d.A[j]?.getD []) = d.A :=
    set_getD d.A j
  have hd (o : Option (List TransitionData)) : o.getD default = o.getD [] := rfl
  simp only [View.setChainMask, setVector, he, List.modify_eq_set, List.getD, hd, hset]

private def replacementPatch (t : ℕ) (s : ChainPosition) (z : ℕ × List ℕ) (v : View) : View :=
  match s with
  | .masked i h j _ => setVector v i h j z.2
  | _ => v.setChainCiphertext t s z.1

private noncomputable def replacementLaw (t : ℕ) (s : ChainPosition) (v : View) :
    PMF (ℕ × List ℕ) :=
  match v.evk, s with
  | .key _, .masked _ _ _ r =>
    (((List.range (4 * t)).mapM fun _ => drawField t r).exactEval).map fun y => (0, y)
  | .key ek, _ => (drawUnit t (replacementModulus s ek)).exactEval.map fun c => (c, [])
  | _, _ => PMF.pure (0, [])

theorem replaceChainValue_ciphertext (t : ℕ) (s : PaillierSlot) (v : View) (ek : EvalKey)
    (he : v.evk = .key ek) :
    replaceChainValue t (paillierPosition s) v =
      (drawUnit t (replacementModulus (paillierPosition s) ek)).exactEval.map
        (v.setChainCiphertext t (paillierPosition s)) := by
  cases s <;> simp only [replaceChainValue, paillierPosition, replacementModulus, he]

private theorem replaceChainValue_eq (t : ℕ) (s : ChainPosition) (v : View) :
    replaceChainValue t s v = (replacementLaw t s v).map (fun z => replacementPatch t s z v) := by
  rcases v with ⟨pk, evk, c⟩
  cases evk <;> cases s <;>
    simp only [replaceChainValue, replacementLaw, replacementPatch, replacementModulus,
      PMF.map_comp, PMF.pure_map, Function.comp_def]
  all_goals try rfl
  apply congrArg (fun f => PMF.map f _)
  funext y
  exact setChainMask_setVector _ _ _ _ _ _ rfl

private theorem modify_comm {α : Type} (xs : List α) (i j : ℕ) (f g : α → α)
    (h : i = j → ∀ a, g (f a) = f (g a)) :
    (xs.modify i f).modify j g = (xs.modify j g).modify i f := by
  by_cases he : i = j
  · subst j
    simp only [List.modify_modify_eq, Function.comp_def, h rfl]
  · exact List.modify_modify_ne f g xs he

private theorem patch_comm (t : ℕ) {s s' : ChainPosition} (h : positionSlot s ≠ positionSlot s')
    (a b : ℕ × List ℕ) (v : View) :
    replacementPatch t s' b (replacementPatch t s a v) =
      replacementPatch t s a (replacementPatch t s' b v) := by
  rcases v with ⟨pk, evk, c⟩
  cases evk with
  | empty => cases s <;> cases s' <;> rfl
  | zero => cases s <;> cases s' <;> rfl
  | key ek =>
    cases s <;> cases s' <;>
      simp only [positionSlot, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at h
    all_goals try contradiction
    all_goals
      simp only [replacementPatch, View.setChainCiphertext, setVector,
        View.mk.injEq, EvaluationKey.key.injEq, EvalKey.mk.injEq, true_and, and_true]
    all_goals
      apply modify_comm
      intro he row
      subst_vars
    all_goals
      first
      | apply List.set_comm
        intro hEq
        subst_vars
        exact h rfl
      | apply modify_comm
        intro he data
        subst_vars
        first
        | rfl
        | congr 1
          apply List.set_comm
          intro e
          subst_vars
          exact h rfl

private theorem getD_modify_preserved {α β : Type} (xs : List α) (i j : ℕ) (d : α) (f : α → α)
    (g : α → β) (h : ∀ a, g (f a) = g a) :
    g ((xs.modify i f).getD j d) = g (xs.getD j d) := by
  by_cases hj : j < xs.length
  · have hj' : j < (xs.modify i f).length := by simpa using hj
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj', List.getElem_modify]
    split
    · apply h
    · rfl
  · have hj' : (xs.modify i f).length ≤ j := by simpa only [List.length_modify] using le_of_not_gt hj
    rw [List.getD_eq_default _ _ hj', List.getD_eq_default _ _ (le_of_not_gt hj)]

private theorem replacementModulus_modify_transition (i h : ℕ) (f : TransitionData → TransitionData)
    (hf : ∀ tr, (f tr).N' = tr.N') (ek : EvalKey) (s : ChainPosition) :
    replacementModulus s { ek with transitions := ek.transitions.modify i (fun row => row.modify h f) } =
      replacementModulus s ek := by
  cases s <;> simp only [replacementModulus]
  rename_i i' h' j'
  have hInner (row : List TransitionData) :
      ((row.modify h f).getD h' default).N' = (row.getD h' default).N' :=
    getD_modify_preserved row h h' default f TransitionData.N' hf
  exact getD_modify_preserved ek.transitions i i' [] (fun row => row.modify h f)
    (fun row => (row.getD h' default).N') hInner

private theorem replacementLaw_patch (t : ℕ) (s s' : ChainPosition) (z : ℕ × List ℕ) (v : View) :
    replacementLaw t s (replacementPatch t s' z v) = replacementLaw t s v := by
  rcases v with ⟨pk, evk, c⟩
  cases evk with
  | empty => cases s' <;> rfl
  | zero => cases s' <;> rfl
  | key ek =>
    cases s' <;> cases s <;>
      simp only [replacementLaw, replacementPatch, View.setChainCiphertext, setVector]
    all_goals try rfl
    all_goals
      apply congrArg (fun N => (drawUnit t N).exactEval.map (fun c => (c, [])))
      apply replacementModulus_modify_transition
      intro tr
      rfl

theorem replaceChainValue_reinsertCiphertext (t N c : ℕ) (s : PaillierSlot) (v : View)
    (hN : ∀ ek, v.evk = .key ek → replacementModulus (paillierPosition s) ek = N) :
    replaceChainValue t (paillierPosition s) (v.setChainCiphertext t (paillierPosition s) c) =
      (drawUnit t N).exactEval.map (v.setChainCiphertext t (paillierPosition s)) := by
  have he (z : ℕ × List ℕ) :
      replacementPatch t (paillierPosition s) z v = v.setChainCiphertext t (paillierPosition s) z.1 := by
    cases s <;> rfl
  rw [replaceChainValue_eq, ← he (c, []), replacementLaw_patch, he (c, [])]
  cases hv : v.evk with
  | empty =>
    have hs (x : ℕ) : v.setChainCiphertext t (paillierPosition s) x = v := by
      cases s <;> simp only [View.setChainCiphertext, paillierPosition, hv]
    rw [hs, show v.setChainCiphertext t (paillierPosition s) = Function.const ℕ v from funext hs]
    cases s <;>
      simp only [paillierPosition, replacementLaw, hv, PMF.pure_map, replacementPatch,
        View.setChainCiphertext, PMF.map_const]
  | zero =>
    have hs (x : ℕ) : v.setChainCiphertext t (paillierPosition s) x = v := by
      cases s <;> simp only [View.setChainCiphertext, paillierPosition, hv]
    rw [hs, show v.setChainCiphertext t (paillierPosition s) = Function.const ℕ v from funext hs]
    cases s <;>
      simp only [paillierPosition, replacementLaw, hv, PMF.pure_map, replacementPatch,
        View.setChainCiphertext, PMF.map_const]
  | key ek =>
    have hLaw : replacementLaw t (paillierPosition s) v =
        (drawUnit t N).exactEval.map (fun z => (z, [])) := by
      rw [← hN ek hv]
      cases s <;> simp only [paillierPosition, replacementLaw, hv]
    rw [hLaw, PMF.map_comp]
    exact congrArg (fun f => (drawUnit t N).exactEval.map f) (funext fun z => by
      cases s <;> simp only [paillierPosition, Function.comp_def, replacementPatch, setChainCiphertext_replace])

private theorem setVector_setChainMask (v : View) (i h j : ℕ) (A : List (List ℕ)) (x y : List ℕ) :
    setVector (v.setChainMask i h j A x) i h j y = v.setChainMask i h j A y := by
  rcases v with ⟨pk, evk, c⟩
  cases evk <;>
    simp only [View.setChainMask, setVector, List.modify_modify_eq, Function.comp_def, List.set_set]

theorem replaceChainValue_reinsertMask (t i h j r : ℕ) (v : View) (A : List (List ℕ))
    (y : List ℕ) :
    replaceChainValue t (.masked i h j r) (v.setChainMask i h j A y) =
      (((List.range (4 * t)).mapM fun _ => drawField t r).exactEval).map
        (v.setChainMask i h j A) := by
  rw [replaceChainValue_eq]
  cases hv : v.evk with
  | empty =>
    rw [show v.setChainMask i h j A = Function.const (List ℕ) v from
      funext fun _ => by simp only [View.setChainMask, hv, Function.const_apply]]
    simp only [Function.const_apply, hv, replacementLaw, replacementPatch, PMF.pure_map,
      setVector, PMF.map_const]
  | zero =>
    rw [show v.setChainMask i h j A = Function.const (List ℕ) v from
      funext fun _ => by simp only [View.setChainMask, hv, Function.const_apply]]
    simp only [Function.const_apply, hv, replacementLaw, replacementPatch, PMF.pure_map,
      setVector, PMF.map_const]
  | key ek =>
    have hLaw : replacementLaw t (.masked i h j r) (v.setChainMask i h j A y) =
        (((List.range (4 * t)).mapM fun _ => drawField t r).exactEval).map
          (fun u => (0, u)) := by simp only [View.setChainMask, hv, replacementLaw]
    rw [hLaw, PMF.map_comp]
    simp only [Function.comp_def, replacementPatch, setVector_setChainMask]

theorem replaceChainValue_commute (P : SchemeParams) (L : ℕ) (s s' : ChainPosition)
    (hs : s ∈ positions P L) (hs' : s' ∈ positions P L) (μ : PMF View) :
    (μ.bind (replaceChainValue P.t s)).bind (replaceChainValue P.t s') =
      (μ.bind (replaceChainValue P.t s')).bind (replaceChainValue P.t s) := by
  by_cases he : positionSlot s = positionSlot s'
  · rw [eq_of_positionSlot_eq hs hs' he]
  simp only [replaceChainValue_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def, replacementLaw_patch]
  apply congrArg (PMF.bind μ)
  funext v
  simp only [PMF.map, patch_comm P.t he]
  exact PMF.bind_comm _ _ _

/-- The suffix can be replaced from the last slot to the first, since each replacement commutes
with the other replacements while retaining the moduli and matrices. -/
theorem chainSuffixLaw_eq_foldr (P : SchemeParams) (L cut : ℕ) (μ : PMF View) :
    chainSuffixLaw P.t (positions P L) cut μ =
      ((positions P L).drop cut).foldr (fun s law => law.bind (replaceChainValue P.t s)) μ := by
  unfold chainSuffixLaw
  rw [← List.foldl_reverse]
  exact ((List.reverse_perm _).symm).foldl_eq' (fun s hs s' hs' =>
    replaceChainValue_commute P L s s' (List.mem_of_mem_drop hs) (List.mem_of_mem_drop hs')) μ

theorem chainSuffixLaw_eq_chainHybrid_of_adjacent (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (hAdj : ∀ k < chainSlots (S.prm lam) L,
      ((chainHybrid S lam L b (k + 1)).exactEval).bind
          (replaceChainValue (S.prm lam).t ((positions (S.prm lam) L).getD k .challenge)) =
        (chainHybrid S lam L b k).exactEval)
    (cut : ℕ) (hcut : cut ≤ chainSlots (S.prm lam) L) :
    chainSuffixLaw (S.prm lam).t (positions (S.prm lam) L) cut (S.chainView lam L b).exactEval =
      (chainHybrid S lam L b cut).exactEval := by
  let P := S.prm lam
  let ℓ := chainSlots P L
  induction hcut using Nat.decreasingInduction with
  | self =>
    rw [chainSuffixLaw, List.drop_of_length_le (by rw [length_positions]), List.foldl_nil,
      chainHybrid_all]
  | of_succ k hk ih =>
    have hk' : k < (positions P L).length := (length_positions P L).symm ▸ hk
    rw [chainSuffixLaw_eq_foldr] at ih ⊢
    rw [List.drop_eq_getElem?_toList_append (i := k), List.getElem?_eq_getElem hk',
      Option.toList_some, List.singleton_append, List.foldr_cons, ih,
      ← List.getD_eq_getElem _ .challenge hk', hAdj k hk]

end LevelledHE.Lib.SecurityFill

end
