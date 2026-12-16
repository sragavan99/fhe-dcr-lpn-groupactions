module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime

/-! Enumerate sublists subject to an incremental predicate with an explicit bound on the
number of retained entries. Adapted from the first version's
`Lib/EfficiencyAlt/KeyGenTransitionMonomials.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM
open scoped List

variable {α γ : Type}

/-- Enumerate the lists reachable by prepending eligible entries. Every old list is kept. -/
def eligibleSublists (extend : α → List α → Bool) : List α → List (List α)
  | [] => [[]]
  | a :: l => (eligibleSublists extend l).flatMap fun s =>
      if extend a s then [s, a :: s] else [s]

private theorem length_eligibleSublists_le_cons (extend : α → List α → Bool) (a : α)
    (l : List α) : (eligibleSublists extend l).length ≤ (eligibleSublists extend (a :: l)).length := by
  have go (ss : List (List α)) : ss.length ≤
      (ss.flatMap fun s => if extend a s then [s, a :: s] else [s]).length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append]
        split <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact go _

/-- The retained lists are exactly the sublists satisfying the hereditary predicate. -/
theorem eligibleSublists_eq_filter (extend : α → List α → Bool) (keep : List α → Bool)
    (h_empty : keep [] = true) (h_cons : ∀ a s, keep (a :: s) = (keep s && extend a s)) (l : List α) :
    eligibleSublists extend l = l.sublists.filter keep := by
  induction l with
  | nil => simp [eligibleSublists, h_empty]
  | cons a l ih =>
      rw [eligibleSublists, ih, List.sublists_cons, List.bind_eq_flatMap, List.filter_flatMap]
      generalize l.sublists = ss
      induction ss with
      | nil => simp
      | cons s ss ih =>
          cases hk : keep s <;> cases he : extend a s <;>
            simp [hk, he, h_cons, ih]

def eligibleSublistStep (extend : γ → α → List α → Bool) (p : γ) (J : ℕ)
    (ss : List (List α)) (a : α) : List (List α) :=
  (ss.flatMap fun s => if extend p a s then [s, a :: s] else [s]).take J

/-- Enumerate eligible sublists with at most `J` retained entries at every step. -/
def boundedEligibleSublists (extend : γ → α → List α → Bool) (p : γ) (J : ℕ)
    (vars : List α) : List (List α) :=
  vars.reverse.foldl (eligibleSublistStep extend p J) (([[]] : List (List α)).take J)

theorem boundedEligibleSublists_eq (extend : γ → α → List α → Bool) (p : γ) {J : ℕ}
    {vars : List α} (hJ : (eligibleSublists (extend p) vars).length ≤ J) :
    boundedEligibleSublists extend p J vars = eligibleSublists (extend p) vars := by
  induction vars with
  | nil => simpa only [boundedEligibleSublists, List.reverse_nil, List.foldl_nil, eligibleSublists]
      using List.take_of_length_le hJ
  | cons a vars ih =>
      rw [boundedEligibleSublists, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change eligibleSublistStep extend p J (boundedEligibleSublists extend p J vars) a = _
      rw [ih ((length_eligibleSublists_le_cons (extend p) a vars).trans hJ)]
      exact List.take_of_length_le hJ

private theorem polyTime_eligibleSublistStep (encP : γ ↪ List Bool) (enc : α ↪ List Bool)
    (extend : γ → α → List α → Bool)
    (htest : ComputableInPolyTime (fun p : γ × α × List α => extend p.1 p.2.1 p.2.2)
      (encProd encP (encProd enc (encList enc))) encBool) :
    ComputableInPolyTime (fun p : ((γ × ℕ) × List (List α)) × α =>
      eligibleSublistStep extend p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encP encUnary) (encList (encList enc))) enc)
      (encList (encList enc)) := by
  let el := encList enc
  let ei := encProd (encProd (encProd encP encUnary) (encList el)) enc
  let es := encProd ei el
  have hss : ComputableInPolyTime (fun p : ((γ × ℕ) × List (List α)) × α => p.1.2)
      ei (encList el) := by polytime [ei]
  have hJ : ComputableInPolyTime (fun p : ((γ × ℕ) × List (List α)) × α => p.1.1.2)
      ei encUnary := by polytime [ei]
  have hpar : ComputableInPolyTime (fun p : (((γ × ℕ) × List (List α)) × α) × List α => p.1.1.1.1)
      es encP := by polytime [es, ei]
  have ha : ComputableInPolyTime (fun p : (((γ × ℕ) × List (List α)) × α) × List α => p.1.2)
      es enc := by polytime [es, ei]
  have hs := ComputableInPolyTime.snd ei el
  have hnew := ComputableInPolyTime.cons' ha hs
  have hshort := ComputableInPolyTime.cons' hs (ComputableInPolyTime.const [])
  have hlong := ComputableInPolyTime.cons' hs
    (ComputableInPolyTime.cons' hnew (ComputableInPolyTime.const []))
  have h := (htest.comp (hpar.prod (ha.prod hs))).ite hlong hshort
  have hstep : ComputableInPolyTime (fun p : (((γ × ℕ) × List (List α)) × α) × List α =>
      if extend p.1.1.1.1 p.1.2 p.2 then [p.2, p.1.2 :: p.2] else [p.2])
      es (encList el) := by
    simpa only [Function.comp_def] using h
  exact ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.flatMapWithInput hss hstep) hJ

private theorem length_encList_le_of_sublist (enc : α ↪ List Bool) {s t : List α}
    (h : s <+ t) : (encList enc s).length ≤ (encList enc t).length := by
  simp only [Turing.MultiTapeTM.length_encList]
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ih _

theorem polyTime_boundedEligibleSublists (encP : γ ↪ List Bool) (enc : α ↪ List Bool)
    (extend : γ → α → List α → Bool)
    (htest : ComputableInPolyTime (fun p : γ × α × List α => extend p.1 p.2.1 p.2.2)
      (encProd encP (encProd enc (encList enc))) encBool) :
    ComputableInPolyTime (fun p : (γ × ℕ) × List α => boundedEligibleSublists extend p.1.1 p.1.2 p.2)
      (encProd (encProd encP encUnary) (encList enc)) (encList (encList enc)) := by
  let ep := encProd encP encUnary
  let ei := encProd ep (encList enc)
  have hJ := (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst ep (encList enc))
  have hvars := ComputableInPolyTime.snd ep (encList enc)
  have hlenJ : PolyBounded (fun p => (ei p).length) (fun p => p.1.2) := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using hJ.polyBounded_length
  have hsize := hlenJ.mul (((PolyBounded.const 2).mul hvars.polyBounded_length).add (.const 1))
  let inv (p : (γ × ℕ) × List α) (consumed : List α) (acc : List (List α)) : Prop :=
    acc.length ≤ p.1.2 ∧ ∀ s ∈ acc, s <+ consumed.reverse
  refine (ComputableInPolyTime.foldlWith_spec
    (step := fun p ss a => eligibleSublistStep extend p.1 p.2 ss a)
    (ComputableInPolyTime.fst ep (encList enc))
    ((ComputableInPolyTime.listReverse enc).comp hvars)
    (ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.const (encOut := encList (encList enc)) [[]]) hJ)
    (polyTime_eligibleSublistStep encP enc extend htest) inv ?_ ?_ hsize ?_).1
  · intro p
    refine ⟨by simp only [List.length_take]; exact min_le_left _ _, ?_⟩
    intro s hs
    have heq : s = [] := List.mem_singleton.mp (List.mem_of_mem_take hs)
    subst s
    exact List.nil_sublist _
  · intro p pref ss a _ h
    refine ⟨by simp only [eligibleSublistStep, List.length_take]; exact min_le_left _ _, ?_⟩
    intro s hs
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hs)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    split at hs
    · rcases List.mem_cons.mp hs with (rfl | hs)
      · exact (h.2 s ht).cons a
      · have heq := List.mem_singleton.mp hs
        subst s
        exact (h.2 t ht).cons_cons a
    · have heq := List.mem_singleton.mp hs
      subst s
      exact (h.2 t ht).cons a
  · intro p pref ss hp h
    refine length_encList_le_mul (encList enc) h.1 (fun s hs => ?_)
    apply length_encList_le_of_sublist enc
    exact (h.2 s hs).trans (by simpa only [Function.comp_def, List.reverse_reverse] using hp.sublist.reverse)

end LevelledHE.Lib.Efficiency

end
