module

public import LevelledHE.Lib.Efficiency.MonomialStructure
public import LevelledHE.Lib.Security.MonomialValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! Triple and row comparisons for the public dictionary order. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Security

abbrev TripleOrder := ℕ ×ₗ (ℕ ×ₗ ℕ)

abbrev tripleKey (a : TransitionVariable) : TripleOrder := toLex (a.1, toLex a.2)

theorem tripleKey_injective : Function.Injective tripleKey := fun _ _ h => h

abbrev tripleVarOrder (π : TransitionParams) : LinearOrder (Var π) :=
  LinearOrder.lift' (fun v => tripleKey v.val)
    (fun _ _ h => Subtype.ext (tripleKey_injective h))

abbrev rowKey (s : List TransitionVariable) : ℕ ×ₗ List TripleOrder :=
  toLex (s.length, s.map tripleKey)

/-- The variable triples of a set, in increasing field, coordinate and value order. -/
def dictionaryRow {π : TransitionParams} (I : Finset (Var π)) : List TransitionVariable :=
  letI varOrder : LinearOrder (Var π) := tripleVarOrder π
  letI : LE (Var π) := varOrder.toLE
  (I.sort).map Subtype.val

/-- The rows in size order and then lexicographic order, as stored by KeyGen. -/
def dictionaryRows (π : TransitionParams) : List (List TransitionVariable) :=
  (dictionaryList π).map dictionaryRow

theorem mem_dictionaryRow {π : TransitionParams} {I : Finset (Var π)}
    {a : TransitionVariable} :
    a ∈ dictionaryRow I ↔ ∃ v ∈ I, v.val = a := by
  simp [dictionaryRow, List.mem_map]

theorem dictionaryRow_injective (π : TransitionParams) :
    Function.Injective (dictionaryRow (π := π)) := by
  intro I J h
  ext v
  constructor
  · intro hv
    have hmem := (mem_dictionaryRow (I := I)).mpr ⟨v, hv, rfl⟩
    rw [h] at hmem
    obtain ⟨w, hw, hwv⟩ := mem_dictionaryRow.mp hmem
    exact (Subtype.ext hwv : w = v) ▸ hw
  · intro hv
    have hmem := (mem_dictionaryRow (I := J)).mpr ⟨v, hv, rfl⟩
    rw [← h] at hmem
    obtain ⟨w, hw, hwv⟩ := mem_dictionaryRow.mp hmem
    exact (Subtype.ext hwv : w = v) ▸ hw

theorem length_dictionaryRow {π : TransitionParams} (I : Finset (Var π)) :
    (dictionaryRow I).length = I.card := by
  simp [dictionaryRow]

private theorem lex_map_tripleKey {π : TransitionParams} (a b : List (Var π)) :
    List.Lex (· < ·) (a.map fun v => tripleKey v.val) (b.map fun v => tripleKey v.val) ↔
      List.Lex (tripleVarOrder π).lt a b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.map_cons, List.cons_lex_cons_iff, ih]
      have he : tripleKey x.val = tripleKey y.val ↔ x = y :=
        ⟨fun h => Subtype.ext (tripleKey_injective h), congrArg (fun v : Var π => tripleKey v.val)⟩
      rw [he]
      rfl

set_option linter.style.haveILetI false in
theorem pairwise_dictionaryRow {π : TransitionParams} (I : Finset (Var π)) :
    (dictionaryRow I).Pairwise (fun x y => tripleKey x < tripleKey y) := by
  letI varOrder : LinearOrder (Var π) := tripleVarOrder π
  letI : LE (Var π) := varOrder.toLE
  have hle := Finset.pairwise_sort I varOrder.le
  have hne := Finset.sort_nodup I varOrder.le
  apply List.pairwise_map.mpr
  exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1
    (fun e => h.2 (Subtype.ext (tripleKey_injective e)))

set_option linter.style.haveILetI false in
theorem pairwise_dictionaryRows (π : TransitionParams) :
    (dictionaryRows π).Pairwise (fun a b => rowKey a ≤ rowKey b) := by
  letI varOrder : LinearOrder (Var π) := tripleVarOrder π
  letI : LE (Var π) := varOrder.toLE
  let setOrder : LinearOrder (Finset (Var π)) := LinearOrder.lift'
    (fun I => (toLex (I.card, I.sort) : ℕ ×ₗ List (Var π))) (by
      intro I J h
      simpa using congrArg (fun p : ℕ ×ₗ List (Var π) => (ofLex p).2.toFinset) h)
  letI : LinearOrder (Finset (Var π)) := setOrder
  letI : LE (Finset (Var π)) := setOrder.toLE
  have h : (dictionaryList π).Pairwise setOrder.le := by
    change ((dictionary π).sort setOrder.le).Pairwise setOrder.le
    exact Finset.pairwise_sort _ _
  apply List.pairwise_map.mpr
  apply h.imp
  intro I J hIJ
  change (toLex (I.card, I.sort) : ℕ ×ₗ List (Var π)) ≤ toLex (J.card, J.sort) at hIJ
  have hcomp : (I.sort : List (Var π)).map (fun v => tripleKey v.val) ≤
      J.sort.map (fun v => tripleKey v.val) ↔ (I.sort : List (Var π)) ≤ J.sort := by
    rw [← not_lt, ← not_lt]
    change ¬List.Lex (· < ·) _ _ ↔ ¬List.Lex varOrder.lt _ _
    exact not_congr (lex_map_tripleKey _ _)
  unfold rowKey
  rw [Prod.Lex.le_iff]
  simp only [ofLex_toLex, dictionaryRow, List.length_map, Finset.length_sort, List.map_map,
    Function.comp_def, hcomp]
  exact Prod.Lex.le_iff.mp hIJ

end LevelledHE.Lib.Efficiency

end
