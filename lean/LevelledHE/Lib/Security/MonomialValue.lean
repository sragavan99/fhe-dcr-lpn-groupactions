module

public import LevelledHE.Defs.Levelled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-! Testing the indicator variables from one supplied dictionary monomial.
Adapted from the first version’s `Lib/EfficiencyAlt/KeyGenTransitionEncrypt.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Turing.MultiTapeTM

abbrev TransitionVariable := ℕ × ℕ × ℕ

abbrev encTransitionVariable : TransitionVariable ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

/-- Check that each variable in a monomial has its indicated value in the sampled masks. -/
def monomialValueList (rs : List ℕ) (f : List (List ℕ)) (s : List TransitionVariable) : ℕ :=
  if s.all (fun v => (f.getD (rs.idxOf v.1) []).getD v.2.1 0 == v.2.2) then 1 else 0

theorem monomialValueList_eq (π : TransitionParams) (f : List (List ℕ))
    (s : List TransitionVariable) (hs : ∀ v ∈ s, v ∈ π.varSet) :
    monomialValueList (rList π) f s =
      monomialValue π f ((s.filterMap (toVar π)).toFinset) := by
  classical
  unfold monomialValueList monomialValue
  apply if_congr ?_ rfl rfl
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hv)
    have ht : toVar π x = some ⟨x, hs x hx⟩ := by simp only [toVar, dite_eq_left (hs x hx)]
    have hvx : v = ⟨x, hs x hx⟩ := Option.some.inj (he.symm.trans ht)
    subst v
    exact beq_iff_eq.mp (h x hx)
  · intro h x hx
    let v : Var π := ⟨x, hs x hx⟩
    have hv : v ∈ (s.filterMap (toVar π)).toFinset :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨x, hx, by simp only [toVar, dite_eq_left (hs x hx), v]⟩)
    exact beq_iff_eq.mpr (h v hv)

/-- Listing the underlying triples of a dictionary element preserves its mask value. -/
theorem monomialValueList_eq_of_finset (π : TransitionParams) (f : List (List ℕ))
    (I : Finset (Var π)) :
    monomialValueList (rList π) f (I.toList.map Subtype.val) = monomialValue π f I := by
  have hvalid (v : TransitionVariable) (hv : v ∈ I.toList.map Subtype.val) : v ∈ π.varSet := by
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
    exact v'.property
  rw [monomialValueList_eq π f _ hvalid]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filterMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
    have hto : toVar π u.val = some u := by
      simp only [toVar, dite_eq_left u.property]
    exact (Option.some.inj (hto.symm.trans he)) ▸ hu
  · intro hv
    exact ⟨v.val, ⟨v, hv, rfl⟩, by simp only [toVar, dite_eq_left v.property]⟩

abbrev MonomialValueInput := List ℕ × List (List ℕ) × List TransitionVariable

/-- The ordered primes, mask coordinates and the variables of one monomial. -/
abbrev encMonomialValueInput : MonomialValueInput ↪ List Bool :=
  encProd (encList encNat) (encProd (encList (encList encNat)) (encList encTransitionVariable))

set_option maxHeartbeats 500000 in
theorem polyTime_monomialValueList :
    ComputableInPolyTime (fun p : MonomialValueInput => monomialValueList p.1 p.2.1 p.2.2)
      encMonomialValueInput encNat := by
  let ev := encProd encMonomialValueInput encTransitionVariable
  have hr : ComputableInPolyTime (fun q : MonomialValueInput × TransitionVariable => (q.1.1, q.2.1))
      ev (encProd (encList encNat) encNat) :=
    by polytime [ev, encMonomialValueInput, encTransitionVariable]
  have hidx := (ComputableInPolyTime.idxOf encNat).comp hr
  have hmasks : ComputableInPolyTime (fun q : MonomialValueInput × TransitionVariable => q.1.2.1)
      ev (encList (encList encNat)) := by polytime [ev, encMonomialValueInput]
  have hrow : ComputableInPolyTime (fun q : MonomialValueInput × TransitionVariable =>
      q.1.2.1.getD (q.1.1.idxOf q.2.1) []) ev (encList encNat) :=
    (ComputableInPolyTime.listGetD (encA := encList encNat) []).comp (hmasks.prod hidx)
  have hval : ComputableInPolyTime (fun q : MonomialValueInput × TransitionVariable =>
      (q.1.2.1.getD (q.1.1.idxOf q.2.1) []).getD q.2.2.1 0) ev encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrow
      (by polytime [ev, encTransitionVariable])
  have htest : ComputableInPolyTime (fun q : MonomialValueInput × TransitionVariable =>
      (q.1.2.1.getD (q.1.1.idxOf q.2.1) []).getD q.2.2.1 0 == q.2.2.2) ev encBool :=
    ComputableInPolyTime.beq hval (by polytime [ev, encTransitionVariable])
  have hlist : ComputableInPolyTime (fun p : MonomialValueInput => p.2.2)
      encMonomialValueInput (encList encTransitionVariable) := by polytime [encMonomialValueInput]
  have hall := ComputableInPolyTime.allWithInput
    (test := fun p v => (p.2.1.getD (p.1.idxOf v.1) []).getD v.2.1 0 == v.2.2) hlist htest
  exact hall.ite (.const 1) (.const 0)

end LevelledHE.Lib.Security

end
