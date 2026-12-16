module

public import LevelledHE.Defs.Levelled

/-! The variable list and the ordered dictionary have no repeated entries. The variable-list
lemmas adapt the first version's `Lib/Efficiency/Monomials.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

theorem mem_varTriplesOf {π : TransitionParams} {r r' j a : ℕ} :
    (r', j, a) ∈ varTriplesOf π r ↔ r' = r ∧ j < π.d r ∧ 0 < a ∧ a < r := by
  simp only [varTriplesOf, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_range', Nat.one_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, b, ⟨i, hi, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, hk, by omega, by omega⟩
  · rintro ⟨rfl, hj, ha, har⟩
    exact ⟨j, hj, a, ⟨a - 1, by omega, by omega⟩, rfl, rfl, rfl⟩

theorem nodup_varTriplesOf (π : TransitionParams) (r : ℕ) : (varTriplesOf π r).Nodup := by
  rw [varTriplesOf, List.nodup_flatMap]
  refine ⟨fun j _ => List.Nodup.map (fun a b hab => (congrArg Prod.snd (congrArg Prod.snd hab)))
    (List.nodup_range' 1), List.nodup_range.imp ?_⟩
  intro j k hjk
  apply List.disjoint_left.mpr
  intro x hj hk
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hk
  exact hjk (congrArg (Prod.fst ∘ Prod.snd) hb).symm

theorem nodup_varTriples (π : TransitionParams) : (varTriples π).Nodup := by
  rw [varTriples, List.nodup_flatMap]
  refine ⟨fun r _ => nodup_varTriplesOf π r, (Finset.sort_nodup _ _).imp ?_⟩
  intro r r' hrr'
  apply List.disjoint_left.mpr
  rintro ⟨r₀, j, a⟩ hr hr'
  exact hrr' ((mem_varTriplesOf.mp hr).1.symm.trans (mem_varTriplesOf.mp hr').1)

theorem toFinset_varTriples (π : TransitionParams) : (varTriples π).toFinset = π.varSet := by
  ext ⟨r, j, a⟩
  simp only [List.mem_toFinset, varTriples, List.mem_flatMap, mem_varTriplesOf, rList,
    Finset.mem_sort, TransitionParams.mem_varSet]
  constructor
  · rintro ⟨r', hr', rfl, hj, ha, har⟩
    exact ⟨hr', hj, ha, har⟩
  · rintro ⟨hr, hj, ha, har⟩
    exact ⟨r, hr, rfl, hj, ha, har⟩

theorem length_varTriples (π : TransitionParams) : (varTriples π).length = numVars π := by
  rw [numVars, Fintype.card_coe, ← toFinset_varTriples, List.card_toFinset,
    List.dedup_eq_self.mpr (nodup_varTriples π)]

theorem mem_monomialSets {π : TransitionParams} {I : Finset (Var π)} :
    I ∈ monomialSets π ↔ I ∈ dictionary π := by
  simp [monomialSets, dictionaryList]

theorem toFinset_monomialSets (π : TransitionParams) :
    (monomialSets π).toFinset = dictionary π := by
  ext I
  simp [mem_monomialSets]

theorem nodup_monomialSets (π : TransitionParams) : (monomialSets π).Nodup := by
  simp [monomialSets, dictionaryList]

theorem length_monomialSets (π : TransitionParams) :
    (monomialSets π).length = numMonomials π := by
  rw [monomialSets, dictionaryList, Finset.length_sort]
  rfl

end LevelledHE.Lib.Efficiency

end
