module

public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.SE.Sanity.ClosedRows

/-- Seven rows at toy exponent length six, with the empty monomial followed by the singletons. -/
def rowParams : TransitionParams :=
  { t := 20, ell := 6, Kstar := 12, T := 98, P := {7, 11}, R := {3, 5}, W := fun _ => 1, d := 1 }

/-- The size-and-lexicographic dictionary order is the explicit small fixture. -/
theorem row_dictionary : dictionaryList rowParams =
    ([∅, {0}, {1}, {2}, {3}, {4}, {5}] : List (Finset (Fin 6))) := by
  let entries : List (Finset (Fin 6)) := [∅, {0}, {1}, {2}, {3}, {4}, {5}]
  have hset : P2.monomialDictionary 6 1 = entries.toFinset := by decide
  have hnd : entries.Nodup := by decide
  change P2.monomialDictionaryList 6 1 = entries
  unfold P2.monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin 6) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin 6)) ≤ toLex (K.card, K.sort)) entries
  simp [entries, List.pairwise_cons, Prod.Lex.toLex_le_toLex]
  repeat' apply And.intro
  all_goals exact le_of_lt (List.Lex.rel (by decide))

/-- This tape answers successive row draws with `1,2,…`. -/
def nextCoin : StateM ℕ ℕ := fun i => (i, i + 1)

/-- The actual row sampler run with a fixed toy exponent `37` and successive tape answers. -/
def distinctRows : List Pair := (sampleTable rowParams 35 324 324 37 nextCoin).run 1 |>.1

/-- The same fixed toy data with answer `1` on each row. -/
def reusedRows : List Pair := Id.run (sampleTable rowParams 35 324 324 37 (pure 1 : Id ℕ))

theorem distinct_values : distinctRows =
    [(324, 639), (851, 11), (99, 99), (226, 786), (949, 949), (1, 1), (324, 639)] := by
  simp only [distinctRows, sampleTable, row_dictionary]
  decide

/-- Reusing the first draw makes the second first component `324` instead of `851`. -/
theorem distinct_components : (distinctRows.map Prod.fst).take 2 = [324, 851] := by
  simp only [distinctRows, sampleTable, row_dictionary]
  decide

/-- The fixed bit pattern agrees with the comparisons to the empty row on the shared tape. -/
theorem reused_fixture :
    (reusedRows.drop 1).map (fun row => row.2 == (reusedRows.headD (1, 1)).2) =
      [true, false, true, false, false, true] := by
  simp only [reusedRows, sampleTable, row_dictionary]
  decide

/-- The corresponding equality fails with the distinct toy coins. -/
theorem distinct_fixture :
    (distinctRows.drop 1).map (fun row => row.2 == (distinctRows.headD (1, 1)).2) ≠
      [true, false, true, false, false, true] := by
  simp only [distinctRows, sampleTable, row_dictionary]
  decide

end LevelledHE.SE.Sanity.ClosedRows

end
