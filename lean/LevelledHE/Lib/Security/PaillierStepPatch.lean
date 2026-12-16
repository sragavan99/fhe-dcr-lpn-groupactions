module

public import LevelledHE.Lib.Security.PaillierStepInsert
import LevelledHE.Sanity.Chain

/-! Replace the sampled entry at a physical modulus place. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepPatch.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

def updateModulusTable {α : Type} (s : ModulusPlace) (f : α → α)
    (table : List α × List (List α)) : List α × List (List α) :=
  match s with
  | .boundary i => (updateAt i f table.1, table.2)
  | .inner i h => (table.1, updateAt i (updateAt h f) table.2)

private theorem bind_congr_arg {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} {p : m α} {q : m β} {f : α → β}
    (h : f <$> p = q) (k : β → m γ) :
    (p >>= fun a => k (f a)) = q >>= k := by
  rw [← h, bind_map_left]

/-- Applying a function to the selected table entry changes only the selected draw. -/
theorem updateModulusTable_draw {α : Type} (L Γ : ℕ) (s : ModulusPlace)
    (p q : DrawComp α) (f : α → α) :
    updateModulusTable s f <$> drawModulusTable L Γ s p q =
      drawModulusTable L Γ s p (f <$> q) := by
  have traverse (k j : ℕ) :
      updateAt j f <$> (List.range k).mapM (fun i => if i = j then q else p) =
        (List.range k).mapM (fun i => if i = j then f <$> q else p) := by
    unfold updateAt
    rw [mapIdx_mapM_range]
    refine listMapM_congr _ fun i _ => ?_
    by_cases h : i = j
    · simp only [h, eq_self, ite_true]
    · simp only [ite_eq_right h, id_map']
  cases s with
  | boundary i =>
    simp only [drawModulusTable, map_bind, map_pure, updateModulusTable, reduceCtorEq,
      ModulusPlace.boundary.injEq, ite_false]
    exact bind_congr_arg (traverse (L + 1) i) (fun boundary => do
      let inner ← (List.range L).mapM fun _ => (List.range Γ).mapM fun _ => p
      pure (boundary, inner))
  | inner i h =>
    simp only [drawModulusTable, map_bind, map_pure, updateModulusTable, reduceCtorEq,
      ModulusPlace.inner.injEq, ite_false]
    congr 1
    funext boundary
    refine bind_congr_arg (f := updateAt i (updateAt h f)) ?_ (fun inner => pure (boundary, inner))
    unfold updateAt
    rw [mapIdx_mapM_range]
    refine listMapM_congr _ fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [eq_self, true_and, ite_true]
      exact traverse Γ h
    · simp only [hj, false_and, ite_false, id_map']

private theorem mapM_updateAt_commute {α β : Type} (i : ℕ) (xs : List α)
    (f : α → Option β) (p : α → α) (q : β → β) (hp : ∀ a, f (p a) = q <$> f a) :
    (updateAt i p xs).mapM f = updateAt i q <$> xs.mapM f := by
  calc
    _ = xs.zipIdx.mapM (fun x => f (if x.2 = i then p x.1 else x.1)) := by
      simp only [updateAt, List.mapIdx_eq_zipIdx_map, List.mapM_map, Function.comp_def]
    _ = updateAt i q <$> xs.zipIdx.mapM (fun x => f x.1) := by
      unfold updateAt
      rw [mapIdx_mapM_zipIdx]
      refine listMapM_congr _ fun x _ => ?_
      by_cases hx : x.2 = i
      · simp only [hx, eq_self, ite_true, hp]
      · simp only [ite_eq_right hx, id_map']
    _ = _ := by
      change updateAt i q <$> xs.zipIdx.mapM (f ∘ Prod.fst) = updateAt i q <$> xs.mapM f
      rw [← List.mapM_map, List.zipIdx_map_fst]

/-- Collect the successful factor table, with prime exhaustion represented by none. -/
def collectModulusTable {α : Type} (raw : List (Option α) × List (List (Option α))) :
    Option (List α × List (List α)) := do
  let b ← raw.1.mapM id
  let i ← raw.2.mapM (·.mapM id)
  pure (b, i)

theorem collectModulusTable_update {α : Type} (s : ModulusPlace) (f : α → α)
    (raw : List (Option α) × List (List (Option α))) :
    collectModulusTable (updateModulusTable s (Option.map f) raw) =
      updateModulusTable s f <$> collectModulusTable raw := by
  cases s with
  | boundary i =>
    simp only [collectModulusTable, updateModulusTable, map_bind, map_pure]
    rw [mapM_updateAt_commute i raw.1 id (Option.map f) f (fun _ => rfl), bind_map_left]
  | inner i h =>
    simp only [collectModulusTable, updateModulusTable, map_bind, map_pure]
    congr 1
    funext b
    rw [mapM_updateAt_commute i raw.2 (·.mapM id) (updateAt h (Option.map f)) (updateAt h f)
      (fun xs => mapM_updateAt_commute h xs id (Option.map f) f (fun _ => rfl)), bind_map_left]

theorem getD_updateAt_ne {α : Type} (xs : List α) (f : α → α) {i j : ℕ} (h : j ≠ i) (d : α) :
    (updateAt i f xs).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · have hj' : j < (updateAt i f xs).length := by simpa only [updateAt, List.length_mapIdx] using hj
    rw [List.getD_eq_getElem _ _ hj']
    simp only [List.getD_eq_getElem _ _ hj, updateAt,
      List.getElem_mapIdx, ite_eq_right h]
  · have hj' : (updateAt i f xs).length ≤ j := by
      simpa only [updateAt, List.length_mapIdx] using Nat.le_of_not_lt hj
    rw [List.getD_eq_default _ _ hj', List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]

theorem getD_updateAt_self {α : Type} (xs : List α) (f : α → α) (i : ℕ)
    (hi : i < xs.length) (d : α) :
    (updateAt i f xs).getD i d = f (xs.getD i d) := by
  have hi' : i < (updateAt i f xs).length := by simpa only [updateAt, List.length_mapIdx] using hi
  rw [List.getD_eq_getElem _ _ hi']
  simp only [List.getD_eq_getElem _ _ hi, updateAt,
    List.getElem_mapIdx, eq_self, ite_true]

/-- Validity of a physical place in a pair of concrete tables. -/
def ModulusPlace.InTable {α : Type} (s : ModulusPlace) (table : List α × List (List α)) : Prop :=
  match s with
  | .boundary i => i < table.1.length
  | .inner i h => i < table.2.length ∧ h < (table.2.getD i []).length

/-- Public modulus lookup in the patched factor tables is lookup with an override at the selected
place. The override is indexed by the place, so equal moduli sampled elsewhere are unchanged. -/
theorem rawTableModulus_update (s : ModulusPlace) (pq : ℕ × ℕ)
    (table : List (ℕ × ℕ) × List (List (ℕ × ℕ))) (hs : s.InTable table) :
    let patched := updateModulusTable s (fun _ => pq) table
    rawTableModulus patched.1 patched.2 =
      readModulusTable table.1 table.2 s (modOf pq) := by
  funext place
  cases s <;> cases place <;> simp only [rawTableModulus, readModulusTable, updateModulusTable,
    reduceCtorEq, ite_false, ModulusPlace.boundary.injEq, ModulusPlace.inner.injEq,
    ModulusPlace.InTable] at hs ⊢
  · rename_i i j
    by_cases h : j = i
    · subst j
      simp only [eq_self, ite_true, getD_updateAt_self _ _ _ hs]
    · simp only [ite_eq_right h, getD_updateAt_ne _ _ h]
  · rename_i i h j k
    by_cases hi : j = i
    · subst j
      have hr : i < table.2.length := hs.1
      simp only [getD_updateAt_self _ _ _ hr, eq_self, true_and]
      by_cases hk : k = h
      · subst k
        simp only [getD_updateAt_self _ _ _ hs.2, eq_self, ite_true]
      · simp only [ite_eq_right hk, getD_updateAt_ne _ _ hk]
    · simp only [getD_updateAt_ne _ _ hi, hi, false_and, ite_false]

/-- If a lookup differs from the selected place, patching its pair of factors has no effect. -/
theorem rawTableModulus_update_other (s : ModulusPlace) (pq : ℕ × ℕ)
    (table : List (ℕ × ℕ) × List (List (ℕ × ℕ))) (hs : s.InTable table)
    {place : ModulusPlace} (hp : place ≠ s) :
    let patched := updateModulusTable s (fun _ => pq) table
    rawTableModulus patched.1 patched.2 place = rawTableModulus table.1 table.2 place := by
  dsimp only
  rw [rawTableModulus_update s pq table hs]
  simp only [readModulusTable, ite_eq_right hp]
  rfl

theorem collectModulusTable_eq_some {α : Type} (raw : List (Option α) × List (List (Option α)))
    (table : List α × List (List α)) :
    collectModulusTable raw = some table ↔
      raw.1.mapM id = some table.1 ∧ raw.2.mapM (·.mapM id) = some table.2 := by
  cases table
  cases hb : raw.1.mapM id <;> cases hi : raw.2.mapM (·.mapM id) <;>
    simp [collectModulusTable, hb, hi]

/-- The two traversals of the table produce precisely their prescribed lengths. -/
theorem supportWith_drawModulusTable_shape {α : Type}
    {possible : SamplerRequest → Set (Option ℕ)} {L Γ : ℕ} {s : ModulusPlace}
    {p q : DrawComp α} {raw : List α × List (List α)}
    (hr : raw ∈ OracleComp.supportWith possible (drawModulusTable L Γ s p q)) :
    raw.1.length = L + 1 ∧ raw.2.length = L ∧
      ∀ i < L, (raw.2.getD i []).length = Γ := by
  simp only [drawModulusTable, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
  obtain ⟨b, hb, inner, hi, rfl⟩ := hr
  have hb' := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hb
  have hi' := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hi
  have hbL : b.length = L + 1 := by simpa only [List.length_range] using hb'.length_eq.symm
  have hiL : inner.length = L := by simpa only [List.length_range] using hi'.length_eq.symm
  refine ⟨hbL, hiL, fun i hL => ?_⟩
  have h1 : i < (List.range L).length := by simpa only [List.length_range] using hL
  have h2 : i < inner.length := hiL ▸ hL
  have hh := Sanity.Chain.forall₂_getElem hi' i h1 h2
  have hrows := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hh
  rw [List.getD_eq_getElem _ _ h2]
  simpa only [List.length_range] using hrows.length_eq.symm

theorem collectedModulusTable_shape {α : Type} {L Γ : ℕ}
    {raw : List (Option α) × List (List (Option α))} {table : List α × List (List α)}
    (hCollect : collectModulusTable raw = some table)
    (hShape : raw.1.length = L + 1 ∧ raw.2.length = L ∧ ∀ i < L, (raw.2.getD i []).length = Γ) :
    table.1.length = L + 1 ∧ table.2.length = L ∧ ∀ i < L, (table.2.getD i []).length = Γ := by
  obtain ⟨hb, hi⟩ := (collectModulusTable_eq_some raw table).mp hCollect
  have hb' := List.mapM_eq_some_iff_forall₂.mp hb
  have hi' := List.mapM_eq_some_iff_forall₂.mp hi
  have hTbl : table.2.length = L := hi'.length_eq.symm.trans hShape.2.1
  refine ⟨hb'.length_eq.symm.trans hShape.1, hTbl, fun i hiL => ?_⟩
  have hi'₁ : i < raw.2.length := hShape.2.1 ▸ hiL
  have hi'₂ : i < table.2.length := hTbl ▸ hiL
  have hrow := List.mapM_eq_some_iff_forall₂.mp (Sanity.Chain.forall₂_getElem hi' i hi'₁ hi'₂)
  rw [List.getD_eq_getElem _ _ hi'₂, ← hrow.length_eq]
  simpa only [List.getD_eq_getElem _ _ hi'₁] using hShape.2.2 i hiL

theorem paillierModulusPlace_inTable {α : Type} (P : SchemeParams) {L : ℕ}
    {s : PaillierSlot} (hs : s.Valid P L) {table : List α × List (List α)}
    (hTbl : table.1.length = L + 1 ∧ table.2.length = L ∧
      ∀ i < L, (table.2.getD i []).length = P.Gamma) :
    (paillierModulusPlace P s).InTable table := by
  cases s with
  | challenge => simp [paillierModulusPlace, ModulusPlace.InTable, hTbl.1]
  | keyBit i j =>
    have hi := hs.1
    simp only [paillierModulusPlace, transitionModulusPlace]
    split
    · next h => simpa only [ModulusPlace.InTable, hTbl.2.1, hTbl.2.2 i hi, hi, true_and] using h
    · simp only [ModulusPlace.InTable, hTbl.1]
      omega
  | monomial i h j =>
    have hi := hs.1
    simp only [paillierModulusPlace, transitionModulusPlace]
    split
    · next h' => simpa only [ModulusPlace.InTable, hTbl.2.1, hTbl.2.2 i hi, hi, true_and] using h'
    · simp only [ModulusPlace.InTable, hTbl.1]
      omega

end LevelledHE.Lib.Security

end
