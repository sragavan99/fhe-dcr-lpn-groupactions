module

public import LevelledHE.Defs.LevelledMachines
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Samplers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-! Factor tables retained during key generation. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM

abbrev KeyGenFactors := ℕ × ℕ
abbrev encKeyGenFactors : KeyGenFactors ↪ List Bool := encProd encNat encNat

abbrev KeyGenFactorTables := List KeyGenFactors × List (List KeyGenFactors)
abbrev encKeyGenFactorTables : KeyGenFactorTables ↪ List Bool :=
  encProd (encList encKeyGenFactors) (encList (encList encKeyGenFactors))

abbrev KeyGenOptionalFactors := List (Option KeyGenFactors) × List (List (Option KeyGenFactors))
abbrev encKeyGenOptionalFactors : KeyGenOptionalFactors ↪ List Bool :=
  encProd (encList (encSilentOption encKeyGenFactors))
    (encList (encList (encSilentOption encKeyGenFactors)))

/-- Retain the boundary and inner factor tables when all draws succeeded. -/
def keyGenFactorTables (factors : KeyGenOptionalFactors) : Option KeyGenFactorTables := do
  let boundary ← factors.1.mapM id
  let inner ← factors.2.mapM (·.mapM id)
  pure (boundary, inner)

private theorem mapM_id_eq_if {α : Type} (fallback : α) (xs : List (Option α)) :
    xs.mapM id =
      if xs.all Option.isSome then some (xs.map (·.getD fallback)) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => rfl
    | some x =>
      simp only [List.mapM_cons, id_eq, List.all_cons, Option.isSome_some,
        Bool.true_and, List.map_cons, Option.getD_some]
      rw [ih]
      split <;> rfl

private theorem polyTime_mapM_id {α : Type} (enc : α ↪ List Bool) (fallback : α) :
    ComputableInPolyTime (fun xs : List (Option α) => xs.mapM id)
      (encList (encSilentOption enc)) (encSilentOption (encList enc)) := by
  let ei := encList (encSilentOption enc)
  have hall : ComputableInPolyTime (fun xs : List (Option α) => xs.all Option.isSome) ei encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.snd ei (encSilentOption enc)))
  have hget : ComputableInPolyTime (fun x : Option α => x.getD fallback) (encSilentOption enc) enc :=
    (ComputableInPolyTime.optionElimWithInput (value := id) (body := fun _ x => x)
      (ComputableInPolyTime.id' (encIn := encSilentOption enc)) (.const fallback)
      (ComputableInPolyTime.snd (encSilentOption enc) enc)).of_enc_eq fun x => by cases x <;> rfl
  have hsome := (ComputableInPolyTime.optionSome (encList enc)).comp (ComputableInPolyTime.map hget)
  exact (hall.ite' hsome (.const none)).of_enc_eq fun xs =>
    congrArg (encSilentOption (encList enc)) (mapM_id_eq_if fallback xs)

theorem polyTime_keyGenFactorTables :
    ComputableInPolyTime keyGenFactorTables encKeyGenOptionalFactors
      (encSilentOption encKeyGenFactorTables) := by
  let ei := encKeyGenOptionalFactors
  let eb := encList encKeyGenFactors
  let en := encList (encList encKeyGenFactors)
  have hb : ComputableInPolyTime (fun a : KeyGenOptionalFactors => a.1.mapM id)
      ei (encSilentOption eb) :=
    (polyTime_mapM_id encKeyGenFactors (0, 0)).comp (ComputableInPolyTime.fst _ _)
  have hi₀ : ComputableInPolyTime
      (fun a : KeyGenOptionalFactors => (a.2.map (·.mapM id)).mapM id)
      ei (encSilentOption en) :=
    (polyTime_mapM_id eb []).comp ((ComputableInPolyTime.map (polyTime_mapM_id encKeyGenFactors (0, 0))).comp
      (ComputableInPolyTime.snd _ _))
  have hi : ComputableInPolyTime (fun a : KeyGenOptionalFactors => a.2.mapM (·.mapM id))
      ei (encSilentOption en) :=
    hi₀.of_enc_eq fun a => by rw [List.mapM_map]; rfl
  have hsuccess : ComputableInPolyTime
      (fun p : KeyGenOptionalFactors × List KeyGenFactors =>
        (p.1.2.mapM (fun row : List (Option KeyGenFactors) => row.mapM id)).map
          (fun inner => (p.2, inner)))
      (encProd ei eb) (encSilentOption encKeyGenFactorTables) :=
    (hi.comp (ComputableInPolyTime.fst ei eb)).optionMapWithInput
      (f := fun p inner => (p.2, inner))
      (((ComputableInPolyTime.snd ei eb).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun a boundary => (a.2.mapM (fun row : List (Option KeyGenFactors) => row.mapM id)).map
      (fun inner => (boundary, inner))) hb (.const none) hsuccess).of_enc_eq fun a => ?_
  unfold keyGenFactorTables
  cases a.1.mapM id <;> cases a.2.mapM (·.mapM id) <;> rfl

/-- The shapes and primality information needed for the successful branch. -/
structure KeyGenValidFactors (L gamma : ℕ) (factors : KeyGenFactorTables) : Prop where
  boundary_length : factors.1.length = L + 1
  inner_length : factors.2.length = L
  boundary_prime : ∀ pq ∈ factors.1, pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2
  inner_prime : ∀ layer ∈ factors.2, layer.length = gamma ∧
    ∀ pq ∈ layer, pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2

private noncomputable abbrev CappedSupport (q : SamplerRequest) : Set (Option ℕ) :=
  (ProbComp.eval q.sampler.run).support

private theorem prime_pair_of_mem {t v : ℕ} {pq : KeyGenFactors}
    (h : some pq ∈ OracleComp.supportWith CappedSupport (drawModulus t v)) :
    pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨a, hb, h⟩ := h
    cases a with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa using h
      subst pq
      have hp := Sanity.Samplers.good_of_mem_support_prime ha
      have hq := Sanity.Samplers.good_of_mem_support_prime hb
      exact ⟨hp.1, hq.1, fun e => hq.2 (congrArg some e.symm)⟩

private theorem properties_of_mapM_some {α β : Type} {f : α → Option β}
    {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    simp
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at h
      | some ys' =>
        simp [List.mapM_cons, hx, hxs] at h
        subst ys
        have htail := ih hxs
        refine ⟨by simp [htail.1], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨a, ha, e⟩ := htail.2 z hz
          exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

private theorem support_constant_mapM {α β : Type} {draw : DrawComp β}
    {xs : List α} {ys : List β}
    (h : ys ∈ OracleComp.supportWith CappedSupport (xs.mapM fun _ => draw)) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y ∈ OracleComp.supportWith CappedSupport draw := by
  have hForall := Sanity.Chain.forall₂_of_mem_supportWith_mapM (fun _ => draw) xs ys h
  refine ⟨hForall.length_eq.symm, ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < xs.length := hForall.length_eq.symm ▸ hi
  exact Sanity.Chain.forall₂_getElem hForall i hi' hi

theorem keyGenValidFactors_of_support {t v L gamma : ℕ} {raw : KeyGenOptionalFactors}
    {factors : KeyGenFactorTables}
    (hb : raw.1 ∈ (ProbComp.eval
      ((List.range (L + 1)).mapM fun _ => drawModulus t v).run).support)
    (hi : raw.2 ∈ (ProbComp.eval
      ((List.range L).mapM fun _ => (List.range gamma).mapM fun _ => drawModulus t v).run).support)
    (h : keyGenFactorTables raw = some factors) : KeyGenValidFactors L gamma factors := by
  rw [Sanity.Samplers.support_run] at hb hi
  have hb' := support_constant_mapM hb
  have hi' := support_constant_mapM hi
  obtain ⟨boundary, inner⟩ := factors
  unfold keyGenFactorTables at h
  cases eb : raw.1.mapM id with
  | none => simp [eb] at h
  | some b =>
    cases ei : raw.2.mapM (·.mapM id) with
    | none => simp [eb, ei] at h
    | some i =>
      simp [eb, ei] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb'' := properties_of_mapM_some eb
      have hi'' := properties_of_mapM_some ei
      refine ⟨by simp [hb''.1, hb'.1], by simp [hi''.1, hi'.1], ?_, ?_⟩
      · intro pq hpq
        obtain ⟨a, ha, rfl⟩ := hb''.2 pq hpq
        exact prime_pair_of_mem (hb'.2 (some pq) ha)
      · intro layer hlayer
        obtain ⟨a, ha, e⟩ := hi''.2 layer hlayer
        have hs := support_constant_mapM (hi'.2 a ha)
        have he := properties_of_mapM_some e
        refine ⟨by simp [he.1, hs.1], ?_⟩
        intro pq hpq
        obtain ⟨a, ha, rfl⟩ := he.2 pq hpq
        exact prime_pair_of_mem (hs.2 (some pq) ha)

end LevelledHE.Lib.EfficiencyAlt

end
