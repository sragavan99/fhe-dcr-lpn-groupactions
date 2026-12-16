module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleActions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! Each action either appends one lane, records one finished bundle, or discards old storage.
The encoded size of every supported state is bounded by this storage count and the lane width. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM

namespace EvalActionState

/-- Stored lane values, in order within each of the three fields. -/
def values (s : EvalActionState) : List ℕ :=
  s.previous.flatten ++ s.layer.flatten ++ s.bundle

/-- Count the bundles, including empty ones, and all stored lane values. -/
def footprint (s : EvalActionState) : ℕ :=
  s.previous.length + s.layer.length + s.values.length

private theorem values_appendLane (s : EvalActionState) (c : ℕ) :
    (appendLane s c).values = s.values ++ [c] := by
  simp only [appendLane, values, List.append_assoc]

private theorem values_commitWire (s : EvalActionState) : (commitWire s).values = s.values := by
  simp only [commitWire, values, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private theorem values_commitLayer (s : EvalActionState) :
    (commitLayer s).values = s.layer.flatten := by
  simp only [commitLayer, values, List.flatten_nil, List.append_nil]

private theorem footprint_appendLane (s : EvalActionState) (c : ℕ) :
    (appendLane s c).footprint = s.footprint + 1 := by
  unfold footprint
  rw [values_appendLane]
  simp only [appendLane, List.length_append, List.length_singleton, Nat.add_assoc]

private theorem footprint_commitWire (s : EvalActionState) :
    (commitWire s).footprint = s.footprint + 1 := by
  unfold footprint
  rw [values_commitWire]
  simp only [commitWire, List.length_append, List.length_singleton]
  omega

private theorem footprint_commitLayer (s : EvalActionState) :
    (commitLayer s).footprint ≤ s.footprint := by
  unfold footprint
  rw [values_commitLayer]
  simp only [commitLayer, values, List.length_append, List.length_nil]
  omega

private theorem length_encoding (s : EvalActionState) :
    (encEvalActionState s).length =
      2 * (encList (encList encNat) s.previous).length + 1 +
        (2 * (encList (encList encNat) s.layer).length + 1 + (encList encNat s.bundle).length) := by
  change (encProd (encList (encList encNat))
    (encProd (encList (encList encNat)) (encList encNat))
    (s.previous, s.layer, s.bundle)).length = _
  simp only [length_encProd]

private theorem bundle_footprint_le (xs : WireBundles) :
    xs.length + xs.flatten.length ≤ (encList (encList encNat) xs).length := by
  induction xs with
  | nil => simp
  | cons row tail ih =>
    have hrow := length_le_length_encList encNat row
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons,
      List.flatten_cons]
    omega

/-- The framing of stored bundles and values charges at least one bit per item of storage. -/
theorem footprint_le (s : EvalActionState) : s.footprint ≤ (encEvalActionState s).length := by
  rw [length_encoding]
  have hp := bundle_footprint_le s.previous
  have hl := bundle_footprint_le s.layer
  have hb := length_le_length_encList encNat s.bundle
  simp only [footprint, values, List.length_append]
  omega

private theorem length_bundle_encoding_le (B : ℕ) (xs : WireBundles)
    (h : ∀ c ∈ xs.flatten, (encNat c).length ≤ B) :
    (encList (encList encNat) xs).length ≤ 2 * ((2 * B + 1) * xs.flatten.length) + xs.length := by
  induction xs with
  | nil => simp
  | cons row tail ih =>
    have hrow : (encList encNat row).length ≤ (2 * B + 1) * row.length := by
      rw [Nat.mul_comm]
      exact length_encList_le encNat row fun c hc => h c (List.mem_append.mpr (.inl hc))
    have htail := ih fun c hc => h c (List.mem_append.mpr (.inr hc))
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons,
      List.flatten_cons, Nat.mul_add]
    omega

/-- Bound the encoded length of the state from a bound on each lane value's encoding. -/
theorem length_le (s : EvalActionState) (B : ℕ) (h : ∀ c ∈ s.values, (encNat c).length ≤ B) :
    (encEvalActionState s).length ≤ 16 * (B + 1) * (s.footprint + 1) := by
  let C := 16 * (B + 1)
  have hC : 2 ≤ C := by dsimp only [C]; omega
  have hblock (xs : WireBundles) (hx : ∀ c ∈ xs.flatten, (encNat c).length ≤ B) :
      2 * (encList (encList encNat) xs).length ≤ C * xs.flatten.length + C * xs.length := by
    calc
      _ ≤ 2 * (2 * ((2 * B + 1) * xs.flatten.length) + xs.length) :=
        Nat.mul_le_mul_left _ (length_bundle_encoding_le B xs hx)
      _ = 4 * (2 * B + 1) * xs.flatten.length + 2 * xs.length := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
        (Nat.mul_le_mul_right _ hC)
  have hp := hblock s.previous fun c hc => h c (List.mem_append.mpr (.inl
    (List.mem_append.mpr (.inl hc))))
  have hl := hblock s.layer fun c hc => h c (List.mem_append.mpr (.inl
    (List.mem_append.mpr (.inr hc))))
  have hb : (encList encNat s.bundle).length ≤ C * s.bundle.length := by
    have hb := length_encList_le encNat s.bundle fun c hc => h c (List.mem_append.mpr (.inr hc))
    rw [Nat.mul_comm C]
    exact hb.trans (Nat.mul_le_mul_left _ (by dsimp only [C]; omega))
  change (encEvalActionState s).length ≤ C * (s.footprint + 1)
  rw [length_encoding]
  simp only [footprint, values, List.length_append, Nat.mul_add, Nat.mul_one]
  omega

private theorem runEvalAction_bounds (S : LevelledSetup) (lam width levels : ℕ) (ek : EvalKey)
    (s : EvalActionState) (action : EvalAction) (B : ℕ)
    (hs : ∀ c ∈ s.values, (encNat c).length ≤ B)
    (hLane : ∀ k b ops, EvalAction.lane k b ops = action → ∀ c,
      c ∈ (ProbComp.eval (preparedLane S (evalLaneInput lam width levels ek s k b ops))).support →
        (encNat c).length ≤ B)
    {u : EvalActionState} (hu : u ∈ (ProbComp.eval (runEvalAction S lam width levels ek s action)).support) :
    u.footprint ≤ s.footprint + 1 ∧ ∀ c ∈ u.values, (encNat c).length ≤ B := by
  cases action with
  | lane k b ops =>
    rw [runEvalAction, ProbComp.eval_map, PMF.mem_support_map_iff] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    refine ⟨(footprint_appendLane s c).le, ?_⟩
    intro v hv
    rw [values_appendLane, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hs v hv
    · exact hLane k b ops rfl v hc
  | commitWire =>
    simp only [runEvalAction, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hu
    subst u
    exact ⟨(footprint_commitWire s).le, fun c hc => hs c (values_commitWire s ▸ hc)⟩
  | commitLayer =>
    simp only [runEvalAction, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hu
    subst u
    refine ⟨(footprint_commitLayer s).trans (Nat.le_succ _), fun c hc => ?_⟩
    rw [values_commitLayer] at hc
    exact hs c (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hc))))

end EvalActionState

/-- Each scheduled action charges at most one new storage item. The value bound propagates
through any supported execution when it holds for the initial state and every lane output. -/
theorem runEvalActions_state_bounds (S : LevelledSetup) (lam width levels : ℕ) (ek : EvalKey)
    (actions : List EvalAction) (initial : EvalActionState) (B : ℕ)
    (hInit : ∀ c ∈ initial.values, (encNat c).length ≤ B)
    (hLane : ∀ k b ops, EvalAction.lane k b ops ∈ actions → ∀ s c,
      c ∈ (ProbComp.eval (preparedLane S (evalLaneInput lam width levels ek s k b ops))).support →
        (encNat c).length ≤ B)
    {u : EvalActionState}
    (hu : u ∈ (ProbComp.eval (actions.foldlM (runEvalAction S lam width levels ek) initial)).support) :
    u.footprint ≤ initial.footprint + actions.length ∧ ∀ c ∈ u.values, (encNat c).length ≤ B := by
  induction actions generalizing initial with
  | nil =>
    simp only [List.foldlM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hu
    subst u
    exact ⟨by simp only [List.length_nil, Nat.add_zero, le_refl], hInit⟩
  | cons a actions ih =>
    rw [List.foldlM_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hu
    obtain ⟨s, hs, hu⟩ := hu
    have hstep := EvalActionState.runEvalAction_bounds S lam width levels ek initial a B hInit
      (fun k b ops ha c hc => hLane k b ops (ha ▸ List.mem_cons_self ..) initial c hc) hs
    have htail := ih s hstep.2
      (fun k b ops ha => hLane k b ops (List.mem_cons_of_mem _ ha)) hu
    exact ⟨by have := hstep.1; have := htail.1; simp only [List.length_cons]; omega, htail.2⟩

/-- Encoded storage for a supported action fold is polynomial in its list length, initial
footprint and the bound on each lane value's encoding. -/
theorem runEvalActions_state_length_le (S : LevelledSetup) (lam width levels : ℕ) (ek : EvalKey)
    (actions : List EvalAction) (initial : EvalActionState) (B : ℕ)
    (hInit : ∀ c ∈ initial.values, (encNat c).length ≤ B)
    (hLane : ∀ k b ops, EvalAction.lane k b ops ∈ actions → ∀ s c,
      c ∈ (ProbComp.eval (preparedLane S (evalLaneInput lam width levels ek s k b ops))).support →
        (encNat c).length ≤ B)
    {u : EvalActionState}
    (hu : u ∈ (ProbComp.eval (actions.foldlM (runEvalAction S lam width levels ek) initial)).support) :
    (encEvalActionState u).length ≤ 16 * (B + 1) * (initial.footprint + actions.length + 1) := by
  obtain ⟨h, hvalues⟩ := runEvalActions_state_bounds S lam width levels ek actions initial B hInit hLane hu
  exact (u.length_le B hvalues).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))

end LevelledHE.Lib.EfficiencyAlt

end
