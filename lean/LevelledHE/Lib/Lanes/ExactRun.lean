module

public import LevelledHE.Lib.Lanes.ExactRead

/-! The union bound for fresh lifted reads in a full lane run. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability

private theorem exactEval_drawDecCoins_failure_le {π : TransitionParams} (key : TransitionKey π)
    (c : ℕ) (β : ℝ)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val)
    (hinterval : ∀ (r : π.R) (ω : Fin (4 * π.t) → ZMod r.val),
      Pr[PMF.uniformOfFintype (ReadCoins π r), {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)}] ≤ β) :
    Pr[DrawComp.exactEval (drawDecCoins π),
      {u | ∃ (P : π.P) (r : π.R), ¬ IntervalEvent key r (decRead key.pub (c : ZMod _) P r u)}] ≤
        (π.K : ℝ) * π.R.card * β := by
  let p := DrawComp.exactEval (drawDecCoins π)
  let E (i : π.P × π.R) : Set (DecCoins π) :=
    {u | ¬ IntervalEvent key i.2 (decRead key.pub (c : ZMod _) i.1 i.2 u)}
  have hE (i : π.P × π.R) : Pr[p, E i] ≤ β := by
    obtain ⟨P, r⟩ := i
    have h := congrArg (fun q => Pr[q, {Y | ¬ IntervalEvent key r Y}])
      (exactEval_decRead π key.pub c P r hfield)
    simp only [PMF.toOuterMeasure_map_apply] at h
    refine h.trans_le ?_
    exact hinterval r (fun i => (checksumWeights π key.pub.N c P i : ZMod r.val))
  have hsub : {u | ∃ (P : π.P) (r : π.R),
      ¬ IntervalEvent key r (decRead key.pub (c : ZMod _) P r u)} ⊆ ⋃ i, E i := by
    rintro u ⟨P, r, hf⟩
    exact Set.mem_iUnion.mpr ⟨(P, r), hf⟩
  calc
    _ ≤ Pr[p, ⋃ i, E i] := PMF.toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ i, Pr[p, E i] := prob_iUnion_le_sum p E
    _ ≤ ∑ _ : π.P × π.R, β := Finset.sum_le_sum (fun i _ => hE i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul,
        Nat.cast_mul, TransitionParams.K]

private theorem exactEval_drawSlotCoins_failure_le {π : TransitionParams} (key : TransitionKey π)
    (g : LevelGate) (below : List ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val)
    (hinterval : ∀ (r : π.R) (ω : Fin (4 * π.t) → ZMod r.val),
      Pr[PMF.uniformOfFintype (ReadCoins π r), {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)}] ≤ β) :
    Pr[DrawComp.exactEval (drawSlotCoins π g), {u | ¬ SlotReadsInInterval key u (g.toSlot below)}] ≤
      2 * (π.K : ℝ) * π.R.card * β := by
  classical
  let p := DrawComp.exactEval (drawDecCoins π)
  let D (c : ℕ) : Set (DecCoins π) :=
    {u | ∃ (P : π.P) (r : π.R), ¬ IntervalEvent key r (decRead key.pub (c : ZMod _) P r u)}
  let d := (π.K : ℝ) * π.R.card * β
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hβ
  have hD (c : ℕ) : Pr[p, D c] ≤ d := exactEval_drawDecCoins_failure_le key c β hfield hinterval
  have htwo : 2 * (π.K : ℝ) * π.R.card * β = d + d := by
    dsimp only [d]
    ring
  rw [htwo]
  cases g with
  | const b =>
    change Pr[DrawComp.exactEval (drawSlotCoins π (.const b)), {u : SlotCoins π | ¬ True}] ≤ d + d
    rw [show {u : SlotCoins π | ¬ True} = ∅ by ext u; simp]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact add_nonneg hd hd
  | id i =>
    let law := DrawComp.exactEval (drawSlotCoins π (.id i))
    have hm : law.map (fun u => u 0) = p := by
      simp only [law, drawSlotCoins, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map]
      change p.bind (fun x => PMF.pure x) = p
      exact PMF.bind_pure _
    have hset : {u : SlotCoins π | ¬ SlotReadsInInterval key u ((LevelGate.id i).toSlot below)} =
        (fun u : SlotCoins π => u 0) ⁻¹' D (below.getD i 0) := by
      ext u
      simp only [LevelGate.toSlot, SlotReadsInInterval, Set.mem_ofPred_eq, Set.mem_preimage, D, not_forall]
    change Pr[law, _] ≤ d + d
    rw [hset, ← PMF.toOuterMeasure_map_apply, hm]
    exact (hD _).trans (le_add_of_nonneg_right hd)
  | nand i j =>
    let law := DrawComp.exactEval (drawSlotCoins π (.nand i j))
    have hm₀ : law.map (fun u => u 0) = p := by
      simp only [law, drawSlotCoins, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map]
      change (p.bind fun x => p.bind fun _ => PMF.pure x) = p
      rw [show (fun x => p.bind fun _ => PMF.pure x) = PMF.pure by funext x; exact PMF.bind_const _ _,
        PMF.bind_pure]
    have hm₁ : law.map (fun u => u 1) = p := by
      simp only [law, drawSlotCoins, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map]
      change (p.bind fun _ => p.bind fun y => PMF.pure y) = p
      rw [PMF.bind_const, PMF.bind_pure]
    let E (b : Bool) : Set (SlotCoins π) := if b then (fun u => u 1) ⁻¹' D (below.getD j 0)
      else (fun u => u 0) ⁻¹' D (below.getD i 0)
    have hE (b : Bool) : Pr[law, E b] ≤ d := by
      cases b
      · change Pr[law, (fun u => u 0) ⁻¹' D (below.getD i 0)] ≤ d
        rw [← PMF.toOuterMeasure_map_apply, hm₀]
        exact hD _
      · change Pr[law, (fun u => u 1) ⁻¹' D (below.getD j 0)] ≤ d
        rw [← PMF.toOuterMeasure_map_apply, hm₁]
        exact hD _
    have hset : {u : SlotCoins π | ¬ SlotReadsInInterval key u ((LevelGate.nand i j).toSlot below)} ⊆
        ⋃ b, E b := by
      intro u hu
      simp only [LevelGate.toSlot, SlotReadsInInterval, Set.mem_ofPred_eq, not_and_or, not_forall] at hu
      exact hu.elim (fun h => Set.mem_iUnion.mpr ⟨false, h⟩) (fun h => Set.mem_iUnion.mpr ⟨true, h⟩)
    change Pr[law, _] ≤ d + d
    calc
      _ ≤ Pr[law, ⋃ b, E b] := PMF.toOuterMeasure_toReal_mono _ hset
      _ ≤ ∑ b, Pr[law, E b] := prob_iUnion_le_sum law E
      _ ≤ ∑ _ : Bool, d := Finset.sum_le_sum (fun b _ => hE b)
      _ = d + d := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]

private def coinsFromRows (π : TransitionParams) (raw : List (List (SlotCoins π))) :
    ℕ → ℕ → SlotCoins π :=
  fun h k => (raw.getD h []).getD k fun _ => zeroDecCoins π

private theorem runSlots_congr_before {π : TransitionParams} (pub : ℕ → TransitionPublic π)
    (C : LeveledCircuit) (inputs : List ℕ) (u v : ℕ → ℕ → SlotCoins π) (h : ℕ)
    (hcoin : ∀ i < h, ∀ k, u i k = v i k) : runSlots pub C inputs u h = runSlots pub C inputs v h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [runSlots]
    rw [ih (fun i hi => hcoin i (Nat.lt_succ_of_lt hi))]
    exact congrArg (fun f => (C.layers.getD h []).mapIdx f) <| funext fun k => funext fun g =>
      congrArg (slotOutput (pub h) (g.toSlot (runSlots pub C inputs v h))) (hcoin h (Nat.lt_succ_self h) k)

private theorem prob_raw_slot_failure_le {π : TransitionParams} (C : LeveledCircuit) (inputs : List ℕ)
    (keys : ℕ → TransitionKey π) (h : Fin C.layers.length) (k : Fin (C.layers.get h).length)
    (β : ℝ) (hβ : 0 ≤ β)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val)
    (hinterval : ∀ (r : π.R) (ω : Fin (4 * π.t) → ZMod r.val),
      Pr[PMF.uniformOfFintype (ReadCoins π r), {u | ¬ IntervalEvent (keys h) r
        (liftedRead (keys h).pub r ω u)}] ≤ β) :
    Pr[DrawComp.exactEval (C.layers.mapM fun l => l.mapM (drawSlotCoins π)),
      {raw | ¬ SlotReadsInInterval (keys h) (coinsFromRows π raw h k)
        ((C.layers.get h).get k |>.toSlot
          (runSlots (fun j => (keys j).pub) C inputs (coinsFromRows π raw) h))}] ≤
      2 * (π.K : ℝ) * π.R.card * β := by
  let o := fun q : SamplerRequest => q.sampler.exact
  let row := fun (l : List LevelGate) => l.mapM (drawSlotCoins π)
  let d : SlotCoins π := fun _ => zeroDecCoins π
  let pub := fun j => (keys j).pub
  let gate := (C.layers.get h).get k
  let bad : Set (List (List (SlotCoins π))) :=
    {raw | ¬ SlotReadsInInterval (keys h) (coinsFromRows π raw h k)
      (gate.toSlot (runSlots pub C inputs (coinsFromRows π raw) h))}
  let B := 2 * (π.K : ℝ) * π.R.card * β
  have hB : 0 ≤ B := mul_nonneg (by positivity) hβ
  change Pr[OracleComp.evalWith o (C.layers.mapM row), bad] ≤ B
  rw [evalWith_mapM_split o C.layers row h]
  apply prob_bind_le _ _ _ hB
  intro before hb
  have hlen := length_of_mem_evalWith_mapM o (C.layers.take h) row hb
  rw [List.length_take, min_eq_left h.isLt.le] at hlen
  apply prob_bind_le _ _ _ hB
  intro after _
  rw [PMF.toOuterMeasure_map_apply]
  let below := runSlots pub C inputs (coinsFromRows π before) h
  let badSlot : Set (SlotCoins π) := {u | ¬ SlotReadsInInterval (keys h) u (gate.toSlot below)}
  have hbad : (fun cur => before ++ cur :: after) ⁻¹' bad =
      (fun cur : List (SlotCoins π) => cur.getD k d) ⁻¹' badSlot := by
    ext cur
    change (¬ SlotReadsInInterval (keys h) (coinsFromRows π (before ++ cur :: after) h k)
      (gate.toSlot (runSlots pub C inputs (coinsFromRows π (before ++ cur :: after)) h))) ↔
      (¬ SlotReadsInInterval (keys h) (cur.getD k d) (gate.toSlot below))
    have hcoin : coinsFromRows π (before ++ cur :: after) h k = cur.getD k d := by
      dsimp only [coinsFromRows]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero]
    have hbelow : runSlots pub C inputs (coinsFromRows π (before ++ cur :: after)) h = below := by
      apply runSlots_congr_before
      intro i hi j
      dsimp only [coinsFromRows]
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi)]
    rw [hcoin, hbelow]
  rw [hbad, ← PMF.toOuterMeasure_map_apply]
  rw [evalWith_mapM_getD o (C.layers.get h) (drawSlotCoins π) d k]
  exact exactEval_drawSlotCoins_failure_le (keys h) gate below β hβ hfield hinterval

/-- With exact field draws the probability that any read of a lane run leaves its interval is at
most twice the number of gates times `K |ℛ|` times the conditional per-read bound. -/
theorem exact_run_read_failure_le (π : TransitionParams) (C : LeveledCircuit) (inputs : List ℕ)
    (keys : ℕ → TransitionKey π) (β : ℝ) (hβ : 0 ≤ β)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val)
    (hinterval : ∀ h < C.levels, ∀ (r : π.R) (ω : Fin (4 * π.t) → ZMod r.val),
      Pr[PMF.uniformOfFintype (ReadCoins π r), {u | ¬ IntervalEvent (keys h) r
        (liftedRead (keys h).pub r ω u)}] ≤ β) :
    Pr[DrawComp.exactEval (drawRunCoins π C), {u | ¬ RunReadsInInterval keys C inputs u}] ≤
      ((2 * C.size * π.K * π.R.card : ℕ) : ℝ) * β := by
  classical
  let p := DrawComp.exactEval (C.layers.mapM fun l => l.mapM (drawSlotCoins π))
  let E (h : Fin C.layers.length) (k : Fin (C.layers.get h).length) : Set (List (List (SlotCoins π))) :=
    {raw | ¬ SlotReadsInInterval (keys h) (coinsFromRows π raw h k)
      (((C.layers.get h).get k).toSlot (runSlots (fun j => (keys j).pub) C inputs (coinsFromRows π raw) h))}
  have hlaw : DrawComp.exactEval (drawRunCoins π C) = p.map (coinsFromRows π) := by
    simp only [DrawComp.exactEval, exactRun, drawRunCoins, p, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
    rfl
  have hsub : coinsFromRows π ⁻¹' {u | ¬ RunReadsInInterval keys C inputs u} ⊆ ⋃ h, ⋃ k, E h k := by
    intro raw hr
    change ¬ RunReadsInInterval keys C inputs (coinsFromRows π raw) at hr
    simp only [RunReadsInInterval, not_forall] at hr
    obtain ⟨h, hh, k, hk, hbad⟩ := hr
    let hi : Fin C.layers.length := ⟨h, hh⟩
    have hrow : C.layers.getD h [] = C.layers.get hi := List.getD_eq_get _ _ hi
    let ki : Fin (C.layers.get hi).length := ⟨k, hrow ▸ hk⟩
    refine Set.mem_iUnion.mpr ⟨hi, Set.mem_iUnion.mpr ⟨ki, ?_⟩⟩
    rw [hrow, List.getD_eq_get _ _ ki] at hbad
    exact hbad
  let d := 2 * (π.K : ℝ) * π.R.card * β
  have hsum : (∑ h : Fin C.layers.length, ((C.layers.get h).length : ℝ)) = C.size := by
    rw [← List.sum_ofFn]
    change (List.ofFn fun h : Fin C.layers.length => ((C.layers[h.val]).length : ℝ)).sum = _
    rw [List.ofFn_getElem_eq_map C.layers (fun layer : List LevelGate => (layer.length : ℝ)),
      LeveledCircuit.size, Nat.cast_list_sum, List.map_map]
    rfl
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  calc
    _ ≤ Pr[p, ⋃ h, ⋃ k, E h k] := PMF.toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ h, Pr[p, ⋃ k, E h k] := prob_iUnion_le_sum p _
    _ ≤ ∑ h : Fin C.layers.length, ∑ k : Fin (C.layers.get h).length, d := by
      apply Finset.sum_le_sum
      intro h _
      refine (prob_iUnion_le_sum p (E h)).trans (Finset.sum_le_sum fun k _ => ?_)
      exact prob_raw_slot_failure_le C inputs keys h k β hβ hfield (hinterval h h.isLt)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hsum,
        d, Nat.cast_mul, Nat.cast_ofNat]
      ring

end LevelledHE.Lib.Lanes

end
