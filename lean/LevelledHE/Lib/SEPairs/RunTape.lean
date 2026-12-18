module

public import LevelledHE.Defs.SE.Gates
public import LevelledHE.Lib.SEPairs.DecTape
public import LevelledHE.Lib.SEPairs.ReadTails
public import LevelledHE.Proofs.lem_se_admissible

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open Cslib Cslib.Probability

private theorem capped_decCoins_failure_le {π : SE.TransitionParams}
    (key : SE.TransitionKey π) (c : SE.Pair) (β : ℝ) (ht : 64 ≤ π.t)
    (hprime : ∀ r ∈ π.R, r.Prime)
    (hread : ∀ (P : π.P) (r : π.R),
      Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
        {u | ¬ SE.IntervalEvent key.src r (SE.liftedRead r (SE.checksumWeights π key.pub.N c P) u)}] ≤ β) :
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawDecCoins π)),
      {u | ∃ (P : π.P) (r : π.R), ¬ SE.IntervalEvent key.src r (SE.decRead key.pub c P r u)}] ≤
        (π.K : ℝ) * π.R.card * β := by
  let law := ProbComp.eval (SE.DrawComp.run (SE.drawDecCoins π))
  let E (i : π.P × π.R) : Set (SE.DecCoins π) :=
    {u | ¬ SE.IntervalEvent key.src i.2 (SE.decRead key.pub c i.1 i.2 u)}
  have hc (i : π.P × π.R) : Pr[law, E i] ≤ β := by
    obtain ⟨P, r⟩ := i
    let B : Set (SE.ReadCoins π r) :=
      {u | ¬ SE.IntervalEvent key.src r (SE.liftedRead r (SE.checksumWeights π key.pub.N c P) u)}
    change Pr[law, (fun u => u P r) ⁻¹' B] ≤ β
    rw [← PMF.toOuterMeasure_map_apply, capped_decCoins_marginal ht hprime]
    exact hread P r
  have hset : {u | ∃ (P : π.P) (r : π.R), ¬ SE.IntervalEvent key.src r
      (SE.decRead key.pub c P r u)} = ⋃ i, E i := by
    ext u
    constructor
    · rintro ⟨P, r, h⟩
      exact Set.mem_iUnion.mpr ⟨(P, r), h⟩
    · intro h
      obtain ⟨⟨P, r⟩, hr⟩ := Set.mem_iUnion.mp h
      exact ⟨P, r, hr⟩
  rw [hset]
  calc
    _ ≤ ∑ i, Pr[law, E i] := Lanes.prob_iUnion_le_sum _ _
    _ ≤ ∑ _ : π.P × π.R, β := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul, SE.TransitionParams.K]

private theorem capped_slotCoins_failure_le {π : SE.TransitionParams}
    (key : SE.TransitionKey π) (g : LevelGate) (below : List SE.Pair)
    (β : ℝ) (hβ : 0 ≤ β) (ht : 64 ≤ π.t) (hprime : ∀ r ∈ π.R, r.Prime)
    (hread : ∀ i : ℕ, ∀ (P : π.P) (r : π.R),
      Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
        {u | ¬ SE.IntervalEvent key.src r
          (SE.liftedRead r (SE.checksumWeights π key.pub.N (below.getD i (1, 1)) P) u)}] ≤ β) :
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawSlotCoins π g)),
      {u | ¬ SE.SlotReadsInInterval key u (SE.slotOfGate below g)}] ≤
        2 * (π.K : ℝ) * π.R.card * β := by
  classical
  let law := ProbComp.eval (SE.DrawComp.run (SE.drawDecCoins π))
  let D (i : ℕ) : Set (SE.DecCoins π) := {u | ∃ (P : π.P) (r : π.R),
    ¬ SE.IntervalEvent key.src r (SE.decRead key.pub (below.getD i (1, 1)) P r u)}
  let b := (π.K : ℝ) * π.R.card * β
  have hb : 0 ≤ b := mul_nonneg (by positivity) hβ
  have hD (i : ℕ) : Pr[law, D i] ≤ b :=
    capped_decCoins_failure_le key (below.getD i (1, 1)) β ht hprime (hread i)
  rw [show 2 * (π.K : ℝ) * π.R.card * β = b + b by dsimp only [b]; ring]
  cases g with
  | const bit =>
    change Pr[ProbComp.eval (SE.DrawComp.run (SE.drawSlotCoins π (.const bit))),
      {u : SE.SlotCoins π | ¬ True}] ≤ b + b
    rw [show {u : SE.SlotCoins π | ¬ True} = ∅ by ext u; simp]
    simpa only [MeasureTheory.measure_empty, ENNReal.toReal_zero] using add_nonneg hb hb
  | id i =>
    let out := ProbComp.eval (SE.DrawComp.run (SE.drawSlotCoins π (.id i)))
    have hproj : out.map (fun u => u 0) = law := by
      simp only [out, SE.drawSlotCoins, bind_pure_comp, eval_seDraw, OracleComp.evalWith_map,
        PMF.map_comp, Function.comp_def, Matrix.cons_val_zero]
      simp only [← eval_seDraw]
      exact PMF.map_id _
    have hset : {u : SE.SlotCoins π | ¬ SE.SlotReadsInInterval key u
        (SE.slotOfGate below (.id i))} = (fun u : SE.SlotCoins π => u 0) ⁻¹' D i := by
      ext u
      simp only [SE.slotOfGate, SE.SlotReadsInInterval, Set.mem_ofPred_eq, Set.mem_preimage, D, not_forall]
    change Pr[out, _] ≤ _
    rw [hset, ← PMF.toOuterMeasure_map_apply, hproj]
    exact (hD i).trans (le_add_of_nonneg_right hb)
  | nand i j =>
    let out := ProbComp.eval (SE.DrawComp.run (SE.drawSlotCoins π (.nand i j)))
    have hproj₀ : out.map (fun u => u 0) = law := by
      simp only [out, SE.drawSlotCoins, eval_seDraw, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map, Matrix.cons_val_zero]
      simp only [← eval_seDraw]
      change (law.bind fun u => law.bind fun _ => PMF.pure u) = law
      simp only [PMF.bind_const, PMF.bind_pure]
    have hproj₁ : out.map (fun u => u 1) = law := by
      simp only [out, SE.drawSlotCoins, eval_seDraw, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      simp only [← eval_seDraw]
      change (law.bind fun _ => law.bind fun u => PMF.pure u) = law
      simp only [PMF.bind_const, PMF.bind_pure]
    let E (flag : Bool) : Set (SE.SlotCoins π) :=
      if flag then (fun u => u 1) ⁻¹' D j else (fun u => u 0) ⁻¹' D i
    have hE (flag : Bool) : Pr[out, E flag] ≤ b := by
      cases flag
      · change Pr[out, (fun u => u 0) ⁻¹' D i] ≤ b
        rw [← PMF.toOuterMeasure_map_apply, hproj₀]
        exact hD i
      · change Pr[out, (fun u => u 1) ⁻¹' D j] ≤ b
        rw [← PMF.toOuterMeasure_map_apply, hproj₁]
        exact hD j
    have hsub : {u : SE.SlotCoins π | ¬ SE.SlotReadsInInterval key u
        (SE.slotOfGate below (.nand i j))} ⊆ ⋃ flag, E flag := by
      intro u hu
      simp only [SE.slotOfGate, SE.SlotReadsInInterval, Set.mem_ofPred_eq, not_and_or,
        not_forall] at hu
      exact hu.elim (fun h => Set.mem_iUnion.mpr ⟨false, h⟩) (fun h => Set.mem_iUnion.mpr ⟨true, h⟩)
    change Pr[out, _] ≤ _
    calc
      _ ≤ Pr[out, ⋃ flag, E flag] := PMF.toOuterMeasure_toReal_mono _ hsub
      _ ≤ ∑ flag, Pr[out, E flag] := Lanes.prob_iUnion_le_sum _ _
      _ ≤ ∑ _ : Bool, b := Finset.sum_le_sum (fun i _ => hE i)
      _ = b + b := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul]

private def coinsOfRows {π : SE.TransitionParams} (raw : List (List (SE.SlotCoins π))) :
    ℕ → ℕ → SE.SlotCoins π :=
  fun h k => (raw.getD h []).getD k fun _ => SE.zeroDecCoins π

/-- Only tapes from earlier levels can affect the inputs to a slot, following the prefix
argument in Part I's `Lib.Lanes.exact_run_read_failure_le`. -/
private theorem runSlots_congr_before {π : SE.TransitionParams} (pub : ℕ → SE.TransitionPublic π)
    (C : LeveledCircuit) (inputs : List SE.Pair) (u v : ℕ → ℕ → SE.SlotCoins π) (h : ℕ)
    (hc : ∀ i < h, ∀ k, u i k = v i k) :
    SE.runSlots pub C inputs u h = SE.runSlots pub C inputs v h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [SE.runSlots]
    rw [ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))]
    exact congrArg (fun f => (C.layers.getD h []).mapIdx f) <| funext fun k => funext fun g =>
      congrArg (SE.slotOutput (pub h) (SE.slotOfGate (SE.runSlots pub C inputs v h) g))
        (hc h (Nat.lt_succ_self h) k)

private theorem prob_raw_slot_failure_le {π : SE.TransitionParams} {N : ℕ}
    (C : LeveledCircuit) (inputs : List SE.Pair) (keys : ℕ → SE.TransitionKey π)
    (h : Fin C.layers.length) (k : Fin (C.layers.get h).length) (β : ℝ) (hβ : 0 ≤ β)
    (ht : 64 ≤ π.t) (hprime : ∀ r ∈ π.R, r.Prime) (hmod : (keys h).pub.N = N)
    (hoperand : ∀ u i, SE.PairInRange N
      ((SE.runSlots (fun j => (keys j).pub) C inputs u h).getD i (1, 1)))
    (hread : ∀ c : SE.Pair, SE.PairInRange N c → ∀ (P : π.P) (r : π.R),
      Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
        {u | ¬ SE.IntervalEvent (keys h).src r (SE.liftedRead r (SE.checksumWeights π N c P) u)}] ≤ β) :
    Pr[ProbComp.eval (SE.DrawComp.run (C.layers.mapM fun l => l.mapM (SE.drawSlotCoins π))),
      {raw | ¬ SE.SlotReadsInInterval (keys h) (coinsOfRows raw h k)
        (SE.slotOfGate (SE.runSlots (fun j => (keys j).pub) C inputs (coinsOfRows raw) h)
          ((C.layers.get h).get k))}] ≤ 2 * (π.K : ℝ) * π.R.card * β := by
  let o := fun q : SE.SamplerRequest => ProbComp.eval q.sampler.run
  let row := fun (l : List LevelGate) => l.mapM (SE.drawSlotCoins π)
  let d : SE.SlotCoins π := fun _ => SE.zeroDecCoins π
  let pub := fun j => (keys j).pub
  let gate := (C.layers.get h).get k
  let bad : Set (List (List (SE.SlotCoins π))) :=
    {raw | ¬ SE.SlotReadsInInterval (keys h) (coinsOfRows raw h k)
      (SE.slotOfGate (SE.runSlots pub C inputs (coinsOfRows raw) h) gate)}
  let B := 2 * (π.K : ℝ) * π.R.card * β
  have hB : 0 ≤ B := mul_nonneg (by positivity) hβ
  rw [eval_seDraw]
  change Pr[OracleComp.evalWith o (C.layers.mapM row), bad] ≤ B
  rw [Lanes.evalWith_mapM_split o C.layers row h]
  apply Lanes.prob_bind_le _ _ _ hB
  intro before hbefore
  have hlen := Lanes.length_of_mem_evalWith_mapM o (C.layers.take h) row hbefore
  rw [List.length_take, min_eq_left h.isLt.le] at hlen
  apply Lanes.prob_bind_le _ _ _ hB
  intro after _
  rw [PMF.toOuterMeasure_map_apply]
  let below := SE.runSlots pub C inputs (coinsOfRows before) h
  let badSlot : Set (SE.SlotCoins π) := {u | ¬ SE.SlotReadsInInterval (keys h) u (SE.slotOfGate below gate)}
  have hset : (fun cur => before ++ cur :: after) ⁻¹' bad =
      (fun cur : List (SE.SlotCoins π) => cur.getD k d) ⁻¹' badSlot := by
    ext cur
    change (¬ SE.SlotReadsInInterval (keys h) (coinsOfRows (before ++ cur :: after) h k)
      (SE.slotOfGate (SE.runSlots pub C inputs (coinsOfRows (before ++ cur :: after)) h) gate)) ↔
      (¬ SE.SlotReadsInInterval (keys h) (cur.getD k d) (SE.slotOfGate below gate))
    have hcoin : coinsOfRows (before ++ cur :: after) h k = cur.getD k d := by
      dsimp only [coinsOfRows]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero]
    have hbelow : SE.runSlots pub C inputs (coinsOfRows (before ++ cur :: after)) h = below := by
      apply runSlots_congr_before
      intro i hi j
      dsimp only [coinsOfRows]
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi)]
    rw [hcoin, hbelow]
  rw [hset, ← PMF.toOuterMeasure_map_apply, Lanes.evalWith_mapM_getD o (C.layers.get h)
    (SE.drawSlotCoins π) d k, ← eval_seDraw]
  exact capped_slotCoins_failure_le (keys h) gate below β hβ ht hprime
    (fun i P r => by rw [hmod]; exact hread _ (hoperand (coinsOfRows before) i) P r)

private theorem runSlots_range {π : SE.TransitionParams} {N : ℕ} (hN : 1 < N)
    (keys : ℕ → SE.TransitionKey π) (C : LeveledCircuit) (inputs : List SE.Pair)
    (hmod : ∀ h < C.levels, (keys h).pub.N = N)
    (hrange : ∀ c ∈ inputs, SE.PairInRange N c) (u : ℕ → ℕ → SE.SlotCoins π)
    (h : ℕ) (hh : h ≤ C.levels) (i : ℕ) :
    SE.PairInRange N ((SE.runSlots (fun j => (keys j).pub) C inputs u h).getD i (1, 1)) := by
  have hdefault : SE.PairInRange N (1, 1) := by
    have hsq : 1 < N ^ 2 := Nat.one_lt_pow (by decide) hN
    exact ⟨hsq, hsq⟩
  cases h with
  | zero =>
    change SE.PairInRange N (inputs.getD i (1, 1))
    by_cases hi : i < inputs.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hrange _ (List.getElem_mem hi)
    · rwa [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
  | succ h =>
    let row := C.layers.getD h []
    let f (j : ℕ) (g : LevelGate) := SE.slotOutput (keys h).pub
      (SE.slotOfGate (SE.runSlots (fun j => (keys j).pub) C inputs u h) g) (u h j)
    change SE.PairInRange N ((row.mapIdx f).getD i (1, 1))
    by_cases hi : i < row.length
    · have hNh := hmod h hh
      have hlen : i < (row.mapIdx f).length := by simpa only [List.length_mapIdx] using hi
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_mapIdx]
      let : NeZero ((keys h).pub.N ^ 2) := ⟨by rw [hNh]; exact pow_ne_zero _ (by omega)⟩
      rw [← hNh]
      exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
    · rwa [List.getD_eq_default _ _ (by simpa only [List.length_mapIdx] using Nat.le_of_not_lt hi)]

/-- The per-round law in the pre-sampled lane tape is the same capped read law as in
`SE.ReadStrategy.fails`: condition on earlier levels and project the block of that read.
Summing these conditional bounds over active reads gives the lane bound. The prefix
factorization follows Part I's `Lib.Lanes.exact_run_read_failure_le`. -/
theorem capped_run_read_failure_le {π : SE.TransitionParams} {N : ℕ}
    (hN : 1 < N) (C : LeveledCircuit) (inputs : List SE.Pair) (keys : ℕ → SE.TransitionKey π)
    (hmod : ∀ h < C.levels, (keys h).pub.N = N) (hrange : ∀ c ∈ inputs, SE.PairInRange N c)
    (β : ℝ) (hβ : 0 ≤ β) (ht : 64 ≤ π.t) (hprime : ∀ r ∈ π.R, r.Prime)
    (hread : ∀ h < C.levels, ∀ c : SE.Pair, SE.PairInRange N c → ∀ (P : π.P) (r : π.R),
      Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)),
        {u | ¬ SE.IntervalEvent (keys h).src r (SE.liftedRead r (SE.checksumWeights π N c P) u)}] ≤ β) :
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawRunCoins π C)),
      {u | ¬ SE.RunReadsInInterval keys C inputs u}] ≤ 2 * (C.size : ℝ) * π.K * π.R.card * β := by
  classical
  let law := ProbComp.eval (SE.DrawComp.run (C.layers.mapM fun l => l.mapM (SE.drawSlotCoins π)))
  let E (h : Fin C.layers.length) (k : Fin (C.layers.get h).length) : Set (List (List (SE.SlotCoins π))) :=
    {raw | ¬ SE.SlotReadsInInterval (keys h) (coinsOfRows raw h k)
      (SE.slotOfGate (SE.runSlots (fun j => (keys j).pub) C inputs (coinsOfRows raw) h)
        ((C.layers.get h).get k))}
  have hlaw : ProbComp.eval (SE.DrawComp.run (SE.drawRunCoins π C)) = law.map coinsOfRows := by
    simp only [SE.drawRunCoins, law, bind_pure_comp, eval_seDraw, OracleComp.evalWith_map]
    rfl
  have hsub : coinsOfRows ⁻¹' {u | ¬ SE.RunReadsInInterval keys C inputs u} ⊆ ⋃ h, ⋃ k, E h k := by
    intro raw hr
    change ¬ SE.RunReadsInInterval keys C inputs (coinsOfRows raw) at hr
    simp only [SE.RunReadsInInterval, not_forall] at hr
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
    rw [List.ofFn_getElem_eq_map C.layers (fun l : List LevelGate => (l.length : ℝ)),
      LeveledCircuit.size, Nat.cast_list_sum, List.map_map]
    rfl
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  calc
    _ ≤ Pr[law, ⋃ h, ⋃ k, E h k] := PMF.toOuterMeasure_toReal_mono _ hsub
    _ ≤ ∑ h, Pr[law, ⋃ k, E h k] := Lanes.prob_iUnion_le_sum _ _
    _ ≤ ∑ h : Fin C.layers.length, ∑ k : Fin (C.layers.get h).length, d := by
      apply Finset.sum_le_sum
      intro h _
      refine (Lanes.prob_iUnion_le_sum _ (E h)).trans (Finset.sum_le_sum fun k _ => ?_)
      exact prob_raw_slot_failure_le C inputs keys h k β hβ ht hprime (hmod h h.isLt)
        (fun u i => runSlots_range hN keys C inputs hmod hrange u h h.isLt.le i) (hread h h.isLt)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hsum, d]
      ring

private theorem lane_tape_of_read_bound (p : SE.SchemeParams) (ha : p.toTransitionParams.Admissible)
    (N : ℕ) (hN : SE.IsKeyModulus p.toTransitionParams N)
    (hread : ∀ y < 2 ^ p.ell, ∀ c : SE.Pair, SE.PairInRange N c →
      ∀ (P : p.toTransitionParams.P) (r : p.toTransitionParams.R),
        Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins p.toTransitionParams r)),
          {u | ¬ SE.IntervalEvent y r (SE.liftedRead r
            (SE.checksumWeights p.toTransitionParams N c P) u)}] ≤
            2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2)))
    (x : ℕ → ℕ) (keys : ℕ → SE.TransitionKey p.toTransitionParams)
    (C : LeveledCircuit) (hx : ∀ h < C.levels, x h < 2 ^ p.ell)
    (hkeys : ∀ h < C.levels, (keys h).pub.N = N ∧ (keys h).src = x h)
    (inputs : List SE.Pair) (hrange : ∀ c ∈ inputs, SE.PairInRange N c) :
    let π := p.toTransitionParams
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawRunCoins π C)),
      {u | ¬ SE.RunReadsInInterval keys C inputs u}] ≤
        2 * (C.size : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) := by
  let π := p.toTransitionParams
  let β : ℝ := 2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have ht : 64 ≤ π.t := ha.t_ge
  have hNs : 2 ≤ Nstar π.t := by
    change 2 ^ 1 ≤ 2 ^ (2 * π.t - 2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN' : 1 < N := hNs.trans hN.2.1
  refine @capped_run_read_failure_le π N hN' C inputs keys
    (fun h hh => (hkeys h hh).1) hrange β hβ ht (fun r hr => (ha.oddPrime_R r hr).1) ?_
  intro h hh c hc P r
  rw [(hkeys h hh).2]
  exact hread (x h) (hx h hh) c hc P r

private theorem se_read_cap_of_parameters (p : SE.SchemeParams)
    (ha : p.toTransitionParams.Admissible)
    (hwidth : ∀ r ∈ p.toTransitionParams.R, ((r : ℝ) - 1) / 2 < p.W r ∧
      SE.readFailureBound p.toTransitionParams r ≤ 2 * Real.exp (-2 * (p.A : ℝ)) ∧
      2 * Real.exp (-2 * (p.A : ℝ)) ≤ 2 / (p.Xi : ℝ))
    (N : ℕ) (y : ℕ) (c : SE.Pair) (P : p.toTransitionParams.P) (r : p.toTransitionParams.R) :
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins p.toTransitionParams r)),
      {u | ¬ SE.IntervalEvent y r (SE.liftedRead r
        (SE.checksumWeights p.toTransitionParams N c P) u)}] ≤
        2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2)) := by
  obtain ⟨hW, hb, ht⟩ := hwidth r r.property
  obtain ⟨hp, hn⟩ := ha.oddPrime_R r r.property
  apply capped_read_failure_le ha.t_ge hp
  exact (exact_read_failure_le ha.ell_pos hp hn hW y _).trans (hb.trans ht)

/-- The conditional capped bound of `lem_se_interval` holds for the actual lane tape. -/
theorem lane_tape_bound (lam : ℕ) (tests : SE.SetupTests lam)
    (N : ℕ) (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (x : ℕ → ℕ) (keys : ℕ → SE.TransitionKey (SE.params lam).toTransitionParams)
    (C : LeveledCircuit) (hx : ∀ h < C.levels, x h < 2 ^ (SE.params lam).ell)
    (hkeys : ∀ h < C.levels, (keys h).pub.N = N ∧ (keys h).src = x h)
    (inputs : List SE.Pair) (hrange : ∀ c ∈ inputs, SE.PairInRange N c) :
    let p := SE.params lam
    let π := p.toTransitionParams
    Pr[ProbComp.eval (SE.DrawComp.run (SE.drawRunCoins π C)),
      {u | ¬ SE.RunReadsInInterval keys C inputs u}] ≤
        2 * (C.size : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) := by
  let p := SE.params lam
  have ha : p.toTransitionParams.Admissible :=
    ((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1
  have hw (r : ℕ) (hr : r ∈ p.toTransitionParams.R) :=
    read_width_and_tail lam tests ha.ell_pos (ha.oddPrime_R r hr).1 (ha.oddPrime_R r hr).2 hr
  exact @lane_tape_of_read_bound p ha N hN
    (fun y _ c _ P r => se_read_cap_of_parameters p ha hw N y c P r)
    x keys C hx hkeys inputs hrange

end LevelledHE.Lib.SEPairs

end
