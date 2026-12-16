module

public import LevelledHE.Lib.ClosedMachineAlt.Adjust
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSupport
public import LevelledHE.Lib.Lanes.LaneBounds
public import LevelledHE.Lib.Lanes.KeyEncryption
public import LevelledHE.Sanity.Chain
public import LevelledHE.Lib.Samplers.Field
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Languages.Probabilistic.Traverse
public import CslibFrontier.Foundations.Data.List.GetD

/-! Preparing a closed lane for the existing slot-loop machine preserves its law. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedMachineAlt

open Cslib Cslib.Probability
open LevelledHE.Lib.Efficiency (drawRun_bind drawRun_mapM drawRun_pure)
open LevelledHE.Lib.EfficiencyAlt (LaneInput LaneSupported preparedLane laneGeneratedCircuit
  laneSquareRows selectLaneRows)

private theorem adjustBundle_index (N Q : ℕ) (B : List ℕ) :
    selectIndex (adjustBundle N Q B).length = selectIndex B.length := by
  cases B with
  | nil => rfl
  | cons a B => simp only [adjustBundle, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_map]

private theorem adjust_selected_index (N Q : ℕ) (B : List ℕ) (i : ℕ)
    (hi : i < 2 ^ Nat.log 2 B.length) :
    (adjustBundle N Q B).getD i 0 = adjustCiphertext N Q (B.getD i 0) := by
  cases B with
  | nil =>
    have hi' : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a B =>
    have hb : i < (a :: B).length :=
      hi.trans_le (Nat.pow_log_le_self 2 (by simp))
    simp only [adjustBundle, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact List.getD_map_of_lt _ _ _ _ hb

private theorem eval_select_adjustBundle (N Q : ℕ) (B : List ℕ) :
    ProbComp.eval (selectLane (adjustBundle N Q B)).run =
      (ProbComp.eval (selectLane B).run).map (adjustCiphertext N Q) := by
  simp only [selectLane, drawRun_bind, drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    adjustBundle_index, PMF.map_bind, PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro i hi
  have hlt : i < 2 ^ Nat.log 2 B.length := by
    rw [PMF.mem_support_iff, selectIndex, Lib.Samplers.eval_run_drawBits,
      Sanity.Samplers.eval_fairNumber] at hi
    by_contra h
    exact hi (ite_eq_right h)
  rw [adjust_selected_index N Q B i hlt]

private theorem eval_mapM_map_eq {α β γ δ : Type}
    (f : α → ProbComp β) (g : γ → ProbComp δ) (x : α → γ) (y : β → δ)
    (h : ∀ a, ProbComp.eval (g (x a)) = (ProbComp.eval (f a)).map y) (xs : List α) :
    ProbComp.eval ((xs.map x).mapM g) =
      (ProbComp.eval (xs.mapM f)).map (List.map y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rw [h, PMF.bind_map]
    congr 1
    funext b
    rw [ih]
    simp only [Function.comp_apply, PMF.bind_map]
    rfl

private theorem eval_adjusted_selections (N Q : ℕ) (B : List (List ℕ)) :
    ProbComp.eval (selectLaneRows (adjustOperands N Q B)).run =
      (ProbComp.eval (selectLaneRows B).run).map (List.map (List.map (adjustCiphertext N Q))) := by
  simp only [selectLaneRows, adjustOperands, drawRun_mapM]
  apply eval_mapM_map_eq
  intro A
  have h := eval_mapM_map_eq (fun _ : ℕ => (selectLane A).run)
    (fun _ : ℕ => (selectLane (adjustBundle N Q A)).run) id (adjustCiphertext N Q)
    (fun _ => eval_select_adjustBundle N Q A) (List.range 33)
  simpa only [List.map_id] using h

/-- The closed lane reuses a transition at every level and derives its initial ciphertexts anew. -/
noncomputable def preparedClosedInput (S : LevelledSetup) (a : ClosedLaneInput) (bits : List ℕ) :
    LaneInput where
  lam := a.1
  width := (S.paramTable a.1).t
  levels := (S.paramTable a.1).Gamma
  modulus := a.2.1.N
  transitions := List.replicate (S.paramTable a.1).Gamma a.2.1
  keyBits := bits
  nand := nodeIsNand a.2.2.1
  operands := adjustOperands a.2.1.N (S.paramTable a.1).Q a.2.2.2

/-- The evaluable lane first derives the encrypted key bits and then uses the prepared slot runner. -/
noncomputable def closedLaneProgram (S : LevelledSetup) (a : ClosedLaneInput) : ProbComp ℕ := do
  let bits ← (drawDerivedBits (a.2.1.toPublic (S.tp a.1))).run
  preparedLane S (preparedClosedInput S a bits)

/-- Exact domain inherited from the slot machine on repeated closed transition data. -/
def ClosedLaneSupported (S : LevelledSetup) (a : ClosedLaneInput) : Prop :=
  S.Tests a.1 ∧ a.2.1.WellFormed (S.tp a.1) ∧ a.2.1.N' = a.2.1.N

/-- Every derived ciphertext uses the final modular representative. -/
theorem mem_drawDerivedBits_lt {π : TransitionParams} (pub : TransitionPublic π)
    (hN : 0 < pub.N') {B : List ℕ} (hB : B ∈ (ProbComp.eval (drawDerivedBits pub).run).support) :
    ∀ c ∈ B, c < pub.N' ^ 2 := by
  let _ : NeZero (pub.N' ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  rw [drawDerivedBits, drawRun_mapM, ProbComp.mem_support_mapM_iff] at hB
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < (List.finRange (4 * π.t)).length := hB.length_eq.symm ▸ hi
  have hd := Sanity.Chain.forall₂_getElem hB i hi' hi
  simp only [drawRun_bind, drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hd
  obtain ⟨coins, _, hc⟩ := hd
  rw [hc]
  exact ZMod.val_lt _

/-- A supported preparation satisfies the existing lane timing invariant. -/
theorem prepared_closed_input_supported (S : LevelledSetup) (a : ClosedLaneInput)
    (ha : ClosedLaneSupported S a) {bits : List ℕ}
    (hb : bits ∈ (ProbComp.eval (drawDerivedBits (a.2.1.toPublic (S.tp a.1))).run).support) :
    LaneSupported S (preparedClosedInput S a bits) := by
  let g := (S.paramTable a.1).Gamma
  let d := a.2.1
  have hg : 0 < g := Lanes.gamma_pos S.alpha S.theta S.delta' a.1
  have hget (i : ℕ) (hi : i < g) : (List.replicate g d).getD i default = d := by
    rw [List.getD_eq_getElem _ _ (List.length_replicate.symm ▸ hi), List.getElem_replicate]
  refine ⟨ha.1, Lanes.modulus_pos ha.2.1.1, List.length_replicate, ?_, ?_, ?_⟩
  · intro x hx
    exact (List.eq_of_mem_replicate hx).symm ▸ ha.2.1
  · intro i hi
    change i + 1 < g at hi
    change ((List.replicate g d).getD i default).N' = ((List.replicate g d).getD (i + 1) default).N
    rw [hget _ (by omega), hget _ hi]
    exact ha.2.2
  · intro c hc
    change c < ((List.replicate g d).getD 0 default).N ^ 2
    rw [hget _ hg, ← ha.2.2]
    exact mem_drawDerivedBits_lt _ (Lanes.modulus_pos ha.2.1.2.1) hb c hc

/-- Every supported runner output is a representative modulo the squared closed modulus. -/
theorem closed_lane_program_output_lt (S : LevelledSetup) (a : ClosedLaneInput)
    (ha : ClosedLaneSupported S a) {c : ℕ} (hc : c ∈ (closedLaneProgram S a).eval.support) :
    c < a.2.1.N ^ 2 := by
  rw [closedLaneProgram, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨bits, _, h⟩ := hc
  let g := (S.paramTable a.1).Gamma
  have hg : 0 < g := Lanes.gamma_pos S.alpha S.theta S.delta' a.1
  let l := preparedClosedInput S a bits
  have he : (l.transitions.getD (l.levels - 1) default).N' = a.2.1.N := by
    change ((List.replicate g a.2.1).getD (g - 1) default).N' = _
    rw [List.getD_eq_getElem _ _ (List.length_replicate.symm ▸ (by omega : g - 1 < g)),
      List.getElem_replicate]
    exact ha.2.2
  have hpos : 0 < (l.transitions.getD (l.levels - 1) default).N' := by
    rw [he]
    exact Lanes.modulus_pos ha.2.1.1
  have hout := EfficiencyAlt.prepared_lane_output_lt S l hg hpos h
  rwa [he] at hout

private theorem runSlots_key_prefix {π : TransitionParams} {keys keys' : ℕ → TransitionPublic π}
    (C : LeveledCircuit) (bits : List ℕ) (coins : ℕ → ℕ → SlotCoins π) (n : ℕ)
    (h : ∀ i < n, keys i = keys' i) :
    runSlots keys C bits coins n = runSlots keys' C bits coins n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runSlots, runSlots, h _ (Nat.lt_succ_self _), ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]

private theorem prepared_closed_circuit (S : LevelledSetup) (a : ClosedLaneInput)
    (bits : List ℕ) (selected : List (List ℕ)) (hN : 0 < a.2.1.N) :
    laneGeneratedCircuit S (preparedClosedInput S a bits)
      (selected.map (List.map (adjustCiphertext a.2.1.N (S.tp a.1).Q))) =
      S.closedLaneCircuit a.1 a.2.1.N a.2.2.1 selected := by
  have h : laneSquareRows (preparedClosedInput S a bits)
      (selected.map (List.map (adjustCiphertext a.2.1.N (S.tp a.1).Q))) =
      selected.flatten.map (closedDecodePowers (S.tp a.1).t a.2.1.N (S.tp a.1).Q) := by
    unfold laneSquareRows
    have hmerge : (selected.map (List.map (adjustCiphertext a.2.1.N (S.tp a.1).Q))).flatten =
        selected.flatten.map (adjustCiphertext a.2.1.N (S.tp a.1).Q) := by
      induction selected with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    rw [hmerge]
    have hcast : (selected.flatten.map (adjustCiphertext a.2.1.N (S.tp a.1).Q)).flatMap
        (fun c : ℕ => (pure (c : ZMod (a.2.1.N ^ 2)) : List (ZMod (a.2.1.N ^ 2)))) =
        (selected.flatten.map (adjustCiphertext a.2.1.N (S.tp a.1).Q)).map
          (fun c : ℕ => (c : ZMod (a.2.1.N ^ 2))) := List.flatMap_pure_eq_map _ _
    change ((selected.flatten.map (adjustCiphertext a.2.1.N (S.tp a.1).Q)).flatMap
        (fun c : ℕ => (pure (c : ZMod (a.2.1.N ^ 2)) : List (ZMod (a.2.1.N ^ 2))))).map
        (fun c => List.ofFn fun i : Fin (4 * (S.tp a.1).t) => squarings a.2.1.N c i) = _
    rw [hcast, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [closedDecodePowers, Function.comp_apply]
    rw [adjust_ciphertext_eq _ _ _ hN]
  rw [laneGeneratedCircuit, h]
  cases ht : a.2.2.1 <;>
    simp only [preparedClosedInput, nodeIsNand, ht, LevelledSetup.closedLaneCircuit,
      LevelledSetup.paramTable, LevelledSetup.tp, ite_true, Bool.false_eq_true, ite_false]
  all_goals rfl

private theorem laneRun_key_prefix {π : TransitionParams} {keys keys' : ℕ → TransitionPublic π}
    (C : LeveledCircuit) (bits : List ℕ) (n : ℕ) (h : ∀ i < n, keys i = keys' i) :
    ProbComp.eval (laneRun π n keys C bits).run = ProbComp.eval (laneRun π n keys' C bits).run := by
  simp only [laneRun, drawRun_bind, drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  apply congrArg (PMF.bind (ProbComp.eval (drawRunCoins π C).run))
  funext coins
  exact congrArg (fun B : List ℕ => PMF.pure (B.getD 0 0)) (runSlots_key_prefix C bits coins n h)

/-- Replicating the key through precisely the executed levels preserves every lane output. -/
private theorem prepared_closed_run (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (C : LeveledCircuit) (bits : List ℕ) :
    ProbComp.eval (laneRun (S.tp lam) (S.prm lam).Gamma
      (fun i => ((List.replicate (S.prm lam).Gamma d).getD i default).toPublic (S.tp lam)) C bits).run =
    ProbComp.eval (laneRun (S.tp lam) (S.prm lam).Gamma (fun _ => d.toPublic (S.tp lam)) C bits).run := by
  apply laneRun_key_prefix
  intro i hi
  rw [List.getD_eq_getElem _ _ (List.length_replicate.symm ▸ hi), List.getElem_replicate]

/-- The executable order draws independent key-bit coins before selections. The exact capped law
is unchanged on well-formed closed-transition inputs. -/
theorem closed_lane_program_eval (S : LevelledSetup) (a : ClosedLaneInput)
    (ha : ClosedLaneSupported S a) :
    ProbComp.eval (closedLaneProgram S a) =
      ProbComp.eval (S.closedLane a.1 (a.2.1.toPublic (S.tp a.1)) a.2.2.1 a.2.2.2).run := by
  have hN := Lanes.modulus_pos ha.2.1.1
  unfold closedLaneProgram LevelledSetup.closedLane LevelledSetup.closedLaneWithSelections
  simp only [drawRun_bind, ProbComp.eval_bind]
  let pub := a.2.1.toPublic (S.tp a.1)
  let D := ProbComp.eval (drawDerivedBits pub).run
  let A := ProbComp.eval (selectLaneRows a.2.2.2).run
  let f := fun selected bits =>
    ProbComp.eval (laneRun (S.tp a.1) (S.prm a.1).Gamma (fun _ => pub)
      (S.closedLaneCircuit a.1 pub.N a.2.2.1 selected) bits).run
  change D.bind (fun bits => ProbComp.eval (preparedLane S (preparedClosedInput S a bits))) =
    A.bind (fun selected => D.bind (f selected))
  rw [PMF.bind_comm A D f]
  congr 1
  funext bits
  unfold preparedLane
  simp only [drawRun_bind, ProbComp.eval_bind]
  have hsel : (preparedClosedInput S a bits).operands =
      adjustOperands a.2.1.N (S.tp a.1).Q a.2.2.2 := rfl
  rw [hsel, eval_adjusted_selections, PMF.bind_map]
  congr 1
  funext selected
  simp only [Function.comp_apply]
  rw [prepared_closed_circuit S a bits selected hN]
  exact prepared_closed_run S a.1 a.2.1 _ bits

end LevelledHE.Lib.ClosedMachineAlt

end
