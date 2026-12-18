module

public import LevelledHE.Lib.SELevelled.Reachable
public import LevelledHE.Lib.SELevelled.KeyEndpoints
public import LevelledHE.Lib.SELevelled.NodeSemantics
public import LevelledHE.Lib.SELevelled.Votes

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

/-- The coordinate marginal for a supported traversal, as in Part I's
`Lib.Lanes.evalWith_mapM_getD`. -/
theorem mem_of_mem_draw_mapM {α β : Type} (xs : List α) (draw : α → SE.DrawComp β)
    {ys : List β} (hy : ys ∈ (SE.DrawComp.run (xs.mapM draw)).eval.support)
    {y : β} (h : y ∈ ys) : ∃ x ∈ xs, y ∈ (SE.DrawComp.run (draw x)).eval.support := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  have hlen := length_of_mem_draw_mapM xs draw hy
  let i : Fin xs.length := ⟨j, hlen ▸ hj⟩
  have he : ys[j] = ys.getD i ys[j] := (List.getD_eq_getElem _ _ hj).symm
  have hp : ys[j] ∈ ((SE.DrawComp.run (xs.mapM draw)).eval.map
      (fun l => l.getD i ys[j])).support := (PMF.mem_support_map_iff _ _ _).2 ⟨ys, hy, he.symm⟩
  simp only [eval_draw, Lanes.evalWith_mapM_getD] at hp
  rw [← eval_draw] at hp
  exact ⟨xs.get i, List.get_mem _ _, hp⟩

/-- The actual selection program draws 33 pairs per operand, each taken from that bundle. -/
theorem supported_selection {N : ℕ} (operands : List (List SE.Pair)) (sel : List (List SE.Pair))
    (hpow : ∀ B ∈ operands, ∃ j, B.length = 2 ^ j)
    (hrange : ∀ B ∈ operands, ∀ c ∈ B, SE.PairInRange N c)
    (hsel : sel ∈ (SE.DrawComp.run (SE.selectLaneInputs operands)).eval.support) :
    sel.length = operands.length ∧
      ∀ B ∈ sel, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange N c := by
  unfold SE.selectLaneInputs at hsel
  refine ⟨length_of_mem_draw_mapM _ _ hsel, ?_⟩
  intro B hB
  obtain ⟨src, hsrc, hbs⟩ := mem_of_mem_draw_mapM _ _ hsel hB
  refine ⟨(length_of_mem_draw_mapM _ _ hbs).trans List.length_range, ?_⟩
  intro c hc
  obtain ⟨_, _, hc'⟩ := mem_of_mem_draw_mapM _ _ hbs hc
  exact hrange src hsrc c (mem_of_mem_selectLane (hpow src hsrc) hc')

private theorem fallback_range {N : ℕ} (hN : 1 < N) :
    SE.PairInRange N (1, 1) := by
  refine ⟨?_, ?_⟩ <;> exact one_lt_pow₀ hN (by decide : 2 ≠ 0)

private theorem range_slotOutput {π : SE.TransitionParams} (table : SE.TransitionPublic π)
    (hN : 0 < table.N) (g : SE.SlotGate) (coins : SE.SlotCoins π) :
    SE.PairInRange table.N (SE.slotOutput table g coins) := by
  let : NeZero (table.N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

/-- All outputs of the slot-run evaluation are canonical at its last modulus, including
the default pair on ill-shaped circuits. -/
theorem range_laneRun {π : SE.TransitionParams} {N : ℕ} (hN : 1 < N) (Γ : ℕ) (hΓ : 0 < Γ)
    (tables : ℕ → SE.TransitionPublic π) (hmod : ∀ h, (tables h).N = N)
    (C : LeveledCircuit) (inputs : List SE.Pair)
    {c : SE.Pair} (hc : c ∈ (SE.DrawComp.run (SE.laneRun π Γ tables C inputs)).eval.support) :
    SE.PairInRange N c := by
  rw [SE.laneRun, eval_draw_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨coins, _, hc⟩ := hc
  rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
  subst c
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hΓ.ne'
  rw [SE.runSlots]
  let layer := C.layers.getD h []
  let f := fun (j : ℕ) (gate : LevelGate) =>
    SE.slotOutput (tables h) (SE.slotOfGate (SE.runSlots tables C inputs coins h) gate) (coins h j)
  change SE.PairInRange N ((layer.mapIdx f).getD 0 (1, 1))
  cases layer with
  | nil => exact fallback_range hN
  | cons g gs =>
    rw [List.mapIdx_cons, List.getD_cons_zero]
    rw [← hmod h]
    have hm : 0 < (tables h).N := by rw [hmod]; omega
    exact range_slotOutput _ hm _ _

theorem range_lane (lam : ℕ) (key : SE.EvalKey) (hN : 1 < key.N)
    (i : ℕ) (ty : NodeType) (operands : List (List SE.Pair))
    {c : SE.Pair} (hc : c ∈ (SE.DrawComp.run (SE.lane (SE.params lam) key i ty operands)).eval.support) :
    SE.PairInRange key.N c := by
  unfold SE.lane SE.laneFromTables SE.laneWithInputs at hc
  rw [eval_draw_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨sel, _, hc⟩ := hc
  have hΓ : 0 < (SE.params lam).Gamma := by
    change 0 < paramΓ (SE.params lam).t
    unfold paramΓ
    omega
  exact range_laneRun hN _ hΓ _ (fun _ => rfl) _ _ hc

variable {m : ℕ} (C : SE.SchemeCircuit m)

private theorem range_initial (p : SE.SchemeParams) (key : SE.EvalKey)
    (hkey : SE.IsKeyModulus p.toTransitionParams key.N) (hN : 1 < key.N)
    (cs : List (List Bool)) (w : Wire m C.size)
    {c : SE.Pair} (hc : c ∈ SE.initialBundles p key.N C cs w) : SE.PairInRange key.N c := by
  cases w with
  | input j =>
    rw [SE.initialBundles, List.mem_singleton] at hc
    subst c
    change SE.PairInRange key.N
      (if SE.PairUnit key.N (SE.pairOfWord p.t (cs.getD j [])) then
        SE.pairOfWord p.t (cs.getD j []) else (1, 1))
    split
    · rename_i h
      exact h.1
    · exact fallback_range hN
  | gate g =>
    change c ∈ (if Wire.gate g ∈ SE.keptWires C then
      match (C.program.lines g).op with
      | .const b => [SE.constantPair key.N b]
      | .nand | .ident => []
      else []) at hc
    split at hc
    · cases h : (C.program.lines g).op with
      | nand | ident => simp only [h, List.not_mem_nil] at hc
      | const b =>
        rw [h, List.mem_singleton] at hc
        subst c
        obtain ⟨μ, hμ⟩ := (SEClosed.correctLane_constantPair (x := 0) hkey hN b).1
        exact hμ.1.1
    · simp at hc

/-- All reachable input, constant, and positive-layer pairs have canonical representatives.
The invariant makes every selected pair admissible for the decoder generator. -/
theorem range_history (lam : ℕ) (key : SE.EvalKey)
    (hkey : SE.IsKeyModulus (SE.params lam).toTransitionParams key.N) (hN : 1 < key.N)
    (cs : List (List Bool)) (i : ℕ) {past : List (Wire m C.size → List SE.Pair)}
    (hp : past ∈ (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) key C cs i)).eval.support)
    (w : Wire m C.size) (hw : SE.isNode C key.L w i = true)
    {c : SE.Pair} (hc : c ∈ (past.headD fun _ => []) w) : SE.PairInRange key.N c := by
  let p := SE.params lam
  cases i with
  | zero =>
    rw [eval_history_zero, PMF.mem_support_pure_iff] at hp
    subst past
    exact range_initial C p key hkey hN cs w hc
  | succ i =>
    rw [eval_history_succ, PMF.mem_support_bind_iff] at hp
    obtain ⟨pre, _, hp⟩ := hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨bs, hb, rfl⟩ := hp
    have ht : bs w ∈ ((SE.DrawComp.run (SE.evalLayer lam p key C i
        (pre.headD fun _ => []))).eval.map (fun f => f w)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨bs, hb, rfl⟩
    rw [evalLayer_map_node C lam p key i _ w hw, SE.nodeBundle] at ht
    obtain ⟨_, _, hsingle⟩ := mem_of_mem_draw_mapM _ _ ht (show c ∈ bs w from hc)
    exact range_lane lam key hN i _ _ hsingle

end LevelledHE.Lib.SELevelled

end
