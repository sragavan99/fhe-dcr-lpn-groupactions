module

public import LevelledHE.Lib.SEClosed.Schedule
public import LevelledHE.Lib.SEClosed.Bundles
import LevelledHE.Lib.SELevelled.Distribution
import Mathlib.Data.List.Induction

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Lib.SELevelled

private theorem update_ready {G : Type} [DecidableEq G] {L : Type} {Good : G → L → Prop}
    {s : L} {E : Type} (index : E → G)
    {gs : List E} {g : E} {prev : G → L}
    (hbefore : ∀ u ∈ gs, Good (index u) (prev (index u))) (hnew : Good (index g) s) :
    ∀ u ∈ gs ++ [g], Good (index u) (Function.update prev (index g) s (index u)) := by
  intro u hu
  by_cases he : index u = index g
  · rw [he, Function.update_self]
    exact hnew
  · rw [Function.update_of_ne he]
    apply hbefore
    exact (List.mem_append.mp hu).resolve_right (by
      intro he'
      rw [List.mem_singleton.mp he'] at he
      exact he rfl)

private theorem nu_eq (lam : ℕ) :
    (SE.params lam).nu = 2 ^ Nat.clog 2 (4096 * ((SE.params lam).v ^ 2 + 1)) := rfl

attribute [local irreducible] SE.params SE.closedGateBundle Ready

set_option maxRecDepth 2000 in
set_option maxHeartbeats 700000 in
/-- As in Part I's `closedEvalBundles_failure_le`, charge the first failed vote along the
live schedule or the appended identity's vote. -/
theorem closedEvalBundles_ready_failure_le {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    {m : ℕ} (C : SE.SchemeCircuit m) (bits : Fin m → Bool) (inputs : Fin m → List SE.Pair)
    (hinput : ∀ i, Ready key.publicData.N key.x (bits i) (inputs i)) :
    Pr[(SE.closedEvalBundles lam (SE.params lam) key.transition.pub C inputs).run.eval,
      {B | ¬ Ready key.publicData.N key.x (C.eval SE.schemeInterpretation bits 0) B}] ≤
        closedEvalBound lam (SE.params lam).nu (SE.closedGateCount C) := by
  let p := SE.params lam
  let pub := key.transition.pub
  let N := key.publicData.N
  let x := key.x
  let val := C.program.trace SE.schemeInterpretation bits
  let G := Fin C.size
  let W := Wire m C.size
  let E := ClosedScheduleEntry C
  let State := G → List SE.Pair
  let init : State := fun _ => []
  let atWire (prev : State) : W → List SE.Pair
    | .input i => inputs i
    | .gate g =>
      match (C.program.lines g).op with
      | .const b => [SE.constantPair N b]
      | _ => prev g
  let gs := SE.closedSchedule C
  let j := Nat.clog 2 (4096 * (closedLaneIndex (SE.closedGateCount C) + logLam lam ^ 2 + 1))
  let n := 2 ^ j
  let δ := Real.exp (-(n : ℝ) / 38)
  let step (prev : State) (e : E) : SE.DrawComp State := do
    let B ← SE.closedGateBundle p pub (SE.derivedInputs pub) e.2.1 (e.2.2.map (atWire prev)) n
    pure (Function.update prev e.1 B)
  let law (l : List E) := (SE.DrawComp.run (l.foldlM step init)).eval
  let bad (l : List E) : Set State := {prev | ∃ e ∈ l, ¬ Ready N x (val (.gate e.1)) (prev e.1)}
  have hready (l : List E) (prev : State) (h : prev ∉ bad l) (w : W)
      (hw : ∀ g, w = .gate g → (∀ b, (C.program.lines g).op ≠ .const b) → ∃ e ∈ l, e.1 = g) :
      Ready N x (val w) (atWire prev w) := by
    cases w with
    | input i => exact hinput i
    | gate g =>
      have hv := (C.program.lines_eval SE.schemeInterpretation bits g).symm
      cases he : (C.program.lines g).op with
      | const b =>
        have hvalue : val (.gate g) = b := by
          generalize hline : C.program.lines g = line at hv he
          obtain ⟨op, wires⟩ := line
          change op = .const b at he
          subst op
          exact hv
        simpa only [atWire, he, hvalue] using constantPair_ready hk b
      | nand =>
        obtain ⟨e, hel, he'⟩ := hw g rfl (fun b hb => by simp only [he, reduceCtorEq] at hb)
        simp only [atWire, he]
        by_contra hn
        exact h ⟨e, hel, he'.symm ▸ hn⟩
      | ident =>
        obtain ⟨e, hel, he'⟩ := hw g rfl (fun b hb => by simp only [he, reduceCtorEq] at hb)
        simp only [atWire, he]
        by_contra hn
        exact h ⟨e, hel, he'.symm ▸ hn⟩
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  have hfold : ∀ l : List E, l <+: gs → Pr[law l, bad l] ≤ (l.length : ℝ) * δ := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      have h : bad [] = ∅ := by ext prev; simp [bad]
      rw [h]
      simp
    | append_singleton pref e ih =>
      intro hp
      have hp' := (List.prefix_append pref [e]).trans hp
      have he : e ∈ SE.closedSchedule C := hp.sublist.subset (List.mem_append_right _ List.mem_cons_self)
      have hprev := ih hp'
      have hlaw : law (pref ++ [e]) = (law pref).bind (fun prev => (step prev e).run.eval) := by
        simp only [law, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure, eval_draw_bind]
      rw [hlaw]
      refine (Lib.Lanes.prob_bind_le_add (law pref) _ (bad pref) (bad (pref ++ [e])) hδ ?_).trans ?_
      · intro prev _ hgood
        let ops := e.2.2
        let out := (SE.closedGateBundle p pub (SE.derivedInputs pub) e.2.1
          (ops.map (atWire prev)) n).run.eval
        have hop (w : W) (hw : w ∈ ops) : Ready N x (val w) (atWire prev w) := by
          apply hready pref prev hgood w
          intro g hg hc
          rw [hg] at hw
          exact closedSchedule_operand_mem_prefix C hp hw hc
        have hval := closedSchedule_gate_value C bits he
        have htail := closedGateBundle_ready_failure_le ht hk val e.2.1 ops (atWire prev)
          hval.1 hop j
        have hout : Pr[out, {B | ¬ Ready N x (val (.gate e.1)) B}] ≤ δ := by
          have hvalue : val (.gate e.1) = NodeType.casesOn e.2.1
              (!((ops.map val).getD 0 false && (ops.map val).getD 1 false))
              ((ops.map val).getD 0 false) := by
            cases hety : e.2.1 <;> simpa only [hety] using hval.2
          change Pr[out, {B | ¬ Ready N x (NodeType.casesOn e.2.1
            (!((ops.map val).getD 0 false && (ops.map val).getD 1 false))
            ((ops.map val).getD 0 false)) B}] ≤ δ at htail
          rwa [hvalue]
        have hstep : (step prev e).run.eval = out.map (Function.update prev e.1) := by
          dsimp only [step]
          rw [eval_draw_bind]
          simp only [eval_draw_pure]
          exact PMF.bind_pure_comp _ _
        change Pr[(step prev e).run.eval, bad (pref ++ [e])] ≤ δ
        rw [hstep, PMF.toOuterMeasure_map_apply]
        refine (PMF.toOuterMeasure_toReal_mono_on_support out
          (t := {B | ¬ Ready N x (val (.gate e.1)) B}) ?_).trans hout
        intro B _ hf hg
        have hall := update_ready (Good := fun g B => Ready N x (val (.gate g)) B) Prod.fst
          (fun u hu => not_not.mp (fun h => hgood ⟨u, hu, h⟩)) hg
        obtain ⟨u, hu, hb⟩ := hf
        exact hb (hall u hu)
      · rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add hprev le_rfl
  let final (prev : State) := (SE.closedGateBundle p pub (SE.derivedInputs pub) .ident
    [atWire prev (C.outputs 0)] p.nu).run.eval
  let fail : Set (List SE.Pair) := {B | ¬ Ready N x (C.eval SE.schemeInterpretation bits 0) B}
  have hEval : (SE.closedEvalBundles lam p pub C inputs).run.eval = (law gs).bind final := by
    simp only [SE.closedEvalBundles, law, gs, final, step, init, atWire, n, N, j,
      SE.closedGateCount, nuL, eval_draw_bind]
    rfl
  rw [hEval]
  let δ' := Real.exp (-(p.nu : ℝ) / 38)
  have hFinal : Pr[(law gs).bind final, fail] ≤ Pr[law gs, bad gs] + δ' := by
    apply Lib.Lanes.prob_bind_le_add (law gs) final (bad gs) fail (show 0 ≤ δ' from Real.exp_nonneg _)
    intro prev _ hgood
    have hr := hready gs prev hgood (C.outputs 0) fun g hg hc => closedSchedule_output_mem C hg hc
    let j' := Nat.clog 2 (4096 * (p.v ^ 2 + 1))
    have hh := closedGateBundle_ready_failure_le ht hk val .ident [C.outputs 0] (atWire prev) rfl
      (fun w hw => (List.mem_singleton.mp hw).symm ▸ hr) j'
    have hnu : p.nu = 2 ^ j' := nu_eq lam
    change Pr[(SE.closedGateBundle p pub (SE.derivedInputs pub) .ident
      [atWire prev (C.outputs 0)] p.nu).run.eval,
      {B | ¬ Ready N x (val (C.outputs 0)) B}] ≤ Real.exp (-(p.nu : ℝ) / 38)
    rw [hnu]
    exact hh
  have hf := hfold gs List.prefix_rfl
  refine hFinal.trans ((add_le_add hf (le_refl δ')).trans_eq ?_)
  have hcount : SE.closedGateCount C - 1 = gs.length := Nat.add_sub_cancel _ _
  unfold closedEvalBound
  rw [hcount]
  rfl

end LevelledHE.Lib.SEClosed

end
