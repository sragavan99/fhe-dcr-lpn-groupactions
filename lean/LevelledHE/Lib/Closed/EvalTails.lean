module

public import LevelledHE.Lib.Closed.LaneSupport
public import LevelledHE.Lib.Closed.EvalSupport
public import LevelledHE.Lib.Paillier.Phase
public import LevelledHE.Sanity.Paillier
public import Mathlib.Data.List.Induction

/-! First-bad-gate analysis along the pruned closed evaluator. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

open Cslib Cslib.Circuits Cslib.Probability Lib.Lanes

private def Ready (N : ℕ) (b : Bool) (B : List ℕ) : Prop :=
  (∃ j, B.length = 2 ^ j) ∧ (∀ c ∈ B, c < N ^ 2) ∧ GoodBundle N B b

private theorem closedConstant_ready {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (b : Bool) :
    Ready N b [closedConstantLane N b] := by
  have ht' := (by decide : 3 ≤ 64).trans ht
  have hpos := modulus_pos hN
  let _ : NeZero N := ⟨hpos.ne'⟩
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
  have hp := lem_paillier t N ht' hN
  obtain ⟨hn, ho⟩ := Paillier.one_lt_and_odd_of_isModulus ht' hN
  have hs := (Sanity.Paillier.nstar_le_of_isModulus (by omega : 1 ≤ t) hN).1
  obtain ⟨henc, _, hsmall⟩ := Paillier.cleanBitEncrypt_phase hn ho hp.1 hs b 1 isUnit_one
  have hc : (closedConstantLane N b : ZMod (N ^ 2)) = cleanBitEncrypt N b 1 := ZMod.natCast_zmod_val _
  have hb : decodedBit N (closedConstantLane N b) = b := by
    rw [hc]
    exact hp.2.2.2.2.2.2.2.2 _ _ _ henc (hsmall.trans_lt (initial_error_lt_quarter ht))
  have hu : IsUnit (closedConstantLane N b : ZMod (N ^ 2)) := by rw [hc]; exact henc.1
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact ZMod.val_lt _
  · classical
    rw [goodBundle_iff_filter]
    simp [hu, hb]

private theorem closedInput_ready {S : LevelledSetup} {lam : ℕ} (ht : S.Tests lam)
    {key : TransitionKey (S.tp lam)} (hk : key.IsClosed) {ℓ : ℕ}
    (input : Fin ℓ → List ℕ) (μ : Fin ℓ → Bool)
    (hi : ∀ i, ClosedBundleShape (S.prm lam).nu key.pub.N (input i) ∧ GoodBundle key.pub.N (input i) (μ i)) :
    ∀ i : Fin (ℓ + 2), Ready key.pub.N (Fin.append μ ![false, true] i)
      (Fin.append input ![[closedConstantLane key.pub.N false], [closedConstantLane key.pub.N true]] i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    obtain ⟨⟨hlen, hlt⟩, hgood⟩ := hi j
    refine ⟨?_, hlt, hgood⟩
    rcases hlen with h | h
    · exact ⟨0, h⟩
    · exact ⟨_, h⟩
  · rw [Fin.append_right, Fin.append_right]
    fin_cases j
    · exact closedConstant_ready ht.t_ge hk.1.modulus false
    · exact closedConstant_ready ht.t_ge hk.1.modulus true

private theorem mem_closedRelevantGates {ℓ : ℕ} (C : NandCircuit ℓ 1) (g : Fin C.size) :
    g ∈ closedRelevantGates C ↔ Kept C (.gate g) := by
  simp [closedRelevantGates]

private theorem closedRelevantGates_ordered {ℓ : ℕ} (C : NandCircuit ℓ 1) :
    (closedRelevantGates C).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange C.size).filter _

private theorem relevant_earlier_mem {ℓ : ℕ} (C : NandCircuit ℓ 1)
    {pref : List (Fin C.size)} {g w : Fin C.size} (hp : pref ++ [g] <+: closedRelevantGates C)
    (hw : w ∈ closedRelevantGates C) (hlt : w < g) : w ∈ pref := by
  obtain ⟨suff, h⟩ := hp
  rw [List.append_assoc, List.singleton_append] at h
  rw [← h, List.mem_append, List.mem_cons] at hw
  rcases hw with hw | he | hw
  · exact hw
  · exact (hlt.ne he).elim
  · have ho := closedRelevantGates_ordered C
    rw [← h, List.pairwise_append, List.pairwise_cons] at ho
    exact (hlt.asymm (ho.2.1.1 w hw)).elim

private theorem relevant_operand_mem {ℓ : ℕ} (C : NandCircuit ℓ 1)
    {pref : List (Fin C.size)} {g w : Fin C.size} (hp : pref ++ [g] <+: closedRelevantGates C)
    (i : Fin 2) (hi : (C.program.lines g).wires i = .gate w) :
    w ∈ pref := by
  have hmem : g ∈ closedRelevantGates C := hp.sublist.subset (List.mem_append_right _ (by simp))
  have hkeep := (mem_closedRelevantGates C g).mp hmem
  have hw : Kept C (.gate w) := hkeep.tail ⟨g, rfl, i, hi⟩
  exact relevant_earlier_mem C hp ((mem_closedRelevantGates C w).mpr hw)
    (C.program.lt_of_lines_wires_eq_gate g i w hi)

private theorem update_mem_bad {G : Type} [DecidableEq G] {Good : G → List ℕ → Prop}
    {l : List G} {g : G} {prev : G → List ℕ} {B : List ℕ}
    (hbefore : ∀ u ∈ l, Good u (prev u)) (hB : Good g B) :
    ∀ u ∈ l ++ [g], Good u (Function.update prev g B u) := by
  intro u hu
  by_cases he : u = g
  · subst u
    simpa only [Function.update_self] using hB
  · rw [Function.update_of_ne he]
    apply hbefore
    exact (List.mem_append.mp hu).resolve_right (by simpa)

private theorem eval_run_bind_pure {α β : Type} (p : DrawComp α) (f : α → β) :
    ProbComp.eval (DrawComp.run (p >>= fun a => pure (f a))) =
      (ProbComp.eval (DrawComp.run p)).map f := by
  simp only [eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
  exact PMF.bind_pure_comp _ _

set_option maxHeartbeats 700000 in
/-- A bad returned bundle is charged to the first failed vote of a relevant NAND gate or to
the final identity. Each per-gate estimate is conditional on the earlier bundles. -/
theorem closedEvalBundles_failure_le (lane : Statements.lem_closed_lane)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed)
    {ℓ : ℕ} (C : NandCircuit ℓ 1) (μ : Fin ℓ → Bool) (inputs : Fin ℓ → List ℕ)
    (hi : ∀ i, ClosedBundleShape (S.prm lam).nu key.pub.N (inputs i) ∧ GoodBundle key.pub.N (inputs i) (μ i)) :
    Pr[ProbComp.eval (DrawComp.run (S.closedEvalBundles lam key.pub C inputs)),
      {B | ¬ GoodBundle key.pub.N B (NandCircuit.eval C μ 0)}] ≤
      closedEvalBound lam (S.prm lam).nu (closedGateCount C) := by
  let N := key.pub.N
  let μ' := Fin.append μ ![false, true]
  let val := wireValue C μ'
  let G := Fin C.size
  let W := Wire (ℓ + 2) C.size
  let State := G → List ℕ
  let init : State := fun _ => []
  let initial := Fin.append inputs ![[closedConstantLane N false], [closedConstantLane N true]]
  let atWire (prev : State) : W → List ℕ
    | .input i => initial i
    | .gate g => prev g
  let gs := closedRelevantGates C
  let n := nuL lam (closedLaneIndex (closedGateCount C))
  let δ := Real.exp (-(n : ℝ) / 38)
  let step (prev : State) (g : G) : DrawComp State := do
    let line := C.program.lines g
    let B ← S.closedGateBundle lam key.pub .nand
      [atWire prev (line.wires 0), atWire prev (line.wires 1)] n
    pure (Function.update prev g B)
  let law (l : List G) := ProbComp.eval (DrawComp.run (l.foldlM step init))
  let bad (l : List G) : Set State := {prev | ∃ g ∈ l, ¬ Ready N (val (.gate g)) (prev g)}
  have hready (l : List G) (prev : State) (h : prev ∉ bad l) (w : W)
      (hw : ∀ g, w = .gate g → g ∈ l) : Ready N (val w) (atWire prev w) := by
    cases w with
    | input i => exact closedInput_ready ht hk inputs μ hi i
    | gate g =>
      by_contra hn
      exact h ⟨g, hw g rfl, hn⟩
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  have hfold : ∀ l : List G, l <+: gs → Pr[law l, bad l] ≤ (l.length : ℝ) * δ := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      have h : bad [] = ∅ := by
        ext prev
        simp [bad]
      rw [h]
      simp
    | append_singleton pref g ih =>
      intro hp
      have hp' := (List.prefix_append pref [g]).trans hp
      have hprev := ih hp'
      have hlaw : law (pref ++ [g]) = (law pref).bind
          (fun prev => ProbComp.eval (DrawComp.run (step prev g))) := by
        simp only [law, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, eval_run_eq_evalWith,
          OracleComp.evalWith_bind, bind_pure]
      rw [hlaw]
      refine (prob_bind_le_add (law pref) _ (bad pref) (bad (pref ++ [g])) hδ ?_).trans ?_
      · intro prev _ hgood
        let ops : List W := [(C.program.lines g).wires 0, (C.program.lines g).wires 1]
        let p := ProbComp.eval (DrawComp.run
          (S.closedGateBundle lam key.pub .nand (ops.map (atWire prev)) n))
        have hop (w : W) (hw : w ∈ ops) : Ready N (val w) (atWire prev w) := by
          apply hready pref prev hgood w
          intro u hu
          have he : ∃ i : Fin 2, (C.program.lines g).wires i = w := by
            rcases List.mem_cons.mp hw with h | h
            · exact ⟨0, h.symm⟩
            · exact ⟨1, (List.mem_singleton.mp h).symm⟩
          obtain ⟨i, hi⟩ := he
          exact relevant_operand_mem C hp i (hi.trans hu)
        have htail := closedLane_failure_le lane S hgen lam ht key hk val .nand ops (atWire prev)
          rfl (fun w hw => (hop w hw).1) (fun w hw => (hop w hw).2.1) (fun w hw => (hop w hw).2.2)
        have hv : val (.gate g) = !(val ((C.program.lines g).wires 0) && val ((C.program.lines g).wires 1)) :=
          wireValue_gate C μ' g
        have hb (b : Bool) := closedGateBundle_failure_le S lam key.pub .nand
          (ops.map (atWire prev)) b n hn
        have hlane : Pr[ProbComp.eval (DrawComp.run (S.closedLane lam key.pub .nand (ops.map (atWire prev)))),
            {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = val (.gate g))}] ≤ 1 / 100 := by
          rw [hv]
          exact htail
        have htail' := hb (val (.gate g)) hlane
        have hstep : ProbComp.eval (DrawComp.run (step prev g)) = p.map (Function.update prev g) :=
          eval_run_bind_pure _ _
        change Pr[ProbComp.eval (DrawComp.run (step prev g)), bad (pref ++ [g])] ≤ δ
        rw [hstep, PMF.toOuterMeasure_map_apply]
        refine le_trans (PMF.toOuterMeasure_toReal_mono_on_support p
          (t := {B | ¬ GoodBundle key.pub.N B (val (.gate g))}) ?_) ?_
        swap
        · dsimp only [p, δ]
          exact htail'
        intro B hB hf hg
        dsimp only [p] at hB
        have hshape := closedGateBundle_support S lam key hk .nand (ops.map (atWire prev)) n hB
        have hnew : Ready N (val (.gate g)) B := ⟨⟨_, hshape.1⟩, hshape.2, hg⟩
        have hall := update_mem_bad
          (Good := fun u B => Ready N (val (.gate u)) B)
          (fun u hu => not_not.mp (fun h => hgood ⟨u, hu, h⟩)) hnew
        obtain ⟨u, hu, hbad⟩ := hf
        exact hbad (hall u hu)
      · rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add_left hprev δ
  let final (prev : State) := ProbComp.eval (DrawComp.run
    (S.closedGateBundle lam key.pub .ident [atWire prev (C.outputs 0)] (S.prm lam).nu))
  let E := {B | ¬ GoodBundle N B (NandCircuit.eval C μ 0)}
  have hEval : ProbComp.eval (DrawComp.run (S.closedEvalBundles lam key.pub C inputs)) =
      (law gs).bind final := by
    simp only [LevelledSetup.closedEvalBundles, law, gs, final, step, init, atWire, initial, n, N,
      eval_run_eq_evalWith, OracleComp.evalWith_bind]
    rfl
  rw [hEval]
  let δ' := Real.exp (-((S.prm lam).nu : ℝ) / 38)
  have hFinal : Pr[(law gs).bind final, E] ≤ Pr[law gs, bad gs] + δ' := by
    apply prob_bind_le_add (law gs) final (bad gs) E (show 0 ≤ δ' from Real.exp_nonneg _)
    intro prev _ hgood
    have hr := hready gs prev hgood (C.outputs 0) fun g hg =>
      (mem_closedRelevantGates C g).mpr (show Kept C (.gate g) from hg ▸ Relation.ReflTransGen.refl)
    have htail := closedLane_failure_le lane S hgen lam ht key hk val .ident [C.outputs 0] (atWire prev)
      rfl (fun w hw => (List.mem_singleton.mp hw).symm ▸ hr.1)
      (fun w hw => (List.mem_singleton.mp hw).symm ▸ hr.2.1)
      (fun w hw => (List.mem_singleton.mp hw).symm ▸ hr.2.2)
    have htail' : Pr[ProbComp.eval (DrawComp.run
        (S.closedLane lam key.pub .ident [atWire prev (C.outputs 0)])),
        {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = NandCircuit.eval C μ 0)}] ≤ 1 / 100 :=
      htail
    have hnu : 0 < (S.prm lam).nu := Nat.pow_pos (by decide)
    have hout := closedGateBundle_failure_le S lam key.pub .ident
      [atWire prev (C.outputs 0)] (NandCircuit.eval C μ 0) (S.prm lam).nu hnu htail'
    change Pr[final prev, E] ≤ δ'
    dsimp only [final, E, δ', N]
    exact hout
  have hf := hfold gs List.prefix_rfl
  refine hFinal.trans ((add_le_add_left hf δ').trans_eq ?_)
  have hcount : closedGateCount C - 1 = gs.length := Nat.add_sub_cancel _ _
  unfold closedEvalBound
  rw [hcount]

end LevelledHE.Lib.Closed

end
