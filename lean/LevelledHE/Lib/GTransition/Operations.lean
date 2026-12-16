module

public import LevelledHE.Defs.G.Procedures
public import LevelledHE.Defs.G.Transition
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LevelledHE.Lib.GTransition

open LevelledHE.G
open LevelledHE.P2 (Program PaperGate PrimitiveCode RawPointPair)

variable {b width n total : ℕ} {α β : Type}

/-- The branchwise operation count is invariant under placement. -/
theorem maxOperations_rewire (flag : Bool) (p : Program b width n α) (wires : Fin n ↪ Fin total) :
    (p.rewire wires).maxOperations flag = p.maxOperations flag := by
  induction p with
  | done a => rfl
  | gate g valid body ih =>
    cases g with
    | h i => simp only [Program.rewire, Program.maxOperations, ih]
    | t i => simp only [Program.rewire, Program.maxOperations, ih]
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      simp only [Program.rewire, Program.maxOperations, ih]
  | measure i body ih => simp only [Program.rewire, Program.maxOperations, ih]
  | primitive code wires body ih => simp only [Program.rewire, Program.maxOperations, ih]

/-- Sequential composition adds the first program's bound and the uniform continuation bound. -/
theorem maxOperations_bind_le (flag : Bool) (p : Program b width n α) (f : α → Program b width n β)
    (budget : ℕ) (hf : ∀ a, (f a).maxOperations flag ≤ budget) :
    (p.bind f).maxOperations flag ≤ p.maxOperations flag + budget := by
  induction p with
  | done a => simpa only [Program.bind, Program.maxOperations, zero_add] using hf a
  | gate g valid body ih =>
    simpa only [Program.bind, Program.maxOperations, Nat.add_assoc] using
      Nat.add_le_add_left ih (if flag then 0 else 1)
  | measure i body ih =>
    simp only [Program.bind, Program.maxOperations, Nat.add_assoc]
    apply Nat.add_le_add_left
    exact max_le (le_trans (ih false) (Nat.add_le_add_right (le_max_left _ _) _))
      (le_trans (ih true) (Nat.add_le_add_right (le_max_right _ _) _))
  | primitive code wires body ih =>
    simp only [Program.bind, Program.maxOperations, Nat.add_assoc]
    apply Nat.add_le_add_left
    apply Finset.sup_le
    intro bits hbits
    exact (ih bits).trans (Nat.add_le_add_right (Finset.le_sup (f := fun bits => (body bits).maxOperations flag) hbits) _)

/-- Placing an action-only program preserves its allowed primitive codes. -/
theorem onlyAction_rewire (p : Program b width n α) (wires : Fin n ↪ Fin total)
    (hp : G.Program.OnlyAction p) : G.Program.OnlyAction (p.rewire wires) := by
  induction p with
  | done => trivial
  | gate g valid body ih =>
    cases g with
    | h i => exact ih hp
    | t i => exact ih hp
    | cnot i j =>
      obtain ⟨hi, hj, hij⟩ := valid
      exact ih hp
  | measure i body ih => exact fun bit => ih bit (hp bit)
  | primitive code wires body ih =>
    cases code with
    | action => exact ih Fin.elim0 hp
    | fourier => exact False.elim hp
    | rotated => exact False.elim hp

/-- Action-only programs are closed under sequential composition. -/
theorem onlyAction_bind (p : Program b width n α) (f : α → Program b width n β)
    (hp : G.Program.OnlyAction p) (hf : ∀ a, G.Program.OnlyAction (f a)) :
    G.Program.OnlyAction (p.bind f) := by
  induction p with
  | done a => exact hf a
  | gate g valid body ih => exact ih hp
  | measure i body ih => exact fun bit => ih bit (hp bit)
  | primitive code wires body ih =>
    cases code with
    | action => exact ih Fin.elim0 hp
    | fourier => exact False.elim hp
    | rotated => exact False.elim hp

private def ActionBound (budget : ℕ) (p : Program b width n α) : Prop :=
  G.Program.OnlyAction p ∧ p.maxOperations true ≤ budget

private theorem ActionBound.done {budget : ℕ} (a : α) : ActionBound budget (pure a : Program b width n α) := by
  exact ⟨trivial, Nat.zero_le _⟩

private theorem ActionBound.gate (g : PaperGate) (valid : g.WellFormed n) :
    ActionBound 0 (Program.applyGate g valid : Program b width n Unit) := ⟨trivial, le_rfl⟩

private theorem ActionBound.measure (wire : Fin n) :
    ActionBound 0 (Program.measureBit wire : Program b width n Bool) := ⟨fun _ => trivial, le_rfl⟩

private theorem ActionBound.action (wires : Fin (b + width + width) ↪ Fin n) :
    ActionBound 1 (Program.applyAction wires) := by
  refine ⟨trivial, ?_⟩
  change 1 + Finset.univ.sup (fun _ : P2.QWord 0 => 0) ≤ 1
  simp

private theorem ActionBound.weaken {k l : ℕ} {p : Program b width n α} (h : ActionBound k p) (kle : k ≤ l) :
    ActionBound l p := ⟨h.1, h.2.trans kle⟩

private theorem ActionBound.bind {k l : ℕ} {p : Program b width n α} {f : α → Program b width n β}
    (hp : ActionBound k p) (hf : ∀ a, ActionBound l (f a)) : ActionBound (k + l) (p >>= f) :=
  ⟨onlyAction_bind p f hp.1 (fun a => (hf a).1),
    (maxOperations_bind_le true p f l fun a => (hf a).2).trans (Nat.add_le_add_right hp.2 l)⟩

private theorem ActionBound.before {k : ℕ} {p : Program b width n α} {f : α → Program b width n β}
    (hp : ActionBound 0 p) (hf : ∀ a, ActionBound k (f a)) : ActionBound k (p >>= f) := by
  simpa only [zero_add] using hp.bind hf

private theorem ActionBound.after {k : ℕ} {p : Program b width n α} {f : α → Program b width n β}
    (hp : ActionBound k p) (hf : ∀ a, ActionBound 0 (f a)) : ActionBound k (p >>= f) := hp.bind hf

private theorem ActionBound.rewire {k : ℕ} {p : Program b width n α}
    (hp : ActionBound k p) (wires : Fin n ↪ Fin total) : ActionBound k (p.rewire wires) := by
  exact ⟨onlyAction_rewire p wires hp.1, (maxOperations_rewire true p wires).le.trans hp.2⟩

private theorem ActionBound.forM {γ : Type} (xs : List γ) (f : γ → Program b width n Unit)
    (hf : ∀ x ∈ xs, ActionBound 0 (f x)) : ActionBound 0 (xs.forM f) := by
  induction xs with
  | nil => exact ActionBound.done ()
  | cons a xs ih =>
    change ActionBound 0 (f a >>= fun _ => xs.forM f)
    exact (hf a (List.mem_cons_self ..)).before fun _ => ih fun x hx => hf x (List.mem_cons_of_mem _ hx)

private theorem ActionBound.mapM {γ τ : Type} (xs : List γ) (f : γ → Program b width n τ)
    (hf : ∀ x ∈ xs, ActionBound 0 (f x)) : ActionBound 0 (xs.mapM f) := by
  unfold List.mapM
  suffices h : ∀ acc, ActionBound 0 (List.mapM.loop f xs acc) from h []
  induction xs with
  | nil => intro acc; exact ActionBound.done _
  | cons a xs ih =>
    intro acc
    change ActionBound 0 (f a >>= fun x => List.mapM.loop f xs (x :: acc))
    exact (hf a (List.mem_cons_self ..)).before fun _ => ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _

private theorem ActionBound.foldlM {γ τ : Type} (xs : List γ) (f : τ → γ → Program b width n τ)
    (hf : ∀ a x, x ∈ xs → ActionBound 0 (f a x)) (a : τ) : ActionBound 0 (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact ActionBound.done _
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (hf a x (List.mem_cons_self ..)).before (ih fun a y hy => hf a y (List.mem_cons_of_mem _ hy))

private theorem actionBound_flip (i : Fin n) : ActionBound 0 (Program.flip i : Program b width n Unit) := by
  unfold Program.flip
  repeat' (apply ActionBound.before (ActionBound.gate _ _); intro _)
  exact ActionBound.done _

private theorem actionBound_measureWord {k : ℕ} (wires : Fin k → Fin n) :
    ActionBound 0 (Program.measureWord wires : Program b width n (P2.QWord k)) := by
  induction k with
  | zero => exact ActionBound.done _
  | succ k ih =>
    simp only [Program.measureWord]
    exact (ActionBound.measure _).before fun _ => (ih _).before fun _ => ActionBound.done _

private theorem actionBound_applyReversible (gates : List G.ReversibleGate) :
    ActionBound 0 (G.TransitionArithmetic.applyReversible gates : Program b width n Unit) := by
  unfold G.TransitionArithmetic.applyReversible
  apply ActionBound.forM
  intro g _
  split
  · exact ActionBound.forM _ _ fun _ _ => ActionBound.gate _ _
  · exact ActionBound.done _

private theorem actionBound_writeControlledPoint (pair : RawPointPair width) :
    ActionBound 0 (P2.writeControlledPoint pair : Program b width (P2.phaseRunQubits b width) Unit) := by
  unfold P2.writeControlledPoint
  apply ActionBound.forM
  intro i _
  dsimp only
  split
  case' isTrue => apply (actionBound_flip _).before; intro _
  all_goals
    split
    · exact ActionBound.gate _ _
    · exact ActionBound.done _

private theorem actionBound_actorAttempt (b order width : ℕ) : ActionBound 0 (actorAttemptProgram b order width) := by
  unfold actorAttemptProgram
  apply ActionBound.before (ActionBound.forM _ _ fun _ _ => ActionBound.gate _ _)
  intro _
  exact (actionBound_applyReversible _).before fun _ => ActionBound.measure _

private theorem actionBound_prepareActor (b order width : ℕ) : ActionBound 0 (prepareActor b order width) := by
  unfold prepareActor
  let list := List.finRange (b ^ 2)
  change ActionBound 0 (List.foldr _ _ list)
  induction list with
  | nil => exact ActionBound.done _
  | cons slot list ih =>
    simp only [List.foldr_cons]
    apply ((actionBound_actorAttempt b order width).rewire _).before
    intro accepted
    split
    · exact ActionBound.done _
    · exact ih

private theorem actionBound_trialPoint (b width : ℕ) (pair : RawPointPair width) :
    ActionBound 1 (trialPointProgram b width pair) := by
  unfold trialPointProgram
  apply (ActionBound.gate _ _).before
  intro _
  apply (actionBound_writeControlledPoint pair).before
  intro _
  apply (ActionBound.action _).after
  intro _
  exact (actionBound_writeControlledPoint pair).before fun _ =>
    (actionBound_measureWord _).before fun _ => ActionBound.done _

private theorem actionBound_hadamardTest (b order width constant : ℕ) (sine : Bool) :
    ActionBound 0 (hadamardTest b order width constant sine) := by
  unfold hadamardTest
  apply (ActionBound.gate _ _).before
  intro _
  apply (actionBound_applyReversible _).before
  intro _
  split
  case' isTrue => apply (ActionBound.forM _ _ (fun _ _ => ActionBound.gate _ _)).before; intro _
  all_goals
    apply (ActionBound.gate _ _).before
    intro _
    apply (ActionBound.measure _).before
    intro bit
    split
    · exact (actionBound_flip _).before fun _ => ActionBound.done _
    · exact ActionBound.done _

private theorem actionBound_trialMean (b order width constant : ℕ) (sine : Bool) :
    ActionBound 0 (trialMean b order width constant sine) := by
  unfold trialMean
  apply ActionBound.before
  · exact ActionBound.foldlM _ _ (fun _ _ _ =>
      (actionBound_hadamardTest _ _ _ _ _).before fun _ => ActionBound.done _) _
  · intro _
    exact ActionBound.done _

private theorem actionBound_trialEstimate (b order width : ℕ) :
    ActionBound 0 (trialEstimateProgram b order width) := by
  unfold trialEstimateProgram
  apply ActionBound.before
  · exact ActionBound.mapM _ _ (fun _ _ => (actionBound_trialMean _ _ _ _ _).before fun _ =>
      (actionBound_trialMean _ _ _ _ _).before fun _ => ActionBound.done _)
  · intro _
    exact ActionBound.done _

/-- Actor proposals are prepared and compared using only ordinary operations. -/
theorem prepareActor_noCalls (b order width : ℕ) :
    (prepareActor b order width).maxOperations true = 0 :=
  Nat.eq_zero_of_le_zero (actionBound_prepareActor b order width).2

/-- Generated reversible gates do not invoke any primitive. -/
theorem applyReversible_noCalls (gates : List G.ReversibleGate) :
    (G.TransitionArithmetic.applyReversible (b := b) (width := width) (n := n) gates).maxOperations true = 0 :=
  Nat.eq_zero_of_le_zero (actionBound_applyReversible gates).2

/-- The controlled point loader uses only ordinary gates. -/
theorem writeControlledPoint_noCalls (pair : RawPointPair width) :
    (P2.writeControlledPoint pair : Program b width (P2.phaseRunQubits b width) Unit).maxOperations true = 0 :=
  Nat.eq_zero_of_le_zero (actionBound_writeControlledPoint pair).2

/-- A word measurement invokes no primitive. -/
theorem measureWord_noCalls {k : ℕ} (wires : Fin k → Fin n) :
    (Program.measureWord wires : Program b width n (P2.QWord k)).maxOperations true = 0 :=
  Nat.eq_zero_of_le_zero (actionBound_measureWord wires).2

/-- Label estimation after the action consists of ordinary gates, measurements, and classical computation. -/
theorem trialEstimateProgram_noCalls (b order width : ℕ) :
    (trialEstimateProgram b order width).maxOperations true = 0 :=
  Nat.eq_zero_of_le_zero (actionBound_trialEstimate b order width).2

private theorem actionBound_rawTrial (b order width : ℕ) (pair : RawPointPair width) :
    ActionBound 1 (rawTrialProgram b order width pair) := by
  unfold rawTrialProgram
  apply ((actionBound_prepareActor _ _ _).rewire _).before
  intro accepted
  cases accepted with
  | none => exact ActionBound.done _
  | some slot =>
    apply (actionBound_applyReversible _).before
    intro _
    apply ((actionBound_trialPoint _ _ _).rewire _).after
    intro _
    apply (actionBound_applyReversible _).before
    intro _
    exact ((actionBound_trialEstimate _ _ _).rewire _).before fun _ => ActionBound.done _

/-- A raw trial has at most one coherent-action call, and no other primitive calls. -/
theorem rawTrial_action_calls (b order width : ℕ) (pair : RawPointPair width) :
    G.Program.OnlyAction (rawTrialProgram b order width pair) ∧
      (rawTrialProgram b order width pair).maxOperations true ≤ 1 := actionBound_rawTrial _ _ _ _

private theorem actionBound_fusionStep (acc target : Fin n) (hne : acc ≠ target) :
    ActionBound 0 (P2.fusionStep acc target hne : Program b width n Bool) := by
  exact (ActionBound.gate _ _).before fun _ => ActionBound.measure _

private theorem actionBound_runPhaseTerm {order : ℕ} (J : ℕ) (coefficient : ℚ) (acc : Fin n)
    (attempts : List (Program b width n (Option (ZMod order)) × {wire : Fin n // acc ≠ wire}))
    (htrial : ∀ trial ∈ attempts, ActionBound 1 trial.1) (header running : ZMod order) :
    ActionBound attempts.length (runPhaseTerm J coefficient acc attempts header running) := by
  induction attempts generalizing header running with
  | nil => exact ActionBound.done _
  | cons trial attempts ih =>
    simp only [runPhaseTerm, List.foldr_cons, List.length_cons]
    rw [Nat.add_comm attempts.length 1]
    apply (htrial trial (List.mem_cons_self ..)).bind
    have hnext := ih (fun t ht => htrial t (List.mem_cons_of_mem _ ht))
    intro estimate
    cases estimate with
    | none => exact ActionBound.done _
    | some estimate =>
      dsimp only
      split
      · apply (actionBound_fusionStep _ _ _).before
        intro z
        split
        · exact hnext _ _
        · exact ActionBound.done _
      · exact hnext _ _

private theorem actionBound_foldr {γ δ τ : Type} (xs : List γ)
    (step : γ → (δ → Program b width n τ) → δ → Program b width n τ)
    (start : δ → Program b width n τ) (cap : ℕ)
    (hstart : ∀ d, ActionBound 0 (start d))
    (hstep : ∀ x ∈ xs, ∀ (next : δ → Program b width n τ) (k : ℕ),
      (∀ d, ActionBound k (next d)) → ∀ d, ActionBound (cap + k) (step x next d))
    (d : δ) : ActionBound (xs.length * cap) (xs.foldr step start d) := by
  induction xs generalizing d with
  | nil => simpa only [List.length_nil, Nat.zero_mul, List.foldr_nil] using hstart d
  | cons x xs ih =>
    have hb := hstep x (List.mem_cons_self ..) (xs.foldr step start) (xs.length * cap)
      (ih (fun x hx => hstep x (List.mem_cons_of_mem _ hx))) d
    simpa only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * cap) cap, List.foldr_cons]
      using hb

set_option backward.isDefEq.respectTransparency false in
private theorem actionBound_phaseRaw (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    ActionBound (terms.length * phaseTermCap J v) (phaseProgramRaw b order width J v terms) := by
  unfold phaseProgramRaw
  apply (ActionBound.gate _ _).before
  intro _
  dsimp only
  refine (actionBound_foldr (List.finRange terms.length) _ _ (phaseTermCap J v)
    (fun _ => ActionBound.done _) (fun i _ next k hnext header => ?_) 0).weaken (by simp)
  split
  · exact (hnext _).weaken (Nat.le_add_left _ _)
  · apply ActionBound.bind
    · refine ActionBound.weaken (actionBound_runPhaseTerm _ _ _ _ ?_ _ _) ?_
      · intro t ht
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        exact (actionBound_rawTrial _ _ _ _).rewire _
      · rw [List.length_map, List.length_finRange]
    · intro result
      cases result with
      | none => exact ActionBound.done _
      | some header' => exact hnext header'

/-- Every raw Phase program calls coherent action at most once per possible trial and invokes
no other primitive, including on branches for malformed point encodings. -/
theorem phaseProgramRaw_action_calls (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    G.Program.OnlyAction (phaseProgramRaw b order width J v terms) ∧
      (phaseProgramRaw b order width J v terms).maxOperations true ≤ terms.length * phaseTermCap J v :=
  actionBound_phaseRaw _ _ _ _ _ _

/-- The sum of the trial budgets is bounded by the public Phase trial cap. -/
theorem mul_phaseTermCap_le (J v m : ℕ) (hm : m ≤ J) : m * phaseTermCap J v ≤ phaseTrialCap J v := by
  calc
    _ ≤ J * phaseTermCap J v := Nat.mul_le_mul_right _ hm
    _ = _ := by unfold phaseTermCap phaseTrialCap; ring

end LevelledHE.Lib.GTransition

end
