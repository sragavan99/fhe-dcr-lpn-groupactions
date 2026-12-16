module

public import LevelledHE.Defs.G.LaneLaw
public import LevelledHE.Lib.GTransition.Operations

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GTransition
open P2 (RawPointPair Density QWord)

variable {b width n : ℕ} {α β : Type}

theorem maxOperations_bind_eq_zero {p : P2.Program b width n α} {next : α → P2.Program b width n β}
    (hp : p.maxOperations true = 0) (hn : ∀ a, (next a).maxOperations true = 0) :
    (p.bind next).maxOperations true = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [hp, Nat.zero_add] using maxOperations_bind_le true p next 0 (fun a => (hn a).le)

theorem onlyAction_of_zero_primitives {p : P2.Program b width n α} (h : p.maxOperations true = 0) :
    G.Program.OnlyAction p := by
  induction p with
  | done => trivial
  | gate _ _ _ ih => exact ih (by simpa [P2.Program.maxOperations] using h)
  | measure _ _ ih =>
    simp only [P2.Program.maxOperations, ite_true, Nat.zero_add, max_eq_zero] at h
    exact fun bit => match bit with
      | false => ih false h.1
      | true => ih true h.2
  | primitive _ _ _ _ => simp [P2.Program.maxOperations] at h

theorem supportedCalls_of_zero_primitives (D : G.GroupAction b)
    {p : P2.Program b D.pointBits n α} (h : p.maxOperations true = 0) (ρ : Density (QWord n)) :
    p.SupportedCalls D.toGroupAction ρ := by
  induction p generalizing ρ with
  | done => trivial
  | gate _ _ _ ih => exact ih (by simpa [P2.Program.maxOperations] using h) _
  | measure _ _ ih =>
    simp only [P2.Program.maxOperations, ite_true, Nat.zero_add, max_eq_zero] at h
    intro outcome _
    exact match outcome.1 with
      | false => ih false h.1 outcome.2
      | true => ih true h.2 outcome.2
  | primitive _ _ _ _ => simp [P2.Program.maxOperations] at h

theorem supportedCalls_bind (D : G.GroupAction b)
    {p : P2.Program b D.pointBits n α} {next : α → P2.Program b D.pointBits n β}
    {ρ : Density (QWord n)} (hp : p.SupportedCalls D.toGroupAction ρ)
    (hn : ∀ a state, (next a).SupportedCalls D.toGroupAction state) :
    (p.bind next).SupportedCalls D.toGroupAction ρ := by
  induction p generalizing ρ with
  | done a => exact hn a ρ
  | gate _ _ _ ih => exact ih hp
  | measure _ _ ih =>
    intro result hr
    exact ih result.1 (hp result hr)
  | primitive code wires next ih =>
    simp only [P2.Program.bind, P2.Program.SupportedCalls] at hp ⊢
    exact ⟨hp.1, fun result hr => ih result.1 (hp.2 result hr)⟩

theorem runJointFrom_eq_of_zero_primitives (D : G.GroupAction b)
    (s t : FixedSchedule b D.pointBits) {p : P2.Program b D.pointBits n α}
    (h : p.maxOperations true = 0) (ρ : Density (QWord n)) (history record : List Bool) :
    G.Program.runJointFrom D.coherentGate s p ρ history record =
      G.Program.runJointFrom D.coherentGate t p ρ history record := by
  induction p generalizing ρ history record with
  | done => rfl
  | gate _ _ _ ih => exact ih (by simpa [P2.Program.maxOperations] using h) _ _ _
  | measure _ _ ih =>
    simp only [P2.Program.maxOperations, ite_true, Nat.zero_add, max_eq_zero] at h
    simp only [G.Program.runJointFrom]
    congr 1
    funext outcome
    exact match outcome.1 with
      | false => ih false h.1 outcome.2 _ _
      | true => ih true h.2 outcome.2 _ _
  | primitive _ _ _ _ => simp [P2.Program.maxOperations] at h

theorem zero_primitives_fairWord {m : ℕ} (wires : Fin m → Fin n) :
    (P2.fairWord (κ := b) (width := width) wires).maxOperations true = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [P2.fairWord]
    apply maxOperations_bind_eq_zero (hp := (rfl : (P2.Program.fairBit (κ := b)
      (p := width) (wires 0)).maxOperations true = 0))
    intro head
    exact maxOperations_bind_eq_zero (ih _) (fun _ => rfl)

theorem zero_primitives_laneDraw (b width prime : ℕ) :
    (laneDrawProgram b width prime).maxOperations true = 0 := by
  unfold laneDrawProgram
  induction List.finRange (b ^ 2) with
  | nil => rfl
  | cons slot tail ih =>
    rw [List.foldr_cons]
    apply maxOperations_bind_eq_zero (zero_primitives_fairWord _)
    intro bits
    dsimp only
    split
    · rfl
    · exact ih

theorem zero_primitives_laneTable (b width prime : ℕ) :
    (laneTableProgram b width prime).maxOperations true = 0 := by
  unfold laneTableProgram
  induction List.finRange prime with
  | nil => rfl
  | cons row tail ih =>
    rw [List.foldr_cons]
    apply maxOperations_bind_eq_zero
    · rw [maxOperations_rewire]
      exact zero_primitives_laneDraw b width prime
    · intro result
      cases result with
      | none => rfl
      | some draw => exact maxOperations_bind_eq_zero ih (fun _ => rfl)

theorem zero_primitives_laneTables (b width : ℕ) (primes : List ℕ) :
    (laneTablesProgram b width primes).maxOperations true = 0 := by
  induction primes with
  | nil => rfl
  | cons prime rest ih =>
    rw [laneTablesProgram]
    apply maxOperations_bind_eq_zero
    · exact (maxOperations_rewire true _ _).trans (zero_primitives_laneTable b width prime)
    · intro result
      cases result with
      | none => rfl
      | some draws =>
        apply maxOperations_bind_eq_zero (hn := fun _ => rfl)
        exact (maxOperations_rewire true _ _).trans ih

private theorem zero_primitives_forM {γ : Type} (l : List γ) (f : γ → P2.Program b width n Unit)
    (h : ∀ x ∈ l, (f x).maxOperations true = 0) : (l.forM f).maxOperations true = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact maxOperations_bind_eq_zero (h x List.mem_cons_self)
      (fun _ => ih (fun a ha => h a (List.mem_cons_of_mem x ha)))

theorem zero_primitives_quarterTurn (theta : Fin 4) (wire : Fin n) :
    (quarterTurnMeasurement (b := b) (width := width) theta wire).maxOperations true = 0 := by
  unfold quarterTurnMeasurement
  exact maxOperations_bind_eq_zero (zero_primitives_forM _ _ (fun _ _ => rfl)) (fun _ => rfl)

theorem zero_primitives_completeLane (p : Grid) (order header : ℕ) (accumulator : Fin n)
    (coins : Fin (laneCoinQubits p) ↪ Fin n) :
    (completeLane (width := width) p order header accumulator coins).maxOperations true = 0 := by
  unfold completeLane
  apply maxOperations_bind_eq_zero
  · rw [maxOperations_rewire]
    exact zero_primitives_laneTables p.b width p.primes
  · intro result
    cases result with
    | none => rfl
    | some draws =>
      apply maxOperations_bind_eq_zero (zero_primitives_fairWord _)
      intro bits
      exact maxOperations_bind_eq_zero (zero_primitives_quarterTurn _ _) (fun _ => rfl)

theorem phaseLaneProgramRaw_action_calls (p : Grid) (order width J v : ℕ)
    (terms : List (RawPointPair width × ℚ)) :
    G.Program.OnlyAction (phaseLaneProgramRaw p order width J v terms) ∧
      (phaseLaneProgramRaw p order width J v terms).maxOperations true ≤
        terms.length * phaseTermCap J v := by
  unfold phaseLaneProgramRaw
  let ph := (phaseProgramRaw p.b order width J v terms).rewire (Fin.castAddEmb (laneCoinQubits p))
  have hph := phaseProgramRaw_action_calls p.b order width J v terms
  have hn (header : Option (ZMod order)) :
      (match header with
      | none => pure (zeroLane p)
      | some h =>
        completeLane p order h.val (Fin.castAddEmb (laneCoinQubits p) (phaseAccumulator p.b width J v terms.length))
          (Fin.natAddEmb (phaseQubits p.b width J v terms.length)) :
          P2.Program p.b width (phaseLaneQubits p width J v terms.length) (Lane p)).maxOperations true = 0 := by
    cases header with
    | none => rfl
    | some h => exact zero_primitives_completeLane _ _ _ _ _
  constructor
  · exact onlyAction_bind ph _ (onlyAction_rewire _ _ hph.1)
      (fun a => onlyAction_of_zero_primitives (hn a))
  · exact (maxOperations_bind_le true ph _ 0 (fun a => (hn a).le)).trans (by
      change ph.maxOperations true + 0 ≤ _
      dsimp only [ph]
      rw [Nat.add_zero, maxOperations_rewire]
      exact hph.2)

end LevelledHE.Lib.GRead

end
