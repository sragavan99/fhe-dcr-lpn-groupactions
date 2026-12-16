module

public import LevelledHE.Defs.G.TransitionCost

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open P2 Cslib Turing.MultiTapeTM

/-- A command and the number of observed bits it consumes. -/
abbrev CommandEvent := List Bool × ℕ

/-- The visited commands, the resulting value, and the unused suffix of the supplied history. -/
abbrev CommandTrace (α : Type) := List Bool → List CommandEvent × α × List Bool

namespace CommandTrace

variable {α β : Type}

def pure (a : α) : CommandTrace α := fun history => ([], a, history)

def bind (t : CommandTrace α) (next : α → CommandTrace β) : CommandTrace β := fun history =>
  let (events, a, rest) := t history
  let (later, b, suffix) := next a rest
  (events ++ later, b, suffix)

instance : Monad CommandTrace where
  pure := pure
  bind := bind

def emit (word : List Bool) : CommandTrace Unit :=
  fun history => ([(word, 0)], (), history)

def read (word : List Bool) : CommandTrace Bool :=
  fun history => ([(word, 1)], history.headD false, history.drop 1)

def gateWord (g : PaperGate) : List Bool := false :: false :: true :: encPaperGate g

def measureWord (i : ℕ) : List Bool := false :: true :: false :: encNat i

def actionWord (wires : List ℕ) : List Bool := true :: false :: false :: encList encNat wires

def outputWord (value : List Bool) : List Bool := false :: false :: false :: value

end CommandTrace

namespace ProgramTrace

variable {b width n m : ℕ} {α β : Type}

def primitiveWord {i r o : ℕ} (code : PrimitiveCode b width i r o) (wires : Fin i → ℕ) : List Bool :=
  match code with
  | .fourier => false :: true :: true :: encList encNat (List.ofFn wires)
  | .action => CommandTrace.actionWord (List.ofFn wires)
  | .rotated bits angle => true :: false :: true :: encProd encNat (encProd encNat encNat)
      (bits, angle.val, wires 0)

theorem primitiveWord_eq {i r o : ℕ} (code : PrimitiveCode b width i r o)
    (wires : Fin i ↪ Fin n) :
    primitiveWord code (Fin.val ∘ wires) = code.command wires := by
  cases code <;> rfl

/-- Follow one branch, using zero for missing observations. The query subsequently verifies the
length of the actual history prefix. -/
def branch (wires : Fin n → ℕ) : Program b width n α → CommandTrace α
  | .done a => pure a
  | .gate (.h i) valid next => do
    CommandTrace.emit (CommandTrace.gateWord (.h (wires ⟨i, valid⟩)))
    branch wires next
  | .gate (.t i) valid next => do
    CommandTrace.emit (CommandTrace.gateWord (.t (wires ⟨i, valid⟩)))
    branch wires next
  | .gate (.cnot i j) valid next => do
    CommandTrace.emit (CommandTrace.gateWord (.cnot (wires ⟨i, valid.1⟩) (wires ⟨j, valid.2.1⟩)))
    branch wires next
  | .measure i next => do
    let bit ← CommandTrace.read (CommandTrace.measureWord (wires i))
    branch wires (next bit)
  | .primitive (outcomes := o) code place next => fun history =>
    let word := primitiveWord code (wires ∘ place)
    let (events, out, rest) := branch wires (next (fun i => history[i.val]?.getD false)) (history.drop o)
    ((word, o) :: events, out, rest)

theorem branch_bind (wires : Fin n → ℕ) (p : Program b width n α)
    (next : α → Program b width n β) :
    branch wires (p.bind next) = (branch wires p).bind (fun a => branch wires (next a)) := by
  induction p with
  | done a => rfl
  | gate g valid p ih =>
    cases g <;> funext history <;> simp only [Program.bind, branch, ih, bind, CommandTrace.bind,
      CommandTrace.emit] <;> rfl
  | measure i p ih =>
    funext history
    simp only [Program.bind, branch, bind, CommandTrace.bind, CommandTrace.read, ih]
    rfl
  | primitive code place p ih =>
    funext history
    simp only [Program.bind, branch, CommandTrace.bind, ih]
    rfl

theorem branch_rewire (f : Fin m → ℕ) (wires : Fin n ↪ Fin m) (p : Program b width n α) :
    branch f (p.rewire wires) = branch (f ∘ wires) p := by
  induction p with
  | done a => rfl
  | gate g valid p ih =>
    cases g with
    | h i => simp only [Program.rewire, branch, Function.comp_apply, ih]
    | t i => simp only [Program.rewire, branch, Function.comp_apply, ih]
    | cnot i j =>
      obtain ⟨hi, hj, hd⟩ := valid
      simp only [Program.rewire, branch, Function.comp_apply, ih]
  | measure i p ih => simp only [Program.rewire, branch, Function.comp_apply, ih]
  | primitive code place p ih =>
    simp only [Program.rewire, branch, ih]
    rfl

/-- Select the indexed command when its strictly preceding measurements consumed exactly the
claimed number of observed bits. -/
def traceCommand (events : List CommandEvent) (out : List Bool) (step consumed : ℕ) :
    Option (List Bool) :=
  if ((events.take step).map Prod.snd).sum = consumed then
    if step = events.length then some (CommandTrace.outputWord out)
    else (events[step]?).map Prod.fst
  else none

private theorem traceCommand_zero (event : CommandEvent) (events : List CommandEvent) (out : List Bool)
    (count : ℕ) : traceCommand (event :: events) out 0 count =
      if count = 0 then some event.1 else none := by
  simp [traceCommand, eq_comm]

private theorem traceCommand_succ (event : CommandEvent) (events : List CommandEvent)
    (out : List Bool) (step consumed : ℕ) :
    traceCommand (event :: events) out (step + 1) consumed =
      if event.2 ≤ consumed then traceCommand events out step (consumed - event.2) else none := by
  unfold traceCommand
  simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.add_right_cancel_iff, List.getElem?_cons_succ]
  by_cases h : event.2 ≤ consumed
  · rw [ite_eq_left h]
    have he : (event.2 + ((List.take step events).map Prod.snd).sum = consumed) =
        (((List.take step events).map Prod.snd).sum = consumed - event.2) := propext (by omega)
    simp only [he]
  · have he : event.2 + ((List.take step events).map Prod.snd).sum ≠ consumed := by omega
    simp only [ite_eq_right h, ite_eq_right he]

theorem traceCommand_eq (p : Program b width n α) (encode : α → List Bool) (step : ℕ)
    (history : List Bool) :
    let trace := branch Fin.val p history
    traceCommand trace.1 (encode trace.2.1) step history.length = p.command encode step history := by
  induction p generalizing step history with
  | done a =>
    cases step <;> cases history <;>
      simp [branch, pure, CommandTrace.pure, traceCommand, CommandTrace.outputWord,
        Program.command, Program.atPrefix]
  | gate g valid p ih =>
    cases g <;> cases step
    all_goals
      simp only [branch, bind, CommandTrace.bind, CommandTrace.emit, List.cons_append, List.nil_append]
    all_goals
      first
      | rw [traceCommand_zero]
        cases history <;> simp [Program.command, Program.atPrefix, CommandTrace.gateWord]
      | rw [traceCommand_succ]
        simpa only [Program.command, Program.atPrefix, Nat.zero_le, ite_true, Nat.sub_zero] using ih _ _
  | measure i p ih =>
    cases step <;> simp only [branch, bind, CommandTrace.bind, CommandTrace.read, List.cons_append, List.nil_append]
    · rw [traceCommand_zero]
      cases history <;> simp [Program.command, Program.atPrefix, CommandTrace.measureWord]
    · rw [traceCommand_succ]
      cases history with
      | nil => simp [Program.command, Program.atPrefix]
      | cons first rest =>
        simpa [Program.command, Program.atPrefix] using ih first _ rest
  | @primitive i r o code place p ih =>
    cases step with
    | zero =>
      simp only [branch, traceCommand_zero, Program.command, Program.atPrefix]
      cases history <;> simp [primitiveWord_eq]
    | succ step =>
      simp only [branch, traceCommand_succ, Program.command, Program.atPrefix]
      split
      · rename_i h
        have he := ih (fun i => history[i.val]?.getD false) step (history.drop o)
        simpa only [List.length_drop, Program.command] using he
      · rfl

end ProgramTrace

end LevelledHE.Lib.GSetupAlt
end
