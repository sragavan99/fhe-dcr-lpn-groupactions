module

public import LevelledHE.Defs.G.EvalLane
public import LevelledHE.Lib.GSetupAlt.PhaseOperations

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open G P2 Lib.GTransition
open Lib.GSetupAlt (phaseOperations phaseOperations_bound)

private abbrev OpsAtMost {b width n : ℕ} {α : Type} (cap : ℕ) (program : Program b width n α) :=
  program.maxOperations false ≤ cap

private theorem ops_pure {b width n : ℕ} {α : Type} (a : α) :
    OpsAtMost 0 (pure a : Program b width n α) := le_rfl

private theorem ops_bind {b width n k l : ℕ} {α β : Type} {p : Program b width n α}
    {f : α → Program b width n β} (hp : OpsAtMost k p) (hf : ∀ a, OpsAtMost l (f a)) :
    OpsAtMost (k + l) (p >>= f) :=
  (maxOperations_bind_le false p f l hf).trans (Nat.add_le_add_right hp l)

private theorem ops_map {b width n k : ℕ} {α β : Type} {p : Program b width n α}
    (hp : OpsAtMost k p) (f : α → β) : OpsAtMost k (f <$> p) :=
  ops_bind hp (l := 0) (fun a => ops_pure (f a))

private theorem ops_rewire {b width n m k : ℕ} {α : Type} {p : Program b width n α}
    (hp : OpsAtMost k p) (wires : Fin n ↪ Fin m) : OpsAtMost k (p.rewire wires) :=
  (maxOperations_rewire false p wires).le.trans hp

/-- Drawing each fair bit costs its Hadamard and its measurement. -/
theorem fairWord_operations {b width n k : ℕ} (wires : Fin k → Fin n) :
    (fairWord (κ := b) (width := width) wires).maxOperations false ≤ 2 * k := by
  induction k with
  | zero => exact ops_pure _
  | succ k ih =>
    have hbit : OpsAtMost 2 (Program.fairBit (κ := b) (p := width) (wires 0)) := le_rfl
    have h := ops_bind hbit (fun x => ops_bind (l := 0) (ih fun i => wires i.succ)
      fun xs => ops_pure (Fin.cons (α := fun _ => Bool) x xs))
    simpa only [fairWord, Nat.add_zero, Nat.zero_add, Nat.mul_succ, Nat.add_comm] using h

private theorem laneDraw_operations (b width prime : ℕ) :
    OpsAtMost (2 * laneDrawQubits b prime) (laneDrawProgram b width prime) := by
  let cap := 2 * Nat.clog 2 prime
  let slots := List.finRange (b ^ 2)
  unfold laneDrawProgram
  change OpsAtMost _ (slots.foldr _ _)
  suffices h : OpsAtMost (slots.length * cap) (slots.foldr
      (fun slot later => do
        let bits ← fairWord (blockWires (size := Nat.clog 2 prime) slot)
        if wordNat bits < prime then pure (some (wordNat bits)) else later)
      (pure none : Program b width (b ^ 2 * Nat.clog 2 prime) (Option ℕ))) by
    refine h.trans_eq ?_
    simp only [slots, List.length_finRange, cap, laneDrawQubits]
    ring
  induction slots with
  | nil => simpa only [List.foldr_nil, List.length_nil, Nat.zero_mul] using
      (ops_pure (b := b) (width := width) _)
  | cons i rest ih =>
    rw [List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply ops_bind (fairWord_operations _)
    intro bits
    split
    · exact (ops_pure _).trans (Nat.zero_le _)
    · exact ih

private theorem laneTable_operations (b width prime : ℕ) :
    OpsAtMost (2 * (prime * laneDrawQubits b prime)) (laneTableProgram b width prime) := by
  let rows := List.finRange prime
  unfold laneTableProgram
  change OpsAtMost _ (rows.foldr _ _)
  suffices h : OpsAtMost (rows.length * (2 * laneDrawQubits b prime)) (rows.foldr
      (fun row later => do
        match ← (laneDrawProgram b width prime).rewire (blockWires row) with
        | none => pure none
        | some draw => Option.map (draw :: ·) <$> later)
      (pure (some []) : Program b width (prime * laneDrawQubits b prime) (Option (List ℕ)))) by
    refine h.trans_eq ?_
    simp only [rows, List.length_finRange]
    ring
  induction rows with
  | nil => simpa only [List.foldr_nil, List.length_nil, Nat.zero_mul] using
      (ops_pure (b := b) (width := width) _)
  | cons i rest ih =>
    rw [List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply ops_bind (ops_rewire (laneDraw_operations b width prime) _)
    intro a
    cases a with
    | none => exact (ops_pure _).trans (Nat.zero_le _)
    | some draw => exact ops_map ih (Option.map (draw :: ·))

private theorem laneTables_operations (b width : ℕ) (primes : List ℕ) :
    OpsAtMost (2 * laneTablesQubits b primes) (laneTablesProgram b width primes) := by
  induction primes with
  | nil => exact ops_pure _
  | cons prime rest ih =>
    change OpsAtMost (2 * (prime * laneDrawQubits b prime + laneTablesQubits b rest)) _
    rw [Nat.mul_add, laneTablesProgram]
    apply ops_bind (ops_rewire (laneTable_operations b width prime) _)
    intro a
    cases a with
    | none => exact (ops_pure _).trans (Nat.zero_le _)
    | some draws => exact ops_map (ops_rewire ih _) (Option.map (draws :: ·))

private theorem t_sequence_operations {b width n : ℕ} (wire : Fin n) (xs : List ℕ) :
    OpsAtMost xs.length (xs.forM fun _ =>
      Program.applyGate (.t wire) wire.isLt : Program b width n Unit) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    rw [List.length_cons, Nat.add_comm]
    exact ops_bind (show OpsAtMost 1 (Program.applyGate (.t wire) wire.isLt) from le_rfl) fun _ => ih

private theorem quarterTurn_operations {b width n : ℕ} (theta : Fin 4) (wire : Fin n) :
    OpsAtMost 9 (quarterTurnMeasurement (b := b) (width := width) theta wire) := by
  unfold quarterTurnMeasurement
  refine (ops_bind (t_sequence_operations wire _) fun _ =>
    ops_bind (show OpsAtMost 1 (Program.applyGate (.h wire) wire.isLt) from le_rfl) fun _ =>
      show OpsAtMost 1 (Program.measureBit wire) from le_rfl).trans ?_
  simp only [List.length_range]
  have ht := Nat.mod_lt (6 * theta.val) (by decide : 0 < 8)
  omega

/-- The table draws and angle consume at most two operations per coin wire. The measurement
of the retained phase costs at most nine further operations. -/
def laneOperations (p : Grid) : ℕ := 2 * laneCoinQubits p + 9

theorem completeLane_operations (p : Grid) {width n : ℕ} (order header : ℕ) (acc : Fin n)
    (coins : Fin (laneCoinQubits p) ↪ Fin n) :
    (completeLane p (width := width) order header acc coins).maxOperations false ≤ laneOperations p := by
  unfold completeLane laneOperations laneCoinQubits
  rw [Nat.mul_add, Nat.add_assoc]
  apply ops_bind (ops_rewire (laneTables_operations p.b width p.primes) _)
  intro a
  cases a with
  | none => exact (ops_pure _).trans (Nat.zero_le _)
  | some rows =>
    apply ops_bind (fairWord_operations _)
    intro bits
    exact ops_bind (l := 0) (quarterTurn_operations _ _) fun outcome => ops_pure _

theorem formLane_operations (p : Grid) (order width header : ℕ) :
    (formLaneProgram p order width header).maxOperations false ≤ laneOperations p :=
  completeLane_operations p order header _ _

theorem phaseLane_operations (p : Grid) (order width J v : ℕ)
    (terms : List (RawPointPair width × ℚ)) :
    (phaseLaneProgramRaw p order width J v terms).maxOperations false ≤
      phaseOperations p.b width J v terms.length + laneOperations p := by
  unfold phaseLaneProgramRaw
  apply ops_bind (ops_rewire (phaseOperations_bound p.b order width J v terms) _)
  intro header
  cases header with
  | none => exact (ops_pure _).trans (Nat.zero_le _)
  | some h => exact completeLane_operations p order h.val _ _

theorem initialLane_operations (p : Grid) (order width J v capacity : ℕ) (pair : RawPointPair width) :
    (evalInitialLaneProgramIn p order width J v capacity pair).maxOperations false ≤
      phaseOperations p.b width J v 1 + laneOperations p :=
  ops_rewire (phaseLane_operations p order width J v [(pair, 1 / 2)]) _

theorem gateLane_operations (p : Grid) (order width J v capacity : ℕ)
    (pairs : PairTable p (QWord width)) (input : EvalLaneInput p) :
    (evalGateLaneProgramIn p order width J v capacity pairs input).maxOperations false ≤
      2 * capacity + (phaseOperations p.b width J v p.dictionaryList.length + laneOperations p) := by
  unfold evalGateLaneProgramIn
  split
  · rename_i h
    refine (ops_bind (fairWord_operations _) (l := phaseOperations p.b width J v p.dictionaryList.length +
      laneOperations p) ?_).trans ?_
    · intro coins
      exact ops_rewire (by simpa only [List.length_ofFn] using
        phaseLane_operations p order width J v (List.ofFn fun j => (pairs j, input.coefficients coins j))) _
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  · exact (ops_pure _).trans (Nat.zero_le _)

end LevelledHE.Lib.GReadAlt

end
