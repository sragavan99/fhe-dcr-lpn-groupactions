module

public import LevelledHE.Lib.GRead.Marginal
public import LevelledHE.Lib.GInfra.Placement
public import LevelledHE.Lib.GInfra.Composition

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib.Quantum
open P2 (Density QWord OutsideWires)

variable {b width n m k : ℕ} {α β : Type}

theorem program_rewire_bind (p : P2.Program b width n α) (next : α → P2.Program b width n β)
    (wires : Fin n ↪ Fin m) :
    (p.bind next).rewire wires = (p.rewire wires).bind (fun a => (next a).rewire wires) := by
  induction p with
  | done => rfl
  | gate g valid p ih =>
    cases g with
    | h => simp only [P2.Program.bind, P2.Program.rewire, ih]
    | t => simp only [P2.Program.bind, P2.Program.rewire, ih]
    | cnot => obtain ⟨_, _, _⟩ := valid; simp only [P2.Program.bind, P2.Program.rewire, ih]
  | measure _ _ ih => simp only [P2.Program.bind, P2.Program.rewire, ih]
  | primitive _ _ _ ih => simp only [P2.Program.bind, P2.Program.rewire, ih]

theorem program_rewire_trans (p : P2.Program b width n α)
    (inner : Fin n ↪ Fin m) (outer : Fin m ↪ Fin k) :
    (p.rewire inner).rewire outer = p.rewire (inner.trans outer) := by
  induction p with
  | done => rfl
  | gate g valid p ih =>
    cases g with
    | h => simp only [P2.Program.rewire, ih]; rfl
    | t => simp only [P2.Program.rewire, ih]; rfl
    | cnot => obtain ⟨_, _, _⟩ := valid; simp only [P2.Program.rewire, ih]; rfl
  | measure _ _ ih => simp only [P2.Program.rewire, ih]; rfl
  | primitive code wires p ih =>
    simp only [P2.Program.rewire, ih]
    rfl

theorem fairWord_rewire {j : ℕ} (read : Fin j → Fin n) (wires : Fin n ↪ Fin m) :
    (P2.fairWord (κ := b) (width := width) read).rewire wires = P2.fairWord (wires ∘ read) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [P2.fairWord, Bind.bind, program_rewire_bind]
    have he :
        (P2.Program.fairBit (κ := b) (p := width) (read 0)).rewire wires =
          P2.Program.fairBit (wires (read 0)) := rfl
    simp only [he, ih, Function.comp_apply]
    rfl

private theorem forM_rewire {γ : Type} (l : List γ) (f : γ → P2.Program b width n Unit)
    (wires : Fin n ↪ Fin m) :
    (l.forM f).rewire wires = l.forM (fun x => (f x).rewire wires) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((f x).bind fun _ => l.forM f).rewire wires =
      ((f x).rewire wires).bind fun _ => l.forM (fun x => (f x).rewire wires)
    rw [program_rewire_bind, ih]

theorem quarterTurnMeasurement_rewire (theta : Fin 4) (i : Fin n) (wires : Fin n ↪ Fin m) :
    (quarterTurnMeasurement (b := b) (width := width) theta i).rewire wires =
      quarterTurnMeasurement theta (wires i) := by
  unfold quarterTurnMeasurement
  simp only [Bind.bind, program_rewire_bind, forM_rewire]
  rfl

/-- The ordered lane register selects the accumulator followed by the reserved coin wires. -/
def laneRegister {n coins : ℕ} (acc : Fin n) (coinWires : Fin coins ↪ Fin n)
    (disjoint : ∀ c, acc ≠ coinWires c) : Fin (1 + coins) ↪ Fin n where
  toFun := Fin.addCases (fun _ => acc) coinWires
  inj' := by
    intro x y
    cases x using Fin.addCases <;> cases y using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · intro _
      exact congrArg _ (Subsingleton.elim _ _)
    · exact fun h => (disjoint _ h).elim
    · exact fun h => (disjoint _ h.symm).elim
    · exact fun h => congrArg _ (coinWires.injective h)

theorem laneRegister_acc {n coins : ℕ} (acc : Fin n) (coinWires : Fin coins ↪ Fin n)
    (disjoint : ∀ c, acc ≠ coinWires c) : laneRegister acc coinWires disjoint 0 = acc := by
  change Fin.addCases (motive := fun _ => Fin n) (fun _ : Fin 1 => acc) coinWires
    (Fin.castAdd coins 0) = acc
  rw [Fin.addCases_left]

theorem laneRegister_coin {n coins : ℕ} (acc : Fin n) (coinWires : Fin coins ↪ Fin n)
    (disjoint : ∀ c, acc ≠ coinWires c) :
    (Fin.natAddEmb 1).trans (laneRegister acc coinWires disjoint) = coinWires := by
  apply Function.Embedding.ext
  intro i
  change Fin.addCases (fun _ : Fin 1 => acc) coinWires (Fin.natAdd 1 i) = coinWires i
  rw [Fin.addCases_right]

set_option backward.isDefEq.respectTransparency false in
theorem formLaneProgram_rewire (p : Grid) (order header : ℕ) (acc : Fin n)
    (coins : Fin (laneCoinQubits p) ↪ Fin n) (hd : ∀ c, acc ≠ coins c) :
    (formLaneProgram p order width header).rewire (laneRegister acc coins hd) =
      completeLane p order header acc coins := by
  unfold formLaneProgram completeLane
  simp only [Bind.bind, program_rewire_bind, program_rewire_trans]
  rw [Function.Embedding.trans_assoc (Fin.castAddEmb 2) (Fin.natAddEmb 1)
    (laneRegister acc coins hd), laneRegister_coin]
  congr 1
  funext result
  cases result with
  | none => rfl
  | some rows =>
    simp only [program_rewire_bind, fairWord_rewire, quarterTurnMeasurement_rewire]
    have hc : (laneRegister acc coins hd ∘
        ((Fin.natAddEmb (laneTablesQubits p.b p.primes)).trans (Fin.natAddEmb 1))) =
        (((Fin.natAddEmb (laneTablesQubits p.b p.primes)).trans coins) : Fin 2 → Fin n) := by
      exact congrArg DFunLike.coe (congrArg ((Fin.natAddEmb (laneTablesQubits p.b p.primes)).trans ·)
        (laneRegister_coin acc coins hd))
    congr 1
    · exact congrArg (P2.fairWord (κ := p.b) (width := width)) hc

/-- The lane result depends on the ordered lane register marginal. Records outside the
lane are irrelevant to this continuation's classical result. -/
theorem runJointFrom_completeLane_result (p : Grid) (D : GroupAction p.b)
    (s : FixedSchedule p.b D.pointBits) (header : D.Group) (acc : Fin n)
    (coins : Fin (laneCoinQubits p) ↪ Fin n) (hd : ∀ c, acc ≠ coins c)
    (ρ : Density (QWord n)) (history record : List Bool) :
    (G.Program.runJointFrom D.coherentGate s (completeLane p D.order header.val acc coins) ρ history record).map
        (fun x => x.2.2.1) =
      (G.Program.runJoint D .exact (formLaneProgram p D.order D.pointBits header.val)
        (placedMarginal (laneRegister acc coins hd) ρ)).map (fun x => x.2.2.1) := by
  have hzero : (formLaneProgram p D.order D.pointBits header.val).maxOperations true = 0 :=
    zero_primitives_completeLane _ _ _ _ _
  rw [← formLaneProgram_rewire p D.order header.val acc coins hd]
  have he := congrArg (fun law : PMF (List Bool × List Bool × Lane p ×
      Density (QWord (1 + laneCoinQubits p))) => law.map (fun x => x.2.2.1))
    (runJointFrom_rewire_marginal (laneRegister acc coins hd) D.coherentGate s _ hzero ρ history record)
  rw [PMF.map_comp] at he
  change (G.Program.runJointFrom D.coherentGate s _ ρ history record).map
    (fun x : List Bool × List Bool × Lane p × Density (QWord n) => x.2.2.1) = _ at he
  change _ = (G.Program.runJointFrom D.coherentGate .exact _ _ [] []).map _
  rw [he, runJointFrom_eq_of_zero_primitives D s .exact hzero]
  have hp := Lib.GInfra.runJointFrom_prefix D.coherentGate .exact
    (formLaneProgram p D.order D.pointBits header.val) (placedMarginal (laneRegister acc coins hd) ρ)
    [] [] history record
  simp only [List.append_nil] at hp
  rw [hp, PMF.map_comp]
  rfl

end LevelledHE.Lib.GRead

end
