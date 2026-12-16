module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Defs.G.Transition

/-! # The finite controller description and cost of Phase -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Encoding P2
open Turing.MultiTapeTM (ComputableInTimeAndSpace encRat encUnary)

/-- The classical data supplied to Phase. A term contains a point-pair word followed by a
rational coefficient. -/
structure PhaseInput where
  b : ℕ
  order : ℕ
  width : ℕ
  J : ℕ
  v : ℕ
  terms : List (List Bool × ℚ)

/-- The controller input stores register widths, the group order, the two public parameters,
and the term list. -/
def PhaseInput.enc : PhaseInput ↪ List Bool :=
  (⟨fun x => (x.b, x.order, x.width, x.J, x.v, x.terms), by
    intro x y h
    cases x
    cases y
    simpa using h⟩ : PhaseInput ↪ ℕ × ℕ × ℕ × ℕ × ℕ × List (List Bool × ℚ)).trans
    (encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encNat
      (encList (encProd encBits encRat)))))))

/-- Serialize the raw point registers and their coefficients for the controller. -/
def PhaseInput.ofRaw (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) : PhaseInput :=
  ⟨b, order, width, J, v, terms.map fun (pair, coefficient) => (rawPointPairWord pair, coefficient)⟩

/-- Interpret the term words at their advertised widths. A word of the wrong length exhausts
the procedure immediately. -/
def PhaseInput.procedure (input : PhaseInput) : Procedure input.b input.width (Option (ZMod input.order)) :=
  match input.terms.mapM (fun (word, coefficient) =>
      (fun pair => (pair, coefficient)) <$> decodePointPair input.width word) with
  | none => ⟨0, .done none⟩
  | some terms => ⟨_, phaseProgramRaw input.b input.order input.width input.J input.v terms⟩

/-- The command queried by operation index and by the controller's previous measurement
outcomes, in the same order used by the shared procedure model. -/
def PhaseInput.command (query : PhaseInput × ℕ × List Bool) : Option (List Bool) :=
  query.1.procedure.program.command (fun output => (encOption encNat) (output.map ZMod.val))
    query.2.1 query.2.2

/-- The argument of one polynomial in the quantities named in the paper's Phase cost. The
total coefficient length can equivalently be bounded by `J` times the largest such length. -/
def PhaseInput.workParameter (input : PhaseInput) : ℕ :=
  input.b + input.J + input.v + (input.terms.map fun term => (encRat term.2).length).sum

/-- Procedure-level time, qubits and operations for Phase (L25). A uniform controller machine describes
each command including the final header. The budget charges the fresh registers, all ordinary
operations and the per-call generation and expansion of `Coh` and its fresh tape qubits. -/
def PhaseWorkBound (F : ActionFamily) : Prop :=
  ∃ (bound : Polynomial ℕ) (buildTime buildSpace : PhaseInput → ℕ)
    (commandTime commandSpace : PhaseInput × ℕ × List Bool → ℕ)
    (cohTime cohSpace : List Bool × List Bool → ℕ),
    ComputableInTimeAndSpace (fun input : PhaseInput => input.procedure.qubits)
      PhaseInput.enc encUnary buildTime buildSpace ∧
    ComputableInTimeAndSpace PhaseInput.command
      (encProd PhaseInput.enc (encProd encNat encBits)) (encOption encBits) commandTime commandSpace ∧
    ComputableInTimeAndSpace F.coh encCohInput ReversibleCircuit.enc cohTime cohSpace ∧
    ∀ (b : ℕ) (D : GroupAction b) (J v : ℕ) (terms : List (RawPointPair D.pointBits × ℚ)),
      F.ValidDescription D → terms.length ≤ J → 1 ≤ J →
      let input := PhaseInput.ofRaw b D.order D.pointBits J v terms
      let prog := phaseProgramRaw b D.order D.pointBits J v terms
      let qubits := phaseQubits b D.pointBits J v terms.length
      let steps := prog.maxOperations false
      input.procedure.qubits = qubits ∧
      ∃ (commandBound actionBound : ℕ),
        (∀ step history, step ≤ steps → history.length ≤ step →
          commandTime (input, step, history) ≤ commandBound ∧
          PhaseInput.command (input, step, history) =
            prog.command (fun output => (encOption encNat) (output.map ZMod.val)) step history) ∧
        (∀ tape : List Bool, tape.length = F.tapeBits b →
          let circuit := F.coh (D.pp, tape)
          cohTime (D.pp, tape) + 3 * (F.tapeBits b) + circuit.workBits +
            (circuit.gates.flatMap ReversibleGate.expand).length ≤ actionBound) ∧
        buildTime input + qubits + steps + (steps + 1) * commandBound +
          phaseTrialCap J v * actionBound ≤ bound.eval input.workParameter

end LevelledHE.G
