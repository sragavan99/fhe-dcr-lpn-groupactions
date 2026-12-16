module

public import LevelledHE.Defs.G.ClosedCircuit
public import LevelledHE.Defs.G.ClosedKeys
public import LevelledHE.Defs.G.EvalLane
public import LevelledHE.Defs.G.Scheme
public import LevelledHE.Defs.P2.LevelledEval

/-! # Evaluation of the closed scheme -/

@[expose] public section

namespace LevelledHE.G

/-- The fallback for an invalid operand is a fresh pair `(x, y)` from the evaluation key. -/
def closedEvalInput (p : Params) {count width : ℕ} (key : ClosedEvalKey count width)
    (word : List Bool) : ClosedCiphertext p.grid width :=
  (decodeClosedCiphertext p.grid p.nu width word).getD (.fresh key.points)

/-- Whether the evaluator needs an initial conversion for this operand. -/
def ClosedCiphertext.isFresh {grid : Grid} {width : ℕ} : ClosedCiphertext grid width → Bool
  | .fresh _ => true
  | .evaluated _ => false

/-- The lane count for a gate is determined before the procedure starts. The appended
identity is last and delivers `ν` lanes. -/
def closedLaneCount (p : Params) {stages : ℕ} (u : Fin stages) : ℕ :=
  if u.val + 1 = stages then p.nu else p.nuIn stages

/-- Every lane index fits the slot count whether its bundle was supplied, computed or final. -/
def closedLaneCapacity (p : Params) (stages : ℕ) : ℕ := max p.nu (p.nuIn stages)

/-- Two independent lists of votes at most, using the maximum operand index width. -/
def closedSelectionCapacity (p : Params) (stages : ℕ) : ℕ :=
  2 * p.c * Nat.log2 (closedLaneCapacity p stages)

/-- The controller outcomes and the bundle of a completed gate. Implementation outcomes
are present in the full procedure record. -/
structure ClosedStage (grid : Grid) where
  record : List Bool
  lanes : List (Lane grid)
  deriving Inhabited

/-- A gate operand is the preceding bundle on its wire, or the delivered bundle of an
evaluated input if that wire has no initial gate. -/
def closedOperandBundle {grid : Grid} {width : ℕ} (input : ℕ → ClosedCiphertext grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage grid)) (wire : ℕ) : List (Lane grid) :=
  match prior[gates.findIdx fun gate => gate.wire == wire]? with
  | some stage => stage.lanes
  | none =>
    match input wire with
    | .evaluated bundle => bundle
    | .fresh _ => []

/-- An initial lane runs Phase on its fresh pair `(w, w')` with coefficient `1/2`.
NAND and identity lanes run Phase on the closed key's dictionary pairs with the
gate coefficients `ψ_I`. The identity uses `𝔩'_j = 𝔩_j` and `F(β, β') = β`. -/
def closedGateLane (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (gate : ClosedGate) :
    P2.Program p.b width (evalLaneQubits p.grid width p.J p.v (closedSelectionCapacity p gates.length))
      (Lane p.grid) :=
  let capacity := closedSelectionCapacity p gates.length
  let bundle := closedOperandBundle input gates prior
  match gate with
  | .initial i =>
    match input i with
    | .fresh pair => evalInitialLaneProgramIn p.grid order width p.J p.v capacity pair
    | .evaluated _ => pure (zeroLane p.grid)
  | .nand _ left right =>
    evalGateLaneProgramIn p.grid order width p.J p.v capacity key.pairs
      (.nand (bundle left) (bundle right))
  | .identity _ operand =>
    evalGateLaneProgramIn p.grid order width p.J p.v capacity key.pairs (.identity (bundle operand))

/-- Execute the output cone in its topological order. Every lane has its own fresh block
of qubits. The returned stage records make the conditional histories of the paper explicit. -/
def closedStages (p : Params) (order width : ℕ) (C : P2.BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    P2.Procedure p.b width (List (ClosedStage p.grid)) :=
  let input := fun i => closedEvalInput p key (ciphertexts[i]?.getD [])
  let gates := closedGates C fun i => (input i.val).isFresh
  let capacity := closedLaneCapacity p gates.length
  let selection := closedSelectionCapacity p gates.length
  let laneQubits := evalLaneQubits p.grid width p.J p.v selection
  ⟨gates.length * capacity * laneQubits,
    (List.finRange gates.length).foldlM (init := []) fun prior u => do
      let lane := closedGateLane p order width key input gates prior (gates.get u)
      let count := closedLaneCount p u
      let fits : count ≤ capacity := by
        unfold count closedLaneCount capacity closedLaneCapacity
        split
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _
      let (record, bundle) ← P2.Program.recordOutcomes <|
        (List.finRange count).mapM fun i =>
          lane.rewire (P2.blockWires (finProdFinEquiv (u, Fin.castLE fits i)))
      pure (prior ++ [⟨record, bundle⟩])⟩

/-- Deliver the tag and the appended identity's bundle. The empty stage list is totalized
with the ordinary evaluated fallback. -/
def closedDelivered (p : Params) (stages : List (ClosedStage p.grid)) : List Bool :=
  stages.getLast?.elim (closedEvalFallback p) (fun stage => closedBundleWord stage.lanes)

/-- The raw Eval builder checks the key format, including the family's fixed description
and point widths, and the circuit arity. Failure returns a tagged zero bundle of the
prescribed width. On the ordinary branch it uses the same stage procedure as the trace
of the correctness statement. The point-format tests inspect only widths. -/
noncomputable def closedEval (F : ActionFamily) (p : Params) (evk : List Bool)
    (C : Option P2.BooleanCircuit) (ciphertexts : List (List Bool)) : EvalProcedure (List Bool) :=
  let fallback := EvalProcedure.done (closedEvalFallback p)
  match readClosedKey F p.b evk, C with
  | some (pp, desc, word), some circuit =>
    if pp.length = F.descriptionBits p.b ∧ desc.pointBits = F.pointBits p.b ∧
        circuit.1 = ciphertexts.length then
      match decodeClosedEvalFields p.dictionaryList.length desc.pointBits word with
      | none => fallback
      | some key =>
        let stages := closedStages p desc.order desc.pointBits circuit key ciphertexts
        EvalProcedure.ofRaw F p.b desc.pointBits pp ⟨stages.qubits, closedDelivered p <$> stages.program⟩
    else fallback
  | _, _ => fallback

/-- `cons:g-closed`, paper-v3 g_cycle.tex at 42f397fa. KeyGen samples the action description
itself. Eval uses fresh Coh tapes, independently of the tape saved for the classical algorithms. -/
noncomputable def closedScheme (F : ActionFamily) : QuantumFHEScheme where
  keyGen lam _ := closedKeyGen F (params lam)
  encrypt lam := closedEnc F (params lam)
  decrypt lam := closedDec F (params lam)
  evaluate lam := closedEval F (params lam)
  implementation _ := EvalSchedule.ofCoh F

end LevelledHE.G
