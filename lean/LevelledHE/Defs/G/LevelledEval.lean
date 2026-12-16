module

public import LevelledHE.Defs.G.EvalLane
public import LevelledHE.Defs.G.LevelledClassical
public import LevelledHE.Defs.P2.LevelledEval

/-! # Register allocation, node bundles and final output in `cons:g-levelled` -/

@[expose] public section

namespace LevelledHE.G

open Cslib.Circuits
open P2 (BooleanCircuit QWord fairWord blockWires)

/-- The controller record includes all selections and outcomes made at the node. The list
of lanes preserves the order in which they were constructed. -/
structure LevelledStage (p : Grid) where
  record : List Bool
  lanes : List (Lane p)
  deriving Inhabited

/-- Reserve the maximum number of selection bits, two independent words per vote. -/
def levelledSelectionBits (p : Params) (nodes : ℕ) : ℕ :=
  2 * p.c * Nat.log2 (p.nuIn nodes)

/-- Select the lane procedure for a node. A layer-zero node uses only its fresh ciphertext.
A NAND with repeated operands still uses two independent index lists. At a NAND or identity
node, Phase uses the gate coefficients `ψ_I` in dictionary order. -/
def levelledNodeLane (p : Params) (C : BooleanCircuit) {L width : ℕ} (order selectionBits : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (nodes : List (LevelledNode C)) (node : LevelledNode C)
    (ciphertexts : List (List Bool)) (prior : List (LevelledStage p.grid)) :
    P2.Program p.b width (evalLaneQubits p.grid width p.J p.v selectionBits) (Lane p.grid) :=
  if node.1 = 0 then
    let pair := P2.readLevelledInput (key.levels 0).1 (ciphertexts[node.2.toNat]?.getD [])
    evalInitialLaneProgramIn p.grid order width p.J p.v selectionBits pair
  else if h : node.1 - 1 < L then
    let bundle := fun operand =>
      (prior[P2.levelledNodeIndex C nodes operand]?.getD default).lanes
    let input := match P2.levelledOperandNodes C node with
      | [left, right] => EvalLaneInput.nand (bundle left) (bundle right)
      | _ => EvalLaneInput.identity (bundle (node.1 - 1, node.2))
    evalGateLaneProgramIn p.grid order width p.J p.v selectionBits (key.pairs ⟨node.1 - 1, h⟩) input
  else pure (zeroLane p.grid)

/-- Construct all node bundles in order, then select `ν` lanes with replacement from the
output bundle. Each node lane and each output selection uses its own fresh register block. -/
def levelledEvaluation (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (ciphertexts : List (List Bool)) :
    P2.Procedure p.b width (List (LevelledStage p.grid) × List (Lane p.grid)) :=
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let selectionBits := levelledSelectionBits p nodes.length
  let slotWidth := evalLaneQubits p.grid width p.J p.v selectionBits
  let stageQubits := (nodes.length * count) * slotWidth
  let indexBits := Nat.log2 count
  let outputQubits := p.nu * indexBits
  ⟨stageQubits + outputQubits, do
    let stages ← (List.finRange nodes.length).foldlM (fun prior u => do
      let node := nodes.get u
      let out ← P2.Program.recordOutcomes <| (List.finRange count).mapM fun i =>
        let slot := finProdFinEquiv (u, i)
        (levelledNodeLane p C order selectionBits key nodes node ciphertexts prior).rewire
          ((blockWires slot).trans (Fin.castAddEmb outputQubits))
      pure (prior ++ [⟨out.1, out.2⟩])) []
    let output := (stages[levelledOutputIndex C L]?.getD default).lanes
    let bundle := List.ofFn fun i : Fin count => output[i.val]?.getD (zeroLane p.grid)
    let delivered ← (List.finRange p.nu).mapM fun i => do
      let coins ← fairWord ((blockWires (size := indexBits) i).trans (Fin.natAddEmb stageQubits))
      let fit : Nat.log2 bundle.length = indexBits := by simp [bundle, indexBits]
      pure (evalSelectLane p.grid bundle (fun j => coins (Fin.cast fit j)))
    pure (stages, delivered)⟩

/-- The evaluated ciphertext has exactly this many bits, independent of depth and arity. -/
def levelledOutputWidth (p : Params) : ℕ := p.nu * laneWidth p.grid

/-- A malformed evaluation key, circuit, or arity or depth mismatch yields `ν` zero lanes. -/
def levelledEvalFallback (p : Params) : List Bool :=
  List.replicate (levelledOutputWidth p) false

/-- Eval on raw public data. In addition to the parsed key format, the description length
and point width must match the family's widths. Keys built from valid Setup descriptions
pass these format checks. Other words of the same overall length can fail the checks and
yield `ν` zero lanes (L60, reading 4). An operand of the wrong length is replaced by
`(x₀, x₀)` in the node procedure. -/
noncomputable def levelledEval (F : ActionFamily) (p : Params) (evk : List Bool)
    (C : Option BooleanCircuit) (ciphertexts : List (List Bool)) : EvalProcedure (List Bool) :=
  match readLevelledEvalKey p.b p.dictionaryList.length evk, C with
  | some key, some circuit =>
    if key.pp.length = F.descriptionBits p.b ∧ key.description.pointBits = F.pointBits p.b ∧
        circuit.depth ≤ key.depth ∧ circuit.1 = ciphertexts.length then
      let eval := levelledEvaluation p circuit key.description.order key.data ciphertexts
      EvalProcedure.ofRaw F p.b key.description.pointBits key.pp
        ⟨eval.qubits, (bundleWord ∘ Prod.snd) <$> eval.program⟩
    else EvalProcedure.done (levelledEvalFallback p)
  | _, _ => EvalProcedure.done (levelledEvalFallback p)

/-- Read exactly `ν` canonical lanes with the `b`-bit last secret, taking the majority with
ties going to zero. A wrong secret width, wrong ciphertext width or out-of-range weight
returns zero. Every Eval output is canonical (L60, reading 4). The algorithm depends on
the parameters, the last secret and the ciphertext. -/
def levelledDec (grid : Grid) (count : ℕ) (secret ciphertext : List Bool) : Bool :=
  if secret.length = grid.b then
    match decodeBundle grid count ciphertext with
    | some lanes => readLaneMajority (natOfBits secret) lanes
    | none => false
  else false

/-- `cons:g-levelled`, paper-v3 g_levelled.tex at 42f397fa. The parameter, key, and evaluator
definitions do not take the hardness exponent. Key generation samples its description and
the installed Eval schedule uses the description's `Coh` circuit with fresh tapes. -/
noncomputable def levelledScheme (F : ActionFamily) : QuantumLevelledScheme where
  keyGen lam L := levelledKeyGen F (params lam) L
  encrypt lam pk bit := levelledEnc F (params lam) pk bit
  decrypt lam secret ciphertext :=
    let p := params lam
    levelledDec p.grid p.nu secret ciphertext
  evaluate lam evk C ciphertexts := levelledEval F (params lam) evk C ciphertexts
  implementation _ := .ofCoh F

end LevelledHE.G
