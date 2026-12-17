module

public import LevelledHE.Defs.SE.LevelledKeys
public import LevelledHE.Defs.SE.LevelledLanes
public import LevelledHE.Defs.SE.SchemeCircuit

/-! Eval and Dec of `cons:se-levelled`, short-exponent write-up s9_levelled.tex at a7d4e8d8. -/

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits

/-- The `Γ+1` tables in the block for one outer layer, starting with the table that
supplies the encrypted inputs. -/
def EvalKey.layerTables (key : EvalKey) (p : SchemeParams) (i : ℕ) : List (List Pair) :=
  (key.transitions.drop (i * (p.Gamma + 1))).take (p.Gamma + 1)

/-- The source table for the encrypted inputs, followed by the inner tables in slot order. -/
def laneTables (p : SchemeParams) (N : ℕ) (tables : List (List Pair)) :
    TransitionPublic p.toTransitionParams × (ℕ → TransitionPublic p.toTransitionParams) :=
  let table := fun h =>
    (TransitionData.mk N (tables.getD h [])).toPublic p.toTransitionParams
  (table 0, fun h => table (h + 1))

/-- One Lane invocation given the table block for its layer. After deriving the inputs from
table zero, level one uses table one, through level `Γ` using table `Γ`. -/
noncomputable def laneFromTables (p : SchemeParams) (N : ℕ) (tables : List (List Pair))
    (ty : NodeType) (operands : List (List Pair)) : DrawComp Pair :=
  let (first, inner) := laneTables p N tables
  laneWithInputs p N inner (derivedInputs first) ty operands

/-- A lane of an outer gate at layer `i+1`. -/
noncomputable def lane (p : SchemeParams) (key : EvalKey) (i : ℕ) (ty : NodeType)
    (operands : List (List Pair)) : DrawComp Pair :=
  laneFromTables p key.N (key.layerTables p i) ty operands

section Levelization

variable {m : ℕ} (C : SchemeCircuit m)

/-- The output wire before adding identity nodes. -/
def outWire : Wire m C.size := C.outputs 0

/-- The operands of an original gate in their circuit order. -/
def gateOperands (g : Fin C.size) : List (Wire m C.size) :=
  let line := C.program.lines g
  (List.finRange (schemeSignature.Arity line.op)).map line.wires

/-- The wires in the output cone. Scan the topologically ordered gates backwards, adding
the operands of the gates already reached from the output. -/
def keptWires : Finset (Wire m C.size) :=
  (List.finRange C.size).reverse.foldl
    (fun kept g => if Wire.gate g ∈ kept then
      (gateOperands C g).foldl (fun wires w => insert w wires) kept else kept)
    {outWire C}

/-- The longest path from an input or constant to this wire, counted in gates.
The starting node has layer zero. Each NAND or identity on the path, including the end,
adds one. -/
def layerOf (w : Wire m C.size) : ℕ :=
  C.program.trace (depthInterpretation (fun
    | .const _ => 0
    | .nand | .ident => 1)) (fun _ => 0) w

/-- The depth of the original circuit, counting its constants in layer zero. -/
def schemeDepth : ℕ := layerOf C (outWire C)

/-- The highest layer of a surviving consumer of a wire, or zero when there is none. -/
def topConsumer (w : Wire m C.size) : ℕ :=
  let kept := keptWires C
  (List.finRange C.size).foldl (fun depth g =>
    if Wire.gate g ∈ kept ∧ w ∈ gateOperands C g then
      max depth (layerOf C (.gate g))
    else depth) 0

/-- The node `(w,k)` is an original wire at its layer or a node on its one identity chain.
The chain reaches one layer below the last consumer, or layer `L` for the output wire. -/
def isNode (L : ℕ) (w : Wire m C.size) (k : ℕ) : Bool :=
  let original := match w with
    | .input _ => true
    | .gate _ => decide (w ∈ keptWires C)
  k ≤ L && original &&
    (k = layerOf C w || (layerOf C w < k && k < topConsumer C w) ||
      (w = outWire C && layerOf C w < k))

/-- The operand wires of a positive-layer node, read one layer below it. -/
def operandWires (w : Wire m C.size) (k : ℕ) : List (Wire m C.size) :=
  match w with
  | .gate g => if layerOf C w = k then gateOperands C g else [w]
  | .input _ => [w]

/-- NAND nodes keep their gate type. Other positive-layer nodes are identities. -/
def nodeType (w : Wire m C.size) (k : ℕ) : NodeType :=
  match w with
  | .gate g =>
    match (C.program.lines g).op with
    | .nand => if k = layerOf C w then .nand else .ident
    | .ident | .const _ => .ident
  | .input _ => .ident

/-- Original wires in input and then gate order. -/
def wireList : List (Wire m C.size) :=
  (List.finRange m).map Wire.input ++ (List.finRange C.size).map Wire.gate

/-- `def:se-good`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
The value of an original wire, shared by every node on its identity chain. -/
def wireValue (μ : Fin m → Bool) (w : Wire m C.size) : Bool :=
  C.program.trace schemeInterpretation μ w

end Levelization

/-- Read the leading pair, using zero padding, and replace a bad pair by `(1,1)`. -/
def readInputPair (t N : ℕ) (word : List Bool) : Pair :=
  let c := pairOfWord t word
  if PairUnit N c then c else (1, 1)

/-- Layer zero consists of singleton input and constant bundles. -/
def initialBundles (p : SchemeParams) (N : ℕ) {m : ℕ} (C : SchemeCircuit m)
    (cs : List (List Bool)) (w : Wire m C.size) : List Pair :=
  match w with
  | .input i => [readInputPair p.t N (cs.getD i [])]
  | .gate g =>
    if w ∈ keptWires C then
      match (C.program.lines g).op with
      | .const b => [constantPair N b]
      | .nand | .ident => []
    else []

/-- The multiplicity of a positive-layer node, with `ν` only at the output node. -/
def laneCount (lam : ℕ) (p : SchemeParams) (L : ℕ) {m : ℕ} (C : SchemeCircuit m)
    (w : Wire m C.size) (k : ℕ) : ℕ :=
  if w = outWire C ∧ k = L then p.nu else LevelledHE.nuL lam L

/-- Independent Lane invocations for the positive-layer node `(w,i+1)`, with the
operands taken from layer `i`. -/
noncomputable def nodeBundle (lam : ℕ) (p : SchemeParams) (key : EvalKey) {m : ℕ}
    (C : SchemeCircuit m) (i : ℕ) (prev : Wire m C.size → List Pair)
    (w : Wire m C.size) : DrawComp (List Pair) :=
  (List.range (laneCount lam p key.L C w (i + 1))).mapM fun _ =>
    lane p key i (nodeType C w (i + 1)) ((operandWires C w (i + 1)).map prev)

/-- Draw the next layer's bundles with fresh coins at every node. -/
noncomputable def evalLayer (lam : ℕ) (p : SchemeParams) (key : EvalKey) {m : ℕ}
    (C : SchemeCircuit m) (i : ℕ) (prev : Wire m C.size → List Pair) :
    DrawComp (Wire m C.size → List Pair) := do
  let bundles ← (wireList C).mapM fun w =>
    if isNode C key.L w (i + 1) then nodeBundle lam p key C i prev w else pure []
  pure fun w => bundles.getD ((wireList C).idxOf w) []

/-- The history through a given layer, with the newest layer first. The head gives exactly
the operands passed to `evalLayer`. -/
noncomputable def evalHistory (lam : ℕ) (p : SchemeParams) (key : EvalKey) {m : ℕ}
    (C : SchemeCircuit m) (cs : List (List Bool)) :
    ℕ → DrawComp (List (Wire m C.size → List Pair))
  | 0 => pure [initialBundles p key.N C cs]
  | i + 1 => do
    let past ← evalHistory lam p key C cs i
    let next ← evalLayer lam p key C i (past.headD fun _ => [])
    pure (next :: past)

/-- Eval for the passing branch. Invalid keys and overly deep circuits give a full-width
zero word. At depth zero the singleton input or constant lane is repeated `ν` times. -/
noncomputable def levelledEvalAt (lam : ℕ) (p : SchemeParams) (evk : List Bool)
    (C : Σ m, SchemeCircuit m) (cs : List (List Bool)) : DrawComp (List Bool) :=
  let zero := List.replicate (8 * p.t * p.nu) false
  match readEvalKey p evk with
  | none => pure zero
  | some key =>
    if schemeDepth C.2 > key.L then pure zero
    else do
      let past ← evalHistory lam p key C.2 cs key.L
      let out := (past.headD fun _ => []) (outWire C.2)
      let lanes := if key.L = 0 then List.replicate p.nu (out.headD (1, 1)) else out
      pure (lanes.flatMap (pairWord p.t))

/-- Eval on the paper's NAND, identity and constant basis, including its clear branch. -/
noncomputable def levelledEval (lam : ℕ) (evk : List Bool) (C : Σ m, SchemeCircuit m)
    (cs : List (List Bool)) : DrawComp (List Bool) :=
  if paramsTestsPass lam then levelledEvalAt lam (params lam) evk C cs
  else pure [C.2.eval schemeInterpretation (fun i => (cs.getD i []).headD false) 0]

/-- Dec on the passing branch requires the exact evaluated length. Invalid lanes and ties
are counted as specified by `bitX` and `majorityBit`. -/
def levelledDecAt (p : SchemeParams) (sk word : List Bool) : Bool :=
  match readSecretKey p.toTransitionParams sk with
  | none => false
  | some (N, x) =>
    let width := 8 * p.t * p.nu
    if (word.take (width + 1)).length = width then
      LevelledHE.majorityBit ((readPairArray p.t p.nu word).map (bitX N x))
    else false

/-- Dec is a single algorithm for all depths, with the first-bit clear branch. -/
def levelledDec (lam : ℕ) (sk word : List Bool) : Bool :=
  if paramsTestsPass lam then levelledDecAt (params lam) sk word else word.headD false

/-- Correctness of the paper's unpadded words, over KeyGen, every fresh Enc and Eval. -/
noncomputable def levelledCorrectnessError (P : PrimeSampler) (lam L : ℕ)
    (C : Σ m, SchemeCircuit m) (μ : Fin C.1 → Bool) : Cslib.Crypto.Experiment := do
  let keys ← keyGen P lam L
  DrawComp.run do
    let cs ← (List.finRange C.1).mapM fun i => freshEnc lam keys.pk (μ i)
    let c ← levelledEval lam keys.evk C cs
    pure (levelledDec lam keys.sk c != C.2.eval schemeInterpretation μ 0)

/-- The quantitative all-arity bounds on the raw levelled construction. -/
def LevelledCorrectnessBounds (P : PrimeSampler) : Prop :=
  ∀ lam L (C : Σ m, SchemeCircuit m) (μ : Fin C.1 → Bool), schemeDepth C.2 ≤ L →
    let p := params lam
    let failure := (levelledCorrectnessError P lam L C μ).succProbability
    (p.t ∈ P.lengths →
      (failure : ℝ) ≤ P.dummyBound p.t + Real.exp (-81 * (p.v : ℝ) ^ 2)) ∧
    (¬ SetupTests lam → failure = 0) ∧
    (P.IsUniform → (failure : ℝ) ≤ (2 : ℝ) ^ (-10 * (p.v : ℝ) ^ 2))

end LevelledHE.SE

end
