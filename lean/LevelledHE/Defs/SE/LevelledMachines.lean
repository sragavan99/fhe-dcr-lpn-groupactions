module

public import LevelledHE.Defs.SE.LevelledScheme
public import LevelledHE.Defs.SE.ParamMachines

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- The machine's framing of the three key words, each retaining its paper encoding. -/
enc_structure encLevelledKeys : LevelledKeys where
  pk : encBits,
  evk : encBits,
  sk : encBits

/-- The input of Enc on a machine, with unary `λ`. -/
abbrev encLevelledEncInput : ℕ × List Bool × Bool ↪ List Bool := encKeyedInput encBool

/-- The input of Dec, whose final word is undelimited. -/
abbrev encLevelledDecInput : ℕ × List Bool × List Bool ↪ List Bool := encKeyedInput encBits

/-- The input of Eval, with unary `λ`, a paper evaluation key, the circuit, and framed words. -/
abbrev encLevelledEvalInput :
    ℕ × List Bool × (Σ m, SchemeCircuit m) × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encSchemeCircuit (encList encBits)))

/-- The keys in the per-parameter clock of Enc are generated keys. -/
def LevelledEncSupported (P : PrimeSampler) (L : ℕ) : Set (ℕ × List Bool × Bool) :=
  {a | ∃ keys ∈ (ProbComp.eval (keyGen P a.1 L)).support, keys.pk = a.2.1}

/-- The per-parameter clock of Dec covers any ciphertext word with a generated secret key. -/
def LevelledDecSupported (P : PrimeSampler) (L : ℕ) : Set (ℕ × List Bool × List Bool) :=
  {a | ∃ keys ∈ (ProbComp.eval (keyGen P a.1 L)).support, keys.sk = a.2.1}

/-- The Eval machine clock in the paper's quantities uses fresh-format operand words
on the L17 domain, including inputs with missing words. The prefix equality also describes
the algorithm on all words. -/
def LevelledEvalSupported (P : PrimeSampler) (L : ℕ) :
    Set (ℕ × List Bool × (Σ m, SchemeCircuit m) × List (List Bool)) :=
  {a | ∃ keys ∈ (ProbComp.eval (keyGen P a.1 L)).support,
    keys.evk = a.2.1 ∧ a.2.2.2.length ≤ a.2.2.1.1 ∧
      ∀ c ∈ a.2.2.2, c.length ≤ 8 * (params a.1).t}

/-- The clocks of `lem:se-efficiency` for one polynomial. D5 and L14′ use polynomial
machine bounds in the paper's quantities to account for simulation overhead.
L17 and L32 give the fresh-format Eval clock and the unrestricted prefix equality.
On a parsed ordinary key, Eval also has a clock in the full encoded input length. -/
def LevelledEfficiencyBounds (P : PrimeSampler) (p : Polynomial ℕ) : Prop :=
  ParamTableTimed p ∧
  LevelledHE.TimedOn encKeyGenInput encLevelledKeys
    (fun a => keyGen P a.1 a.2)
    (fun _ : Unit => Set.univ) (fun _ a => p.eval ((a.2 + 1) * (a.1 + 1))) ∧
  (∀ lam L : ℕ, ∀ keys ∈ (ProbComp.eval (keyGen P lam L)).support,
    keys.evk.length ≤ (L + 1) * p.eval lam) ∧
  LevelledHE.TimedOn encLevelledEncInput encBits
    (fun a => DrawComp.run (freshEnc a.1 a.2.1 a.2.2))
    (LevelledEncSupported P) (fun _ a => p.eval a.1) ∧
  LevelledHE.DetTimedOn encLevelledDecInput encBool
    (fun a => levelledDec a.1 a.2.1 a.2.2)
    (LevelledDecSupported P) (fun _ a => p.eval a.1) ∧
  LevelledHE.TimedOn encLevelledEvalInput encBits
    (fun a => DrawComp.run (levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2))
    (LevelledEvalSupported P)
    (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) ∧
  LevelledHE.TimedOn encLevelledEvalInput encBits
    (fun a => DrawComp.run (levelledEval a.1 a.2.1 a.2.2.1 a.2.2.2))
    (fun _ : Unit => {a | ∃ key, readEvalKey (params a.1) a.2.1 = some key})
    (fun _ a => p.eval (encLevelledEvalInput a).length) ∧
  ∀ lam evk C cs,
    levelledEval lam evk C cs = levelledEval lam evk C
      (cs.map (List.take (levelledPrefixWidth lam)))

/-- Binary encoding of the two natural representatives in a pair. -/
abbrev encSEPair : Pair ↪ List Bool := encProd encNat encNat

/-- The two operand bundles, or one for an identity gate, as framed lists of pairs. -/
abbrev encPairLists : List (List Pair) ↪ List Bool := encList (encList encSEPair)

/-- The data read by a single lane after access to the evaluation key's layer. -/
structure LaneInput where
  lam : ℕ
  N : ℕ
  tables : List (List Pair)
  nand : Bool
  operands : List (List Pair)

/-- A machine input for the local Lane invocation. -/
enc_structure encSELaneInput : LaneInput where
  lam : encUnary,
  N : encNat,
  tables : encPairLists,
  nand : encBool,
  operands : encPairLists

/-- The local Lane program, with exactly the tables and operands of the selected layer. -/
noncomputable def laneComputation (a : LaneInput) : ProbComp Pair :=
  DrawComp.run (laneFromTables (params a.lam) a.N a.tables
    (if a.nand then .nand else .ident) a.operands)

/-- Lane on every ordinary evaluation key, with the operand counts and widths produced
by the levelled evaluator. The rows can come from any parsed ordinary key. -/
def LaneSupported (L : ℕ) : Set LaneInput :=
  {a | SetupTests a.lam ∧
    (∃ word key i, readEvalKey (params a.lam) word = some key ∧
      key.L = L ∧ i < L ∧ a.N = key.N ∧ a.tables = key.layerTables (params a.lam) i) ∧
    a.operands.length = (if a.nand then 2 else 1) ∧
    ∀ B ∈ a.operands, (B.length = 1 ∨ B.length = LevelledHE.nuL a.lam L) ∧
      ∀ c ∈ B, PairInRange a.N c}

/-- The local table block also covers Closed Eval by repeating one self-transition for the
derived inputs and every slot level. Each operand can have a different power-of-two lane count. -/
def LaneInvocationSupported : Set LaneInput :=
  {a | let p := params a.lam
    SetupTests a.lam ∧ IsKeyModulus p.toTransitionParams a.N ∧
    a.tables.length = p.Gamma + 1 ∧
    (∀ T ∈ a.tables, T.length = p.J ∧
      ∀ c ∈ T, c.1 < 2 ^ (4 * p.t) ∧ c.2 < 2 ^ (4 * p.t)) ∧
    a.operands.length = (if a.nand then 2 else 1) ∧
    ∀ B ∈ a.operands, (∃ k : ℕ, B.length = 2 ^ k) ∧
      ∀ c ∈ B, PairInRange a.N c}

end LevelledHE.SE

end
