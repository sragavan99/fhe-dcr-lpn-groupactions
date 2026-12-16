module

public import LevelledHE.Defs.FHE
public import LevelledHE.Defs.SlotCost
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The closed scheme

`def:closed-key`, `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6.
The setup, capped samplers, and lane-circuit generators are those of the levelled scheme.
The ordinary evaluation key has one self-transition and the lane inputs are derived from it
with fresh reads. The outer circuit runs in program order after pruning, followed by an identity
gate that always produces the delivered bundle.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability MvPolynomial Turing.MultiTapeTM

/-- `def:closed-key`, paper-v2 p1_cycle.tex at f8b6d4a6. A valid transition key whose source and
target moduli coincide. -/
def TransitionKey.IsClosed {π : TransitionParams} (key : TransitionKey π) : Prop :=
  key.Valid ∧ key.pub.N' = key.pub.N

/-- The closed evaluation key is empty on the clear branch, zero for a dummy key, and one
self-transition on the ordinary branch. -/
inductive ClosedEvaluationKey where
  | empty
  | zero
  | key (transition : TransitionData)

/-- The three keys output by the closed KeyGen. -/
structure ClosedKeys where
  pk : PublicKey
  evk : ClosedEvaluationKey
  sk : SecretKey

/-- The public view at challenge bit `b` is `(pk, evk, Enc(pk, b))`. -/
structure ClosedView where
  pk : PublicKey
  evk : ClosedEvaluationKey
  challenge : List Bool

/-- The self-transition in the fixed-width format of `asm:cycle`, paper-v2 p1_cycle.tex at
f8b6d4a6. Write the modulus in `4t` bits, then each matrix (row by row) and masked exponent in
increasing field order, then the monomial encryptions in dictionary order, each in `4t` bits. -/
noncomputable def encClosedTransitionData (π : TransitionParams) (d : TransitionData) : List Bool :=
  let width := 4 * π.t
  let fields := ((rList π).zip (d.A.zip d.y)).flatMap fun (r, A, y) =>
    (A.flatten ++ y).flatMap (writeBits (Nat.clog 2 r))
  writeBits width d.N ++ fields ++ d.monomials.flatMap (writeBits width)

/-- `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. The clear evaluation key is empty, the dummy
key is one zero bit, and an ordinary key is the fixed-width self-transition. -/
noncomputable def encClosedEvaluationKey (π : TransitionParams) : ClosedEvaluationKey → List Bool
  | .empty => []
  | .zero => [false]
  | .key d => encClosedTransitionData π d

/-- The public modulus followed by the evaluation key in the paper's fixed-width format. -/
noncomputable def encClosedPublicPart (π : TransitionParams) (keys : PublicKey × ClosedEvaluationKey) :
    List Bool :=
  let pk := match keys.1 with
    | .empty => []
    | .modulus N => writeBits (4 * π.t) N
  pk ++ encClosedEvaluationKey π keys.2

/-- The width of an ordinary IND-CPA view, with two `4t`-bit moduli and one `4t`-bit challenge. -/
noncomputable def closedViewWidth (π : TransitionParams) : ℕ :=
  4 * π.t * (numMonomials π + 3) +
    ((rList π).map fun r => 4 * π.t * (π.d r + 1) * Nat.clog 2 r).sum

/-- The fixed-width view in `lem:cycle-game`, paper-v2 p1_cycle.tex at f8b6d4a6. Pad the short
dummy view with zero bits to the ordinary width. -/
noncomputable def encClosedView (π : TransitionParams) (view : ClosedView) : List Bool :=
  let word := encClosedPublicPart π (view.pk, view.evk) ++ view.challenge
  match view.evk with
  | .zero => word ++ List.replicate (closedViewWidth π - word.length) false
  | _ => word

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- KeyGen of `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. Sample one pair of distinct primes
and one self-transition. The clear keys are empty. Prime-sampler exhaustion yields dummy keys. -/
noncomputable def closedKeyGen (lam : ℕ) : DrawComp ClosedKeys :=
  if S.Tests lam then do
    let P := S.prm lam
    match ← drawModulus P.t (logLam lam) with
    | none => pure ⟨.modulus 0, .zero, .factors 0 0⟩
    | some (p, q) =>
      let N := p * q
      let (d, _) ← drawTransition P N N
      pure ⟨.modulus N, .key d, .factors p q⟩
  else pure ⟨.empty, .empty, .empty⟩

/-- Enc of `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. The ordinary output is a singleton with plaintext
`⌊N/2⌋ b`, using the same encryption as a levelled input. -/
noncomputable def closedEnc (lam : ℕ) (pk : PublicKey) (b : Bool) : DrawComp (List Bool) :=
  S.enc lam pk b

/-- The closed view as a single draw program. Exact sampling uses `DrawComp.exactEval`, and
the capped scheme uses `DrawComp.run`. -/
noncomputable def closedView (lam : ℕ) (b : Bool) : DrawComp ClosedView := do
  let keys ← S.closedKeyGen lam
  let challenge ← S.closedEnc lam keys.pk b
  pure ⟨keys.pk, keys.evk, challenge⟩

end LevelledSetup

/-! ### Deriving the key bits and running a closed lane -/

/-- The lifted read of the `i`th standard basis vector over `𝔽₃` in `lem:derived-bits`,
paper-v2 p1_cycle.tex at f8b6d4a6. -/
noncomputable def derivedBitRead {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) : MvPolynomial (Var π) ℤ :=
  liftedRead pub 3 (fun j => if j = i then 1 else 0) u

/-- The residue predicate of a derived read in `lem:derived-bits`, paper-v2 p1_cycle.tex at
f8b6d4a6, reduced to the encrypted dictionary by `lem:poly`. -/
noncomputable def derivedBitPolynomial {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) : MvPolynomial (Var π) ℤ :=
  dictionaryPoly π fun z => residueValue 3 1 (π.W 3) (boolEval z (derivedBitRead pub i u))

/-- The derived key-bit ciphertext of `lem:derived-bits`, paper-v2 p1_cycle.tex at f8b6d4a6.
Homomorphically evaluate the residue predicate scaled by `⌊N/2⌋`. -/
noncomputable def derivedBit {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) : ℕ :=
  evalMonomials pub fun I =>
    (pub.N / 2 : ℕ) * (derivedBitPolynomial pub i u).coeff (∑ v ∈ I, Finsupp.single v 1)

/-- Derive each of the `4t` key-bit ciphertexts with fresh lift coins at `r = 3`. -/
noncomputable def drawDerivedBits {π : TransitionParams} (pub : TransitionPublic π) :
    DrawComp (List ℕ) :=
  (List.finRange (4 * π.t)).mapM fun i => do
    let coins ← drawReadCoins π 3
    pure (derivedBit pub i (readCoinsOf π 3 coins))

/-- The public operand in `lem:decode-dq`, paper-v2 p1_cycle.tex at f8b6d4a6, raised to the least
representative of `Q⁻¹` modulo `N`. -/
def closedDecodeOperand (N Q c : ℕ) : ZMod (N ^ 2) :=
  (c : ZMod (N ^ 2)) ^ (((Q : ZMod N)⁻¹).val)

/-- The `4t` public powers of the adjusted operand. Defined for every residue, including nonunits. -/
def closedDecodePowers (t N Q c : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (4 * t) => squarings N (closedDecodeOperand N Q c) i

namespace LevelledSetup

variable (S : LevelledSetup)

/-- The circuit generator of `lem:dec-circuit`, with the adjusted public powers of `cons:closed`,
paper-v2 p1_cycle.tex at f8b6d4a6 (L10′). -/
noncomputable def closedLaneCircuit (lam N : ℕ) (ty : NodeType)
    (selected : List (List ℕ)) : LeveledCircuit :=
  let π := S.tp lam
  let powers := selected.flatten.map (closedDecodePowers π.t N π.Q)
  match ty with
  | .nand => S.nandGen (π.t, N, powers)
  | .ident => S.identGen (π.t, N, powers)

/-- Run a closed lane after its operands have been selected. Each invocation derives its own
encrypted key bits and obtains fresh slot coins. All slots use the same transition key. -/
noncomputable def closedLaneWithSelections (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    (ty : NodeType) (selected : List (List ℕ)) : DrawComp ℕ := do
  let inputs ← drawDerivedBits pub
  laneRun (S.tp lam) (S.prm lam).Gamma (fun _ => pub)
    (S.closedLaneCircuit lam pub.N ty selected) inputs

/-- A closed lane, including its `33` independent selections with replacement from each operand. -/
noncomputable def closedLane (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    (ty : NodeType) (operands : List (List ℕ)) : DrawComp ℕ := do
  let selected ← operands.mapM fun B => (List.range 33).mapM fun _ => selectLane B
  S.closedLaneWithSelections lam pub ty selected

/-- The lanes of a closed gate, with a separate draw program for each lane. -/
noncomputable def closedGateBundle (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    (ty : NodeType) (operands : List (List ℕ)) (count : ℕ) : DrawComp (List ℕ) :=
  (List.range count).mapM fun _ => S.closedLane lam pub ty operands

end LevelledSetup

/-! ### Bundles and the outer circuit -/

/-- A valid input or delivered bundle has one or `ν` representatives in `[0,N²)`. -/
def ClosedBundleShape (ν N : ℕ) (B : List ℕ) : Prop :=
  (B.length = 1 ∨ B.length = ν) ∧ ∀ c ∈ B, c < N ^ 2

/-- Read the fixed-width lanes of a singleton or delivered bundle. Inspect at most `4tν+1`
bits to distinguish the accepted lengths from longer words. -/
def readClosedLanes (t ν : ℕ) (word : List Bool) : Option (List ℕ) :=
  let width := 4 * t
  let bits := word.take (width * ν + 1)
  if width = 0 ∨ ν = 0 ∨ (bits.length ≠ width ∧ bits.length ≠ width * ν) then none
  else
    some ((List.range (bits.length / width)).map fun k =>
      natOfBits ((bits.drop (width * k)).take width))

/-- Read an Eval operand, rejecting the wrong word length or an entry outside `[0,N²)`. -/
def readClosedBundle (t ν N : ℕ) (word : List Bool) : Option (List ℕ) := do
  let B ← readClosedLanes t ν word
  if B.all (fun c => decide (c < N ^ 2)) then some B else none

/-- The deterministic clean-phase lane for a constant bit, with Paillier randomizer one. -/
def closedConstantLane (N : ℕ) (b : Bool) : ℕ := (cleanBitEncrypt N b 1).val

/-- The Eval rule of `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. Replace malformed operands
by the clean constant-zero singleton. -/
def closedInputBundle (t ν N : ℕ) (word : List Bool) : List ℕ :=
  (readClosedBundle t ν N word).getD [closedConstantLane N false]

open Classical in
/-- The gates that reach the output, in program order. -/
noncomputable def closedRelevantGates {ℓ : ℕ} (C : NandCircuit ℓ 1) : List (Fin C.size) :=
  (List.finRange C.size).filter fun g => decide (Kept C (.gate g))

/-- The number of processed gates of `cons:closed`, including the identity at the output. -/
noncomputable def closedGateCount {ℓ : ℕ} (C : NandCircuit ℓ 1) : ℕ :=
  (closedRelevantGates C).length + 1

/-- The lane-count index `L_σ = ⌈log₂(σ+1)⌉` of `cons:closed`. -/
def closedLaneIndex (σ : ℕ) : ℕ := Nat.clog 2 (σ + 1)

/-- The sum of the internal and output gate failure bounds in the proof of `lem:closed-correct`,
paper-v2 p1_cycle.tex at f8b6d4a6. -/
noncomputable def closedEvalBound (lam ν σ : ℕ) : ℝ :=
  ((σ - 1 : ℕ) : ℝ) * Real.exp (-(nuL lam (closedLaneIndex σ) : ℝ) / 38) +
    Real.exp (-(ν : ℝ) / 38)

/-- The per-evaluation error `2^(-log₂² λ)` of `lem:closed-correct` and `lem:multihop`,
paper-v2 p1_cycle.tex at f8b6d4a6. -/
noncomputable def closedError (lam : ℕ) : ℝ := (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2))

namespace LevelledSetup

variable (S : LevelledSetup)

/-- Evaluate under one transition key on representative bundles. The only outer gates are the
relevant NAND gates of the circuit in program order and the appended identity. The two
constant wires carry deterministic clean singletons. -/
noncomputable def closedEvalBundles (lam : ℕ) (pub : TransitionPublic (S.tp lam))
    {ℓ : ℕ} (C : NandCircuit ℓ 1) (input : Fin ℓ → List ℕ) : DrawComp (List ℕ) := do
  let inputWires : Fin (ℓ + 2) → List ℕ :=
    Fin.append input ![[closedConstantLane pub.N false], [closedConstantLane pub.N true]]
  let wireBundle (prev : Fin C.size → List ℕ) : Wire (ℓ + 2) C.size → List ℕ
    | .input i => inputWires i
    | .gate g => prev g
  let count := nuL lam (closedLaneIndex (closedGateCount C))
  let prev ← (closedRelevantGates C).foldlM (init := fun _ => []) fun prev g => do
    let line := C.program.lines g
    let B ← S.closedGateBundle lam pub .nand
      [wireBundle prev (line.wires 0), wireBundle prev (line.wires 1)] count
    pure (Function.update prev g B)
  S.closedGateBundle lam pub .ident [wireBundle prev (C.outputs 0)] (S.prm lam).nu

open Classical in
/-- Eval of `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. On the ordinary branch read at most
`4tν+1` bits per operand and write each delivered lane in `4t` bits. On the clear branch read at
most one bit per operand. With a dummy key return `4tν` zero bits. -/
noncomputable def closedEval (lam : ℕ) (evk : ClosedEvaluationKey)
    (C : Σ ℓ, NandCircuit ℓ 1) (cs : List (List Bool)) : DrawComp (List Bool) :=
  if S.Tests lam then
    let P := S.prm lam
    match evk with
    | .key d => do
      let B ← S.closedEvalBundles lam (d.toPublic (S.tp lam)) C.2
        (fun i => closedInputBundle P.t P.nu d.N (cs.getD i []))
      pure (B.flatMap (writeBits (4 * P.t)))
    | _ => pure (List.replicate (4 * P.t * P.nu) false)
  else pure [NandCircuit.eval C.2 (fun i => (cs.getD i []).headD false) 0]

open Classical in
/-- Dec of `cons:closed`, paper-v2 p1_cycle.tex at f8b6d4a6. Inspect at most `4tν+1` bits.
For an accepted word length, count each out-of-range or nonunit lane as zero and take the
majority, with ties going to zero. For other lengths return zero. -/
noncomputable def closedDec (lam : ℕ) (sk : SecretKey) (c : List Bool) : Bool :=
  if S.Tests lam then
    match sk with
    | .factors p q =>
      if p * q = 0 then false
      else
        let P := S.prm lam
        let N := p * q
        let D := decExpOfFactors p q
        match readClosedLanes P.t P.nu c with
        | none => false
        | some B => majorityBit (B.map (fun x => if x < N ^ 2 then laneBit N D x else false))
    | .empty => false
  else c.headD false

/-- A produced word is good for its intended bit. On the ordinary branch it must represent a
valid bundle under the public modulus and have at least `7/8` good lanes. On the clear branch it
must be the clear representation of the bit. -/
def ClosedGood (lam : ℕ) (pk : PublicKey) (c : List Bool) (b : Bool) : Prop :=
  (S.Tests lam →
    ∃ N B, pk = .modulus N ∧ readClosedBundle (S.prm lam).t (S.prm lam).nu N c = some B ∧
      GoodBundle N B b) ∧
  (¬ S.Tests lam → c = [b])

/-- The adaptive strategy experiment for the explicit closed scheme, on NAND circuits with the
two constant wires and all three structured keys. -/
noncomputable def closedMultiHopRun (lam : ℕ)
    (strategy : MultiHopStrategy (fun ℓ => NandCircuit ℓ 1) ClosedKeys) :
    ℕ → ProbComp (ClosedKeys × MultiHopTrace) :=
  runMultiHop (fun C bits => NandCircuit.eval C bits 0) (DrawComp.run (S.closedKeyGen lam))
    (fun keys b => DrawComp.run (S.closedEnc lam keys.pk b))
    (fun keys C cs => DrawComp.run (S.closedEval lam keys.evk C cs)) lam strategy

end LevelledSetup

end LevelledHE

end
