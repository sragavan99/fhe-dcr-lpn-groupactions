module

public import LevelledHE.Defs.Closed
public import LevelledHE.Defs.SE.ClosedCircuit
public import LevelledHE.Defs.SE.KeyWords
public import LevelledHE.Defs.SE.LevelledLanes

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `def:se-closed-key`, short-exponent write-up s11_closed.tex at a7d4e8d8. The secret is one
short exponent. The public data includes the table from the exponent to itself. -/
structure ClosedKey (π : TransitionParams) where
  publicData : PublicData
  x : ℕ
  table : List Pair

/-- Present a closed key to the slot runner as a single self-transition. -/
def ClosedKey.transition {π : TransitionParams} (key : ClosedKey π) : TransitionKey π :=
  let data : TransitionData := ⟨key.publicData.N, key.table⟩
  ⟨data.toPublic π, key.x, key.x⟩

/-- The closed-key conditions of `def:se-closed-key`. -/
def ClosedKey.Valid {π : TransitionParams} (key : ClosedKey π) : Prop :=
  let pub := key.publicData
  IsModulus π.t pub.N ∧ pub.g < pub.N ^ 2 ∧ Nat.Coprime pub.g (pub.N ^ 2) ∧
    pub.h = publicPower pub.N pub.g key.x ∧ key.table.length = numMonomials π ∧
    (∀ c ∈ key.table, PairInRange pub.N c) ∧ key.transition.Valid

/-- The three bit words output by closed KeyGen in public, evaluation, secret order. -/
structure ClosedKeys where
  pk : List Bool
  evk : List Bool
  sk : List Bool
  deriving DecidableEq

/-- The closed evaluation key repeats the ordinary public key and appends the table. -/
def closedEvaluationWord (t : ℕ) (key : PublicData) (table : List Pair) : List Bool :=
  publicKeyWord t key ++ table.flatMap (pairWord t)

/-- Encode the three words of a semantic closed key. -/
def ClosedKey.words {π : TransitionParams} (key : ClosedKey π) : ClosedKeys :=
  ⟨publicKeyWord π.t key.publicData, closedEvaluationWord π.t key.publicData key.table,
    secretKeyWord π.t π.ell key.publicData.N key.x⟩

/-- Parse the closed evaluation key. `TransitionData.toPublic` reduces the rows modulo `N²`. -/
def readClosedEvaluationKey (π : TransitionParams) (J : ℕ) (word : List Bool) :
    Option TransitionData := do
  let headerWidth := 1 + 12 * π.t
  if ordinaryKeyHeader (headerWidth + 8 * π.t * J) word then
    let key ← readPublicKey π (word.take headerWidth)
    let table := readPairArray π.t J (word.drop headerWidth)
    pure ⟨key.N, table⟩
  else none

/-- With a successful modulus and base, draw the short exponent and compute its public power. -/
def closedSecretFrom (ell : ℕ) (setup : Option (ℕ × ℕ)) : DrawComp (Option (PublicData × ℕ)) :=
  match setup with
  | none => pure none
  | some (N, g) => do
    let x ← drawBits ell
    pure (some (⟨N, g, publicPower N g x⟩, x))

/-- The shared capped setup of closed and table-free KeyGen. A prime failure or collision
produces no public data. -/
noncomputable def drawClosedSecret (P : PrimeSampler) (t ell : ℕ) :
    ProbComp (Option (PublicData × ℕ)) := do
  let setup ← drawModulusAndBase P t
  (closedSecretFrom ell setup).run

/-- Closed KeyGen at passing parameters. Each table row uses its own capped range draw. -/
noncomputable def closedKeyGenAt (P : PrimeSampler) (p : SchemeParams) : ProbComp ClosedKeys := do
  match ← drawClosedSecret P p.t p.ell with
  | none => pure ⟨[false], [false], [false]⟩
  | some (pub, x) =>
    let transition ← (drawTransition p.toTransitionParams pub.N pub.g pub.h x).run
    pure (ClosedKey.words (π := p.toTransitionParams) ⟨pub, x, transition.monomials⟩)

/-- The KeyGen of `cons:se-closed` has no depth or circuit input. -/
noncomputable def closedKeyGen (P : PrimeSampler) (lam : ℕ) : ProbComp ClosedKeys :=
  if paramsTestsPass lam then closedKeyGenAt P (params lam) else pure ⟨[], [], []⟩

/-- Run a closed lane with fixed selections and the same transition at each slot. -/
noncomputable def closedLaneWithSelections (p : SchemeParams)
    (pub : TransitionPublic p.toTransitionParams) (inputs : List Pair)
    (ty : NodeType) (selected : List (List Pair)) : DrawComp Pair :=
  laneWithSelections p pub.N (fun _ => pub) inputs ty selected

/-- Run a closed lane with fresh selections and the same transition at each slot.
The shared levelled lane takes 33 selections from the first operand before the second. -/
noncomputable def closedLane (p : SchemeParams) (pub : TransitionPublic p.toTransitionParams)
    (inputs : List Pair) (ty : NodeType) (operands : List (List Pair)) : DrawComp Pair :=
  laneWithInputs p pub.N (fun _ => pub) inputs ty operands

/-- Fresh selections and reads for each lane of a gate. -/
noncomputable def closedGateBundle (p : SchemeParams)
    (pub : TransitionPublic p.toTransitionParams) (inputs : List Pair)
    (ty : NodeType) (operands : List (List Pair)) (count : ℕ) : DrawComp (List Pair) :=
  (List.range count).mapM fun _ => closedLane p pub inputs ty operands

/-- Decode the raw pair blocks of a fresh or evaluated bundle. Inspect one extra bit to detect
an overlong word. Pair validity is checked by the caller on each lane. -/
def readClosedLanes (t nu : ℕ) (word : List Bool) : Option (List Pair) :=
  let width := 8 * t
  let bits := word.take (width * nu + 1)
  if width = 0 ∨ nu = 0 ∨ (bits.length ≠ width ∧ bits.length ≠ width * nu) then none
  else some (readPairArray t (bits.length / width) bits)

/-- Eval substitutes the zero constant pair individually for each malformed lane.
A missing word or wrong length gives one zero constant lane. -/
def closedInputBundle (t nu N : ℕ) (word : List Bool) : List Pair :=
  match readClosedLanes t nu word with
  | none => [(1, 1)]
  | some B => B.map fun c => if PairUnit N c then c else (1, 1)

/-- Run the live gates in program order. Constant operands are singletons, all internal gates
use `ν_(L_σ)` lanes, and the appended identity uses `ν` lanes. The deterministic singleton
powers are computed once and used by all lane calls. -/
noncomputable def closedEvalBundles (lam : ℕ) (p : SchemeParams)
    (pub : TransitionPublic p.toTransitionParams) {m : ℕ} (C : SchemeCircuit m)
    (input : Fin m → List Pair) : DrawComp (List Pair) := do
  let inputs := derivedInputs pub
  let wireBundle (prev : Fin C.size → List Pair) : Wire m C.size → List Pair
    | .input i => input i
    | .gate g =>
      match (C.program.lines g).op with
      | .const b => [constantPair pub.N b]
      | _ => prev g
  let gates := closedSchedule C
  let count := LevelledHE.nuL lam (closedLaneIndex (gates.length + 1))
  let prev ← gates.foldlM (init := fun _ => []) fun prev (g, ty, operands) => do
    let B ← closedGateBundle p pub inputs ty (operands.map (wireBundle prev)) count
    pure (Function.update prev g B)
  closedGateBundle p pub inputs .ident [wireBundle prev (C.outputs 0)] p.nu

/-- The ordinary and dummy branches of closed Eval at parameters passing the tests. -/
noncomputable def closedEvalAt (lam : ℕ) (p : SchemeParams) (evk : List Bool)
    (C : Σ m, SchemeCircuit m) (cs : List (List Bool)) : DrawComp (List Bool) :=
  match readClosedEvaluationKey p.toTransitionParams p.J evk with
  | none => pure (List.replicate (8 * p.t * p.nu) false)
  | some transition => do
    let B ← closedEvalBundles lam p (transition.toPublic p.toTransitionParams) C.2
      (fun i => closedInputBundle p.t p.nu transition.N (cs.getD i []))
    pure (B.flatMap (pairWord p.t))

/-- Eval of `cons:se-closed`, on the write-up's circuit basis. -/
noncomputable def closedEval (lam : ℕ) (evk : List Bool)
    (C : Σ m, SchemeCircuit m) (cs : List (List Bool)) : DrawComp (List Bool) :=
  if paramsTestsPass lam then closedEvalAt lam (params lam) evk C cs
  else pure [C.2.eval schemeInterpretation (fun i => (cs.getD i []).headD false) 0]

/-- Dec at passing parameters accepts one or `ν` lanes and takes their strict majority. -/
def closedDecAt (π : TransitionParams) (nu : ℕ) (sk c : List Bool) : Bool :=
  match readSecretKey π sk, readClosedLanes π.t nu c with
  | some (N, x), some B => majorityBit (B.map (bitX N x))
  | _, _ => false

/-- Dec of `cons:se-closed`, including the clear branch. -/
def closedDec (lam : ℕ) (sk c : List Bool) : Bool :=
  if paramsTestsPass lam then
    let p := params lam
    closedDecAt p.toTransitionParams p.nu sk c
  else c.headD false

/-- Score a produced word under the fixed secret key. The clear branch's word is its bit. -/
def closedGood (lam : ℕ) (sk word : List Bool) (b : Bool) : Prop :=
  if paramsTestsPass lam then
    let p := params lam
    ∃ N x B, readSecretKey p.toTransitionParams sk = some (N, x) ∧
      readClosedLanes p.t p.nu word = some B ∧ GoodBundle N x B b
  else word = [b]

/-- The adaptive experiment with the three raw keys and the closed evaluator's circuit basis. -/
noncomputable def closedMultiHopRun (P : PrimeSampler) (lam : ℕ)
    (strategy : MultiHopStrategy SchemeCircuit ClosedKeys) :
    ℕ → ProbComp (ClosedKeys × MultiHopTrace) :=
  runMultiHop (fun C bits => C.eval schemeInterpretation bits 0) (closedKeyGen P lam)
    (fun keys b => (freshEnc lam keys.pk b).run)
    (fun keys C cs => (closedEval lam keys.evk C cs).run) lam strategy

/-- `cons:se-closed`, short-exponent write-up s11_closed.tex at a7d4e8d8.
KeyGen alone uses the prime sampler. The `Homomorphic.Scheme` public word carries both
public keys, and the D6 wrapper compiles the caller's Boolean circuit. -/
noncomputable def closedScheme (P : PrimeSampler) : Homomorphic.Scheme where
  keyGen lam := (fun keys => (keys.pk ++ keys.evk, keys.sk)) <$> closedKeyGen P lam
  encrypt lam pk b := (freshEnc lam (pk.take (1 + 12 * (params lam).t)) b).run
  evaluate lam pk C cs :=
    (closedEval lam (pk.drop (1 + 12 * (params lam).t)) ⟨C.1, schemeOfBoolean C.2⟩ cs).run
  decrypt := closedDec
  permitted _ _ := True

/-- The full output width of Eval, including the passing-tests dummy and clear branches. -/
def closedCiphertextWidth (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then 8 * (params lam).t * (params lam).nu else 1

/-- The per-evaluation error `2^(-v²)` of `lem:se-closed-correct`. -/
noncomputable def closedError (lam : ℕ) : ℝ := (2 : ℝ) ^ (-(((params lam).v : ℝ) ^ 2))

end LevelledHE.SE

end
