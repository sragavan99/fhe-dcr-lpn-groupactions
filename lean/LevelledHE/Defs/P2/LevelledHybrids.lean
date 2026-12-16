module

public import LevelledHE.Defs.P2.LevelledEval
public import LevelledHE.Defs.P2.Assumptions
public import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Backward hybrids for the levelled scheme

Paper-v2 p2_levelled.tex at f625dadd, `lem:p2-lpn-hybrid`, `lem:p2-action-hybrid` and
`thm:p2-levelled-secure`. The ideal law and the real reductions share one sampler, with
exact group draws and actions for the ideal law and capped draws and the classical action
machine for the reductions.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Probability

/-- One position in the order of replacements. The initial table has no transition layer. -/
inductive LevelledHybridStep (L J : ℕ) where
  | table (layer : Option (Fin L))
  | pair (layer : Fin L) (monomial : Fin J)
  | challenge

/-- The number of hybrid steps, using the same dictionary as the keys. -/
def levelledHybridCount (p : Params) (L : ℕ) : ℕ :=
  L * (p.dictionaryList.length + 1) + 2

/-- Layer `L-1` comes first. At each layer its table precedes its pairs, in dictionary order.
The initial table and challenge follow all transition layers. -/
def LevelledHybridStep.index {L J : ℕ} : LevelledHybridStep L J → ℕ
  | .table (some i) => (L - (i.val + 1)) * (J + 1)
  | .pair i j => (L - (i.val + 1)) * (J + 1) + 1 + j.val
  | .table none => L * (J + 1)
  | .challenge => L * (J + 1) + 1

/-- The paper's upper bound `Ξ` on capped group draws and Act calls in KeyGen and Enc. -/
def levelledSamplerBound (p : Params) (L : ℕ) : ℕ :=
  (L + 1) * (3 + 3 * p.J + p.tableRecords) + 3

/-- The real-to-ideal error for the two algorithms of the actual IND-CPA game. -/
noncomputable def levelledSamplingError (p : Params) (L : ℕ) : ℝ :=
  (levelledSamplerBound p L : ℝ) / (4 : ℝ) ^ (p.v ^ 2)

/-- The reduction's allowance for at most twice the number of such draws and calls. -/
noncomputable def levelledReductionError (p : Params) (L : ℕ) : ℝ :=
  2 * levelledSamplingError p L

/-- A group-action challenge with the public setup word handled separately. -/
structure LevelledActionTuple where
  origin : List Bool
  shiftPoint : List Bool
  actorPoint : List Bool
  lastPoint : List Bool

/-- A reduction replaces one table by LPN challenge rows or one pair or the challenge by GADH
data. Exact hybrids have no injected challenge. -/
inductive LevelledHybridInjection (L J : ℕ) where
  | unmodified
  | lpn (layer : Option (Fin L)) (rows : List Bool)
  | action (layer : Fin L) (monomial : Fin J) (tuple : LevelledActionTuple)
  | challenge (tuple : LevelledActionTuple)

namespace LevelledHybridInjection

variable {L J : ℕ}

/-- The selected LPN key is supplied by the challenge's label law. No other field reads it
at this step of the backward order. -/
def hasLPNKey (injection : LevelledHybridInjection L J) (key : Fin (L + 1)) : Bool :=
  match injection with
  | .lpn none _ => key.val == 0
  | .lpn (some i) _ => key.val == i.val + 1
  | _ => false

/-- The supplied origin, shared by every part of an action reduction's view. -/
def givenOrigin : LevelledHybridInjection L J → Option (List Bool)
  | .action _ _ tuple | .challenge tuple => some tuple.origin
  | _ => none

/-- The transition where the public shift point and one pair are supplied. -/
def transitionTuple (injection : LevelledHybridInjection L J) (i : Fin L) :
    Option (Fin J × LevelledActionTuple) :=
  match injection with
  | .action layer j tuple => if layer = i then some (j, tuple) else none
  | _ => none

/-- The challenge and public shift point supplied at the final step. -/
def challengeTuple : LevelledHybridInjection L J → Option LevelledActionTuple
  | .challenge tuple => some tuple
  | _ => none

end LevelledHybridInjection

/-- The raw action calls and group draws used by a hybrid or a reduction. -/
structure LevelledHybridActions where
  pp : List Bool
  desc : RawActionDescription
  draw : ProbComp ℕ
  act : ℕ → List Bool → ProbComp (Option (List Bool))

/-- The exact group draw and action on each canonical point word. -/
noncomputable def exactHybridActions {b : ℕ} (D : GroupAction b) : LevelledHybridActions :=
  ⟨D.pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩,
    ZMod.val <$> ProbComp.uniform D.Group,
    fun g x => pure ((D.pointOfWord x).map fun pt => D.pointWord (D.act (g : D.Group) pt))⟩

/-- The actual capped group draw and clocked action call. In the GADH reduction the public
description word comes from the challenge itself. Its format and widths are fixed by the game. -/
noncomputable def cappedHybridActions (M : ActMachine) (p : Params) {b : ℕ} (D : GroupAction b)
    (pp : List Bool) : LevelledHybridActions :=
  ⟨pp, ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩,
    cappedGroupActor p.kappa D.order p.actPrecision, fun g =>
      runRawAction M p.kappa pp p.actPrecision (writeBits p.kappa g)⟩

/-- Apply a reduced group actor and use the supplied fallback if the call fails. -/
noncomputable def LevelledHybridActions.point (world : LevelledHybridActions)
    (g : ℕ) (point fallback : List Bool) : ProbComp (List Bool) :=
  (fun result => result.getD fallback) <$> world.act (g % world.desc.order) point

/-- A uniform point in the exact law, and its capped version in reductions. -/
noncomputable def LevelledHybridActions.randomPoint (world : LevelledHybridActions)
    (origin : List Bool) : ProbComp (List Bool) := do
  let actor ← world.draw
  world.point actor origin origin

/-- Replace a table's row labels by the LPN challenge labels plus the rounded message bits.
The input uses the binary decision-LPN game layout, where the label is first in each row. -/
noncomputable def injectLPNTable (p : Params) (world : LevelledHybridActions) (a : ℕ)
    (rows : List Bool) : ProbComp (AngleTable p) := do
  let rounds ← OracleComp.pi fun i : Fin p.d =>
    OracleComp.pi fun y : Fin (2 ^ p.w) =>
      OracleComp.pi fun _ : Fin p.c =>
        roundAngleNat p world.desc.order a i y <$> world.draw
  pure fun i y u k =>
    let record := (i.val * 2 ^ p.w + y.val) * p.c + u.val
    let position := (record * p.qBits + k.val) * (p.n + 1)
    let label := rows[position]?.getD false
    let message := (rounds i y u % p.q).testBit k
    ⟨fun j => rows[position + 1 + j.val]?.getD false, label ^^ message⟩

/-- Sample a single table, applying the replacement or inserting the supplied LPN rows at
its own step. -/
noncomputable def levelledHybridTable (p : Params) {L : ℕ}
    (world : LevelledHybridActions) (cut : ℕ)
    (injection : LevelledHybridInjection L p.dictionaryList.length)
    (layer : Option (Fin L)) (a : ℕ) (s : BinaryKey p.n) : ProbComp (AngleTable p) :=
  let ordinary :=
    if (LevelledHybridStep.table (J := p.dictionaryList.length) layer).index < cut then
      sampleUniformAngleTable p
    else AngleTableSample.table <$> sampleAngleTableWithNatDraw p world.desc.order world.draw a s
  match injection with
  | .lpn target rows => if target = layer then injectLPNTable p world a rows else ordinary
  | _ => ordinary

/-- Sample a transition's dictionary pairs in order. Before the injected pair, the earlier
pairs are uniform replacements. After it, a GADH reduction computes the unreplaced pairs
using the supplied public shift point. -/
noncomputable def levelledHybridPairs (p : Params) {L : ℕ}
    (world : LevelledHybridActions) (cut : ℕ) (layer : Fin L)
    (supplied : Option (Fin p.dictionaryList.length × LevelledActionTuple))
    (origin shiftPoint : List Bool) (secret : ℕ) (s : BinaryKey p.n) :
    ProbComp (PairTable p (List Bool)) :=
  OracleComp.pi fun j : Fin p.dictionaryList.length => do
    let bit := bitNat (monomialBit s (p.dictionaryList.get j))
    if (LevelledHybridStep.pair layer j).index < cut then
      let x ← world.randomPoint origin
      let y ← world.randomPoint origin
      pure (x, y)
    else
      match supplied with
      | some (target, tuple) =>
        if target = j then
          let y ← world.point bit tuple.lastPoint origin
          pure (tuple.actorPoint, y)
        else
          let actor ← world.draw
          let x ← world.point actor origin origin
          let y ← world.point (actor + bit) shiftPoint origin
          pure (x, y)
      | none =>
        let actor ← world.draw
        let x ← world.point actor origin origin
        let y ← world.point (actor + secret + bit) origin origin
        pure (x, y)

/-- The fixed-width paper view, and the generic scheme's framed encoding of the same fields. -/
inductive LevelledViewEncoding where
  | flat
  | framed

/-- Encode the view in the selected format. -/
def LevelledViewEncoding.encode : LevelledViewEncoding →
    List Bool → ℕ → List Bool → List Bool → List Bool → List Bool
  | .flat => quantumINDCPAWord
  | .framed => quantumINDCPAFramedWord

/-- Sample a full view after completing `cut` hybrid steps. The selected challenge supplies
exactly those fields that depend on its unknown secret. Other secrets are drawn independently.
The initial table masks the public-key secret, so replacing it permits the last GADH step. -/
noncomputable def sampleLevelledHybrid (p : Params) (L : ℕ) (world : LevelledHybridActions)
    (encoding : LevelledViewEncoding) (cut : ℕ) (bit : Bool)
    (injection : LevelledHybridInjection L p.dictionaryList.length) : ProbComp (List Bool) := do
  let origin ← match injection.givenOrigin with
    | some word => pure word
    | none => world.randomPoint world.desc.basePoint
  let keys ← OracleComp.pi fun k : Fin (L + 1) =>
    if injection.hasLPNKey k then pure (fun _ => false) else drawBinaryKey p.n
  let initialSecret ← if injection.challengeTuple.isSome then pure 0 else world.draw
  let secrets ← OracleComp.pi fun i : Fin L =>
    if (injection.transitionTuple i).isSome then pure 0 else world.draw
  let initial ← levelledHybridTable p world cut injection none initialSecret (keys 0)
  let transitions ← OracleComp.pi fun i : Fin L => do
    let supplied := injection.transitionTuple i
    let shiftPoint ← match supplied with
      | some (_, tuple) => pure tuple.shiftPoint
      | none => world.point (secrets i) origin origin
    let pairs ← levelledHybridPairs p world cut i supplied origin shiftPoint (secrets i) (keys i.castSucc)
    let table ← levelledHybridTable p world cut injection (some i) (secrets i) (keys i.succ)
    pure ({ shiftPoint, pairs, table } : LevelledTransition p (List Bool))
  let pk ← match injection.challengeTuple with
    | some tuple => do
      let one ← world.point 1 tuple.shiftPoint origin
      pure (⟨origin, tuple.shiftPoint, one⟩ : PublicActionKey (List Bool))
    | none => do
      let zero ← world.point initialSecret origin origin
      let one ← world.point (initialSecret + 1) origin origin
      pure (⟨origin, zero, one⟩ : PublicActionKey (List Bool))
  let challenge ← match injection.challengeTuple with
    | some tuple => do
      let last ← world.point (bitNat bit) tuple.lastPoint origin
      pure (tuple.actorPoint, last)
    | none =>
      if (LevelledHybridStep.challenge (L := L) (J := p.dictionaryList.length)).index < cut then
        let x ← world.randomPoint origin
        let y ← world.randomPoint origin
        pure (x, y)
      else encryptPairWith world.draw world.act pk bit
  let evk := origin ++ angleTableWord initial ++
    (List.finRange L).flatMap fun i => (transitions i).word id
  pure (encoding.encode world.pp p.lam (publicActionKeyWord id pk) evk (challenge.1 ++ challenge.2))

/-- The exact `Hᵇₖ` law. At `k=0` it is KeyGen and Enc with exact draws and actions. -/
noncomputable def levelledHybridLaw (p : Params) (L : ℕ) (D : GroupAction p.kappa)
    (encoding : LevelledViewEncoding) (k : ℕ) (bit : Bool) : PMF (List Bool) :=
  ProbComp.eval (sampleLevelledHybrid p L (exactHybridActions D) encoding k bit .unmodified)

/-- The capped law of the table-step preprocessor. The public description is wired into this
nonuniform reduction. -/
noncomputable def levelledLPNSimulation (p : Params) (L : ℕ) (D : GroupAction p.kappa)
    (M : ActMachine) (encoding : LevelledViewEncoding) (layer : Option (Fin L))
    (bit : Bool) (rows : List Bool) : PMF (List Bool) :=
  let step := (LevelledHybridStep.table (J := p.dictionaryList.length) layer).index
  ProbComp.eval (sampleLevelledHybrid p L (cappedHybridActions M p D D.pp) encoding step bit
    (.lpn layer rows))

/-- Extract the four point words from the action challenge at its fixed encoded widths. -/
def readLevelledActionTuple {b : ℕ} (D : GroupAction b) (word : List Bool) :
    List Bool × LevelledActionTuple :=
  let start := D.pp.length
  let point := fun i => (word.drop (start + i * D.pointBits)).take D.pointBits
  (word.take start, ⟨point 0, point 1, point 2, point 3⟩)

/-- One action reduction is either at a transition's dictionary pair or at the final challenge. -/
inductive LevelledActionStep (L J : ℕ) where
  | pair (layer : Fin L) (monomial : Fin J)
  | challenge

/-- Place an action step in the whole hybrid sequence. -/
def LevelledActionStep.toHybrid {L J : ℕ} : LevelledActionStep L J → LevelledHybridStep L J
  | .pair i j => .pair i j
  | .challenge => .challenge

/-- Insert the challenge tuple at the selected action step. -/
def LevelledActionStep.inject {L J : ℕ} (tuple : LevelledActionTuple) :
    LevelledActionStep L J → LevelledHybridInjection L J
  | .pair i j => .action i j tuple
  | .challenge => .challenge tuple

/-- The capped law of the GADH-step preprocessor on its encoded public description and points. -/
noncomputable def levelledGADHSimulation (p : Params) (L : ℕ) (D : GroupAction p.kappa)
    (M : ActMachine) (encoding : LevelledViewEncoding)
    (step : LevelledActionStep L p.dictionaryList.length) (bit : Bool)
    (challenge : List Bool) : PMF (List Bool) :=
  let (pp, tuple) := readLevelledActionTuple D challenge
  ProbComp.eval (sampleLevelledHybrid p L (cappedHybridActions M p D pp) encoding
    step.toHybrid.index bit (step.inject tuple))

/-- The ordinary scheme's actual public view, before any hybrid replacement. -/
noncomputable def levelledRealLaw (F : ActionFamily) (p : Params) (L : ℕ)
    (encoding : LevelledViewEncoding) (bit : Bool) : PMF (List Bool) :=
  (levelledScheme F p.δ p.α).indCPALawUsing encoding.encode p.lam L bit

/-- Prepare the adversary's fixed-width register for the selected view encoding. -/
def LevelledViewEncoding.input (encoding : LevelledViewEncoding) (A : QuantumTest)
    (word : List Bool) : List Bool :=
  match encoding with
  | .flat => word
  | .framed => QuantumTest.padInput A.inputQubits word

/-- The view fits the advertised classical input register. For the paper's fixed layout the
word has exactly the registered width. -/
def LevelledViewEncoding.Fits (encoding : LevelledViewEncoding) (A : QuantumTest)
    (law : PMF (List Bool)) : Prop :=
  match encoding with
  | .flat => ∀ w ∈ law.support, w.length = A.inputQubits
  | .framed => QuantumTest.Fits A.inputQubits law

/-- The adversary's success probability on the view law with its advice and input layout. -/
noncomputable def levelledAcceptance (encoding : LevelledViewEncoding) (A : QuantumTest)
    (law : PMF (List Bool)) : ℝ :=
  Pr[law.bind fun word => A.run (encoding.input A word)]

end LevelledHE.P2

end
