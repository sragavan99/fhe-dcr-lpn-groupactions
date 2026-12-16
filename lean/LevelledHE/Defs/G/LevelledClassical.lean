module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Defs.G.LevelledKeys
public import LevelledHE.Defs.G.Scheme

/-! # Classical KeyGen and Enc of `cons:g-levelled` -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability

/-- The capped draws and raw Act calls after a description is supplied. Each action call
uses fresh coins and falls back to the base-point word if its output has the wrong length. -/
noncomputable def cappedLevelledActions (F : ActionFamily) (b : ℕ) (pp : List Bool)
    (order width : ℕ) (basePoint : List Bool) : LevelledActions (List Bool) where
  order := order
  basePoint := basePoint
  draw := drawActor b order
  act := fun actor point => do
    let output ← F.runAct pp (writeBits b actor) point
    pure (if output.length = width then output else basePoint)

/-- Key generation given a published description, with the same coins and actions as the
successful Setup branch. If the description cannot be read, return the usual failure keys. -/
noncomputable def levelledKeyGenWithDescription (F : ActionFamily) (p : Params) (L : ℕ)
    (pp : List Bool) : ProbComp P2.QuantumKeys :=
  match F.inspect pp with
  | none => pure (levelledFailureKeys p.b)
  | some desc => do
    let (secrets, key) ← sampleLevelledKey p.grid L
      (cappedLevelledActions F p.b pp desc.order desc.pointBits desc.baseWord)
    pure (levelledKeyWords p.b pp id key (secrets (Fin.last L)))

/-- Sample the public description once in KeyGen. The depth input remains outside Enc and Dec. -/
noncomputable def levelledKeyGen (F : ActionFamily) (p : Params) (L : ℕ) :
    ProbComp P2.QuantumKeys := do
  match ← F.setup p.b with
  | none => pure (levelledFailureKeys p.b)
  | some pp => levelledKeyGenWithDescription F p L pp

/-- Encryption is one capped actor draw and two independently randomized calls to Act on the
public-key points. The empty public key and other malformed public keys return `⊥`. -/
noncomputable def levelledEnc (F : ActionFamily) (p : Params) (pk : List Bool) (bit : Bool) :
    ProbComp (List Bool) :=
  match readLevelledPublicKey p.b pk with
  | none => pure []
  | some (pp, desc, points) => do
    let pair ← (cappedLevelledActions F p.b pp desc.order desc.pointBits desc.basePoint).pair
      points bit
    pure (pair.1 ++ pair.2)

/-- The actual IND-CPA experiment if the description is published in advance
(`rem:g-published-pp`). -/
noncomputable def levelledINDCPALawWithDescription (F : ActionFamily) (p : Params) (L : ℕ)
    (pp : List Bool) (bit : Bool) : PMF (List Bool) :=
  (ProbComp.eval (levelledKeyGenWithDescription F p L pp)).bind fun key =>
    (ProbComp.eval (levelledEnc F p key.publicKey bit)).map fun ciphertext =>
      quantumINDCPAWord key.publicKey key.evalKey ciphertext

/-- The IND-CPA view of the actual scheme, including the common Setup failure branch. -/
noncomputable def levelledINDCPALaw (F : ActionFamily) (p : Params) (L : ℕ) (bit : Bool) :
    PMF (List Bool) :=
  (ProbComp.eval (levelledKeyGen F p L)).bind fun key =>
    (ProbComp.eval (levelledEnc F p key.publicKey bit)).map fun ciphertext =>
      quantumINDCPAWord key.publicKey key.evalKey ciphertext

/-- The upper bound on the total number of capped draws and action calls for KeyGen and
`inputs` fresh encryptions. For security `inputs = 1`, giving the paper's `Ξ`. -/
def levelledSamplingCalls (p : Params) (L inputs : ℕ) : ℕ :=
  4 * ((L + 1) * (p.J + 1) + inputs)

/-- The paper's real-to-ideal sampling allowance per view or reduction. -/
noncomputable def levelledSamplingError (p : Params) (L : ℕ) : ℝ :=
  levelledSamplingCalls p L 1 * actionError p.b

end LevelledHE.G
