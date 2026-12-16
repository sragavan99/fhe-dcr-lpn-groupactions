module

public import LevelledHE.Defs.G.DDH
public import LevelledHE.Defs.G.LevelledClassical
public import LevelledHE.Defs.P2.LevelledReduction

/-! # The reverse-level DDH hybrids of `g_levelled.tex` -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Probability

/-- One pair replacement at the indicated transition, or the last challenge replacement. -/
inductive LevelledHybridStep (L J : ℕ) where
  | pair (layer : Fin L) (monomial : Fin J)
  | challenge
  deriving DecidableEq

/-- The zero-based position of the replacement. Levels run backwards and each dictionary
runs forwards. `index` replacements have been made immediately before this step. -/
def LevelledHybridStep.index {L J : ℕ} : LevelledHybridStep L J → ℕ
  | .pair i j => (L - (i.val + 1)) * J + j.val
  | .challenge => L * J

/-- The level whose origin and translate are supplied by this DDH challenge. -/
def LevelledHybridStep.targetLevel {L J : ℕ} : LevelledHybridStep L J → Fin (L + 1)
  | .pair i _ => i.succ
  | .challenge => 0

/-- The number of replacements, including the challenge. The implementation enumerates the
dictionary list whose length is `J` in `def:g-params`. -/
def levelledHybridCount (p : Params) (L : ℕ) : ℕ := L * p.dictionaryList.length + 1

/-- The supplied DDH tuple, with `(x,y)` at the targeted level and `(x′,y′)` at its step. -/
structure LevelledHybridInput (L J : ℕ) (X : Type) where
  step : LevelledHybridStep L J
  levelPoints : P2.PointPair X
  challengePoints : P2.PointPair X

/-- Sample a view after `cut` replacements. In a reduction `cut` is the targeted step's
index. Then every pair of the following level that would use the targeted secret has already
been replaced; the zero placeholder is never used as a secret by a sample of the reduction. -/
noncomputable def sampleLevelledHybrid {X : Type} (p : Params) (L : ℕ) (M : LevelledActions X)
    (pp : List Bool) (encode : X → List Bool) (cut : ℕ) (bit : Bool)
    (injection : Option (LevelledHybridInput L p.dictionaryList.length X)) :
    ProbComp (List Bool) := do
  let levels ← OracleComp.pi fun i : Fin (L + 1) =>
    match injection with
    | some supplied =>
      if i = supplied.step.targetLevel then pure (0, supplied.levelPoints) else M.level
    | none => M.level
  let replacement := fun (step : LevelledHybridStep L p.dictionaryList.length)
      (message : Bool) (publicPoints : P2.PointPair X) => do
    if step.index < cut then
      let x ← M.point
      let y ← M.point
      pure (x, y)
    else
      match injection.filter (fun supplied => decide (supplied.step = step)) with
      | some supplied =>
        let y ← M.act (P2.bitNat message % M.order) supplied.challengePoints.2
        pure (supplied.challengePoints.1, y)
      | none => M.pair publicPoints message
  let pairs ← OracleComp.pi fun i : Fin L =>
    OracleComp.pi fun j : Fin p.dictionaryList.length =>
      let monomial := p.dictionaryList.get j
      let message := monomialBit (levels i.castSucc).1 monomial
      replacement (.pair i j) message (levels i.succ).2
  let xy := (levels 0).2
  let ciphertext ← replacement .challenge bit xy
  let key : LevelledKeyData L p.dictionaryList.length X := ⟨fun i => (levels i).2, pairs⟩
  pure (quantumINDCPAWord (levelledPublicKeyWord pp encode xy) (levelledEvalKeyWord pp encode key)
    (encode ciphertext.1 ++ encode ciphertext.2))

/-- The exact `𝖧𝗒𝖻^μ_k` law at a fixed description. In the initial hybrid every pair is an
ordinary action pair with exact draws and actions. -/
noncomputable def levelledHybridLaw (p : Params) (L : ℕ) (D : GroupAction p.b)
    (cut : ℕ) (bit : Bool) : PMF (List Bool) :=
  ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D) D.pp D.pointWord cut bit none)

/-- The actual view conditioned on a successful setup, with a common fallback for an empty
conditioning domain. -/
noncomputable def levelledConditionedView (F : ActionFamily) (p : Params) (L : ℕ) (bit : Bool) :
    PMF (List Bool) :=
  (F.conditionedSetup p.b).bind fun
    | none => PMF.pure (quantumINDCPAWord [] [] [])
    | some pp => levelledINDCPALawWithDescription F p L pp bit

/-- The exact hybrid with the same success-conditioned description law as the DDH game. -/
noncomputable def levelledAveragedHybrid (F : ActionFamily) (p : Params) (L cut : ℕ) (bit : Bool) :
    PMF (List Bool) :=
  (F.conditionedSetup p.b).bind fun desc =>
    match desc.bind (F.description p.b) with
    | none => PMF.pure (quantumINDCPAWord [] [] [])
    | some D => levelledHybridLaw p L D cut bit

/-- The reduction's capped preprocessor for a fixed step and plaintext bit. The incoming
description determines the action, and the four incoming point words are read by width. -/
noncomputable def levelledDDHSimulation (F : ActionFamily) (p : Params) (L : ℕ)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) (input : List Bool) :
    PMF (List Bool) :=
  let start := F.descriptionBits p.b
  let width := F.pointBits p.b
  let pp := input.take start
  let point := fun i => (input.drop (start + i * width)).take width
  match F.inspect pp with
  | none => PMF.pure (quantumINDCPAWord [] [] [])
  | some desc =>
    let M := cappedLevelledActions F p.b pp desc.order desc.pointBits desc.baseWord
    let injection := some (LevelledHybridInput.mk step (point 0, point 1) (point 2, point 3))
    ProbComp.eval (sampleLevelledHybrid p L M pp id step.index bit injection)

end LevelledHE.G
