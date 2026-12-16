module

public import LevelledHE.Defs.G.Reversible
public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Probabilistic.PPT

/-! # The sampled, effective prime-order actions of Part II -/

@[expose] public section

namespace LevelledHE.G

open Cslib Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM (encUnary encSilentOption)
open scoped ENNReal

/-- Public data read from a description. These fields do not assert that Setup produces it. -/
structure DescriptionHeader where
  order : ℕ
  pointBits : ℕ
  baseWord : List Bool
  tapeBits : ℕ
  deriving DecidableEq

/-- The machine-facing encoding of the parsed public fields. -/
def DescriptionHeader.enc : DescriptionHeader ↪ List Bool :=
  (⟨fun x => (x.order, x.pointBits, x.baseWord, x.tapeBits), by
    intro a b h
    cases a
    cases b
    simpa using h⟩ : DescriptionHeader ↪ ℕ × ℕ × List Bool × ℕ).trans
    (encProd encNat (encProd encNat (encProd encBits encNat)))

/-- `Act` receives a raw public description, actor word and point word. -/
abbrev encActInput : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- The input to `Coh` is the public description and the supplied tape. -/
abbrev encCohInput : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- The per-call failure bound of `Act` and the bad-tape bound of `Coh`. -/
noncomputable def actionError (b : ℕ) : ℝ := 1 / (2 : ℝ) ^ (b ^ 2)

/-- The sampler's probability of failure, at bit length `b`. -/
noncomputable def setupError (b : ℕ) : ℝ := (2 : ℝ) ^ (-Real.sqrt b)

/-- The bound of `def:g-action`(a) at a given bit length. -/
def SetupBound (setup : ℕ → ProbComp (Option (List Bool))) (b : ℕ) : Prop :=
  (ProbComp.eval (setup b) none).toReal ≤ setupError b

/-- Every individually valid input of `Act` receives the correct point word with the stated
probability, allowing arbitrary erroneous outputs. -/
def ActBound {b : ℕ} (act : List Bool × List Bool × List Bool → ProbComp (List Bool))
    (D : GroupAction b) : Prop :=
  ∀ (a : D.Group) (x : D.Point),
    let law := ProbComp.eval (act (D.pp, D.groupWord a, D.pointWord x))
    1 - (law (D.pointWord (D.act a x))).toReal ≤ actionError b

/-- The error of `Coh` is the probability of a tape that fails the simultaneous condition. -/
def CohBound {b : ℕ} (coh : List Bool × List Bool → ReversibleCircuit) (tapeBits : ℕ)
    (D : GroupAction b) : Prop :=
  let law := ProbComp.eval (BitString.sampleList tapeBits)
  (law.toOuterMeasure {tape | ¬ (coh (D.pp, tape)).GoodFor D}).toReal ≤ actionError b

/-- `def:g-action`, paper-v3 prelims.tex at 42f397fa. The three algorithms take raw words.
The semantic description supplies the mathematical action indexed by a supported Setup word.
Setup uses P2's frame for the order, point width, base-point word and payload. An action can
use this format by reframing its description. `inspect` reads public data, including the tape
length, through a deterministic algorithm. The `inspect`, `Act` and `Coh` clocks are polynomial
in `b` on Setup-supported descriptions, with the prescribed operand widths for `Act` and `Coh`.
The `Act` clock covers all coins and all actor and point words of those widths (D5, L40).
The correctness specifications for `Act` and `Coh` concern valid actor and point encodings. -/
structure ActionFamily where
  setup : ℕ → ProbComp (Option (List Bool))
  inspect : List Bool → Option DescriptionHeader
  act : List Bool × List Bool × List Bool → ProbComp (List Bool)
  coh : List Bool × List Bool → ReversibleCircuit
  descriptionBits : ℕ → ℕ
  pointBits : ℕ → ℕ
  tapeBits : ℕ → ℕ
  description : (b : ℕ) → List Bool → Option (GroupAction b)
  descriptionSupport : ∀ b pp, some pp ∈ (ProbComp.eval (setup b)).support ↔
    ∃ D, description b pp = some D
  descriptionWord : ∀ b pp D, description b pp = some D → D.pp = pp
  descriptionWidth : ∀ b pp, some pp ∈ (ProbComp.eval (setup b)).support →
    pp.length = descriptionBits b
  pointWidth : ∀ b pp D, description b pp = some D → D.pointBits = pointBits b
  inspectSpec : ∀ b pp D, description b pp = some D →
    inspect pp = some ⟨D.order, D.pointBits, D.pointWord D.basePoint, tapeBits b⟩
  pointSize : PolynomiallyBounded pointBits
  tapeSize : PolynomiallyBounded tapeBits
  setupTime : ∃ P : Polynomial ℕ, TimedOn encUnary (encSilentOption encBits) setup
    (fun b : ℕ => {b}) (fun b _ => P.eval b)
  inspectTime : ∃ P : Polynomial ℕ,
    DetTimedOn encBits (encSilentOption DescriptionHeader.enc) inspect
      (fun b : ℕ => {pp | some pp ∈ (ProbComp.eval (setup b)).support}) (fun b _ => P.eval b)
  actTime : ∃ P : Polynomial ℕ, TimedOn encActInput encBits act
    (fun b : ℕ => {input | some input.1 ∈ (ProbComp.eval (setup b)).support ∧
      input.2.1.length = b ∧ input.2.2.length = pointBits b}) (fun b _ => P.eval b)
  cohTime : ∃ P : Polynomial ℕ, DetTimedOn encCohInput ReversibleCircuit.enc coh
    (fun b : ℕ => {input | some input.1 ∈ (ProbComp.eval (setup b)).support ∧
      input.2.length = tapeBits b}) (fun b _ => P.eval b)
  cohWellFormed : ∀ b pp D tape, description b pp = some D → tape.length = tapeBits b →
    (coh (pp, tape)).WellFormed (b + D.pointBits + D.pointBits)
  eventualSetupBound : ∀ᶠ b in Filter.atTop, SetupBound setup b
  eventualActBound : ∀ᶠ b in Filter.atTop,
    ∀ pp D, description b pp = some D → ActBound act D
  eventualCohBound : ∀ᶠ b in Filter.atTop,
    ∀ pp D, description b pp = some D → CohBound coh (tapeBits b) D

namespace ActionFamily

variable (F : ActionFamily)

/-- Mathematical validity of a raw word, defined through Setup's support. -/
def ValidWord (b : ℕ) (pp : List Bool) : Prop :=
  some pp ∈ (ProbComp.eval (F.setup b)).support

/-- A description is the semantic action assigned to its own word. -/
def ValidDescription {b : ℕ} (D : GroupAction b) : Prop := F.description b D.pp = some D

/-- Positive probability that setup returns a valid public word. -/
def SetupSucceeds (b : ℕ) : Prop := ∃ pp, F.ValidWord b pp

/-- The setup law conditioned on a successful sample. At a bit length with no supported
successful sample it returns `none`. -/
noncomputable def conditionedSetup (b : ℕ) : PMF (Option (List Bool)) :=
  OracleComp.totalConditionedSome (F.setup b)

/-- The chance of the explicit failure output in key generation's Setup. -/
noncomputable def setupFailure (b : ℕ) : ℝ≥0∞ := ProbComp.eval (F.setup b) none

/-- The three quantified error bounds of `def:g-action` at this bit length. -/
def BoundsHoldAt (b : ℕ) : Prop :=
  SetupBound F.setup b ∧
    (∀ D : GroupAction b, F.ValidDescription D → ActBound F.act D) ∧
    (∀ D : GroupAction b, F.ValidDescription D → CohBound F.coh (F.tapeBits b) D)

/-- The tape-fixed circuit works for every valid actor, point, and target simultaneously. -/
def GoodTape {b : ℕ} (D : GroupAction b) (tape : List Bool) : Prop :=
  tape.length = F.tapeBits b ∧ (F.coh (D.pp, tape)).GoodFor D

/-- Run the three-input classical action algorithm on raw strings. -/
def runAct (pp actor point : List Bool) : ProbComp (List Bool) := F.act (pp, actor, point)

/-- The classical tape replay in `def:g-closed-key`, also on raw strings. -/
def actWithTape (b width : ℕ) (pp tape actor point : List Bool) : List Bool :=
  (F.coh (pp, tape)).readTarget b width actor point

end ActionFamily
end LevelledHE.G
