module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Defs.P2.Assumptions

/-! # Uniform-origin action DDH with a freshly sampled description -/

@[expose] public section

namespace LevelledHE.G

open P2

/-- The DDH test receives, in order, the fixed-width description and four canonical point
words. There is no extra security-parameter field in this quantitative game. -/
abbrev encodeDDH {b : ℕ} (D : GroupAction b) (x A B Z : D.Point) : List Bool :=
  P2.encodeGADH D.toGroupAction x A B Z

/-- The common input width for all successful descriptions at bit length `b`. -/
def ddhInputWidth (F : ActionFamily) (b : ℕ) : ℕ := F.descriptionBits b + 4 * F.pointBits b

/-- The real tuple at a particular description. The origin and the two actors are uniform
and independent, and the last point uses the sum of the actors. -/
noncomputable abbrev ddhRealAt {b : ℕ} (D : GroupAction b) : PMF (List Bool) :=
  P2.gadhReal D.toGroupAction

/-- The random tuple at a particular description. The third actor is fresh and independent. -/
noncomputable abbrev ddhRandomAt {b : ℕ} (D : GroupAction b) : PMF (List Bool) :=
  P2.gadhRandom D.toGroupAction

/-- The real challenge with Setup conditioned on success. When Setup never succeeds the
law is a fixed word, outside the domain of the assumption. -/
noncomputable def ddhReal (F : ActionFamily) (b : ℕ) : PMF (List Bool) :=
  (F.conditionedSetup b).bind fun pp =>
    match pp.bind (F.description b) with
    | some D => ddhRealAt D
    | none => PMF.pure []

/-- The random challenge with the same success-conditioned Setup law. -/
noncomputable def ddhRandom (F : ActionFamily) (b : ℕ) : PMF (List Bool) :=
  (F.conditionedSetup b).bind fun pp =>
    match pp.bind (F.description b) with
    | some D => ddhRandomAt D
    | none => PMF.pure []

/-- The exponent of the size and inverse-advantage bounds of `asm:g-ddh`. -/
noncomputable def ddhExponent (b : ℕ) (εA : ℝ) : ℝ := (b : ℝ) ^ εA

/-- `asm:g-ddh`, paper-v3 prelims.tex at 42f397fa. There is one eventual threshold over `b`
for a fixed positive exponent. One advised test is chosen before the description and the
tuple are drawn. It receives the exact common-width word, with its advice qubits counted.
The explicit `SetupSucceeds` conjunct follows eventually from `ActionFamily.eventualSetupBound`,
since the probability of failure is eventually bounded strictly below one.
Under D7 (L37, L60), translating guards on zero to the paper's guards on one costs at most a
factor of 14 in size. The paper's assumption at any exponent `εA' > εA` implies this assumption
at `εA` by absorbing that factor into the eventual size budget and using its smaller advantage
bound. -/
def DDHAssumption (F : ActionFamily) (εA : ℝ) : Prop :=
  0 < εA ∧ ∀ᶠ b in Filter.atTop,
    F.SetupSucceeds b ∧ ∀ A : QuantumTest,
      A.inputQubits = ddhInputWidth F b → (A.size : ℝ) ≤ 2 ^ ddhExponent b εA →
      (A.advantage (ddhReal F b) (ddhRandom F b) : ℝ) ≤ 2 ^ (-ddhExponent b εA)

/-- The pointwise form of `asm:g-ddh` in `rem:g-published-pp`. Here the test and its advice
may depend on the supported description. The threshold is still uniform over descriptions.
As for `DDHAssumption`, the Setup bound implies `SetupSucceeds` eventually. The factor of at most
14 in size from D7's guards gives this Lean assumption at `εA` from the paper's pointwise
assumption at any `εA' > εA`. -/
def PointwiseDDH (F : ActionFamily) (εA : ℝ) : Prop :=
  0 < εA ∧ ∀ᶠ b in Filter.atTop,
    F.SetupSucceeds b ∧ ∀ D : GroupAction b, F.ValidDescription D → ∀ A : QuantumTest,
      A.inputQubits = ddhInputWidth F b → (A.size : ℝ) ≤ 2 ^ ddhExponent b εA →
      (A.advantage (ddhRealAt D) (ddhRandomAt D) : ℝ) ≤ 2 ^ (-ddhExponent b εA)

end LevelledHE.G
