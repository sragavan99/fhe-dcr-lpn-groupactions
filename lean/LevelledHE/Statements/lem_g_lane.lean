module

public import LevelledHE.Defs.G.LaneLaw
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Probability
open P2 (PointPair bitNat groupTurns equatorialDensity)

/-- `lem:g-lane`, paper-v3 g_read.tex at 42f397fa. Part (a) is the read of the standalone
lane formed from a perturbed equatorial state, with loss `π · (|ζ| + 2^-15 + 2^-13)`
in addition to the sampling error. Part (b) uses coefficients `ψ_k` in the composed Phase
and lane procedure, with exact action, the fresh-tape implementation, and every fixed
schedule at the paper's per-call precision (L38, L41). The local transfer bound is for
the controller record and lane output. Coherent action is the only primitive (`OnlyAction`),
with supported inputs on positive-probability exact branches (`SupportedCalls`) and at most
`phaseTrialCap J v` action calls on any branch (`maxOperations true`). -/
def lem_g_lane : Prop :=
  (∀ (p : Grid), 1 ≤ p.b → ∀ (D : GroupAction p.b) (actor header : D.Group) (bit : Bool)
    (φ ζ : ℝ) (period : ℤ),
    φ = groupTurns (header * actor) + (bitNat bit : ℝ) / 2 + ζ + period →
    3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15 + 1 / (2 : ℝ) ^ 13) -
        actionError p.b * p.primes.sum ≤
      laneReadProbability (formLaneLaw p D header (equatorialDensity φ)) actor.val bit) ∧
  ∀ (p : Grid) (F : ActionFamily) (D : GroupAction p.b),
    F.ValidDescription D → CohBound F.coh (F.tapeBits p.b) D →
    ∀ (J v m : ℕ), 1 ≤ J → 2 ≤ v → J ≤ 2 ^ v → v ^ 4 + 8 ≤ p.b → m ≤ J →
      2 ^ 14 * J ≤ D.order → actionError p.b * p.primes.sum ≤ 1 / 1000 →
    ∀ (actor : D.Group) (bit : Bool)
      (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool) (coefficients : Fin m → ℚ),
      (∀ k, HasHiddenShift D (pairs k) (actor + (bitNat (bits k) : D.Group))) →
      (∀ k, 0 ≤ coefficients k ∧ coefficients k < 1) →
      distToInt (phaseTarget coefficients bits - (bitNat bit : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20 →
      let terms := List.ofFn fun k => (pairs k, coefficients k)
      let proc := phaseLaneProcedure p D J v terms
      let run := fun s => G.Procedure.runWithSchedule D s proc
      let read := fun s => laneReadProbability ((run s).map Prod.snd) actor.val bit
      let actual := FixedSchedule.ofCoh F p.b D.pointBits D.pp (F.tapeBits p.b)
      let lower : ℝ := 3 / 4 - 289 * Real.pi / (2 : ℝ) ^ 20 - 6 / 1000
      G.Program.OnlyAction proc.program ∧
      proc.program.SupportedCalls D.toGroupAction proc.initialState ∧
      proc.program.maxOperations true ≤ phaseTrialCap J v ∧
      (∀ s : FixedSchedule p.b D.pointBits,
        (run s).map Prod.snd = (phaseOutputLaw D s J v terms).bind fun (header, qubit) =>
          match header with
          | none => PMF.pure (zeroLane p)
          | some header => formLaneLaw p D header qubit) ∧
      (∀ (s : FixedSchedule p.b D.pointBits) (ε : ℝ),
        s.HasError (D := D) ε →
          CloseTo (run .exact) (run s) (ENNReal.ofReal ((phaseTrialCap J v : ℝ) * ε))) ∧
      74 / 100 < lower ∧ lower ≤ read .exact ∧ lower ≤ read actual ∧
      ∀ s : FixedSchedule p.b D.pointBits,
        s.HasError (D := D) (actionError p.b) → lower ≤ read s

end LevelledHE.Statements
