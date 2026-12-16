module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Sanity.G.Action
public import Mathlib.Tactic.NormNum.RealSqrt

/-! Setup, raw action and tape behavior at small public descriptions. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Family

open LevelledHE.G Cslib Cslib.Encoding Cslib.Probability
open LevelledHE.Sanity.G.Action (two tapeCircuit dirtyTapeCircuit tape_quality)
open scoped ENNReal

/-- A header encodes a separate point width and tape width. The provider sees the raw word. -/
theorem action_encodings :
    DescriptionHeader.enc ⟨2, 2, [false, true], 3⟩ =
      encProd encNat (encProd encNat (encProd encBits encNat)) (2, 2, [false, true], 3) ∧
    DescriptionHeader.enc ⟨2, 2, [false, true], 3⟩ ≠ DescriptionHeader.enc ⟨2, 3, [false, true], 2⟩ ∧
    encActInput (two.pp, [true, false], [false, true]) ≠ encActInput (two.pp, [false, true], [true, false]) ∧
    encCohInput (two.pp, [true]) ≠ encCohInput ([true], two.pp) := by decide

/-- Setup's exponent is the square root. Act and Coh use the square. -/
theorem small_error_bounds : actionError 2 = 1 / 16 ∧ setupError 4 = 1 / 4 := by
  constructor
  · norm_num [actionError]
  · rw [setupError, show Real.sqrt ((4 : ℕ) : ℝ) = 2 by norm_num]
    norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- A sampler that always succeeds satisfies the bound, while certain failure does not. -/
theorem setup_bound_control : SetupBound (fun _ => pure (some two.pp)) 4 ∧
    ¬ SetupBound (fun _ => pure none) 4 := by
  constructor <;> rw [SetupBound, small_error_bounds.2] <;> norm_num

def exactAct (input : List Bool × List Bool × List Bool) : ProbComp (List Bool) :=
  pure (tapeCircuit.readTarget 2 2 input.2.1 input.2.2)

/-- Correctness is pointwise in the valid actor and point. A constant base-point answer
fails at a translation that moves the point. -/
theorem classical_action_control : ActBound exactAct two ∧
    ¬ ActBound (fun _ => pure (two.pointWord 0)) two := by
  constructor
  · have outputs : ∀ (a : two.Group) (x : two.Point),
        tapeCircuit.readTarget 2 2 (two.groupWord a) (two.pointWord x) =
          two.pointWord (two.act a x) := by decide +kernel
    intro a x
    rw [exactAct, outputs, small_error_bounds.1]
    norm_num
  · intro correct
    have bound := correct 1 0
    change 1 - (ProbComp.eval (pure [false, true]) [true, true]).toReal ≤ actionError 2 at bound
    rw [small_error_bounds.1] at bound
    norm_num at bound

/-- Failing to restore work bits is a bad tape, even when the classical target is correct. -/
theorem tape_bound_control : CohBound (fun _ => tapeCircuit) 0 two ∧
    ¬ CohBound (fun _ => dirtyTapeCircuit) 0 two := by
  have good : {tape : List Bool | ¬ tapeCircuit.GoodFor two} = ∅ := by
    simp [tape_quality.1]
  have dirty : {tape : List Bool | ¬ dirtyTapeCircuit.GoodFor two} = Set.univ := by
    simp [tape_quality.2]
  constructor <;> unfold CohBound <;> rw [small_error_bounds.1]
  · rw [good]
    norm_num
  · rw [dirty]
    norm_num

/-- Setup support governs validity. The mass of the explicit failure tag is measured before
conditioning. This checks a pure success and a pure failure, with all other parameters arbitrary. -/
theorem sampler_domains (F : ActionFamily)
    (success : F.setup 2 = pure (some two.pp)) (failure : F.setup 1 = pure none) :
    F.ValidWord 2 two.pp ∧ F.SetupSucceeds 2 ∧ F.setupFailure 2 = 0 ∧
      ¬ F.SetupSucceeds 1 ∧ F.setupFailure 1 = 1 ∧ F.conditionedSetup 1 = PMF.pure none := by
  have valid : F.ValidWord 2 two.pp := by simp [ActionFamily.ValidWord, success]
  refine ⟨valid, ⟨two.pp, valid⟩, ?_, ?_, ?_, ?_⟩
  · simp [ActionFamily.setupFailure, success]
  · simp [ActionFamily.SetupSucceeds, ActionFamily.ValidWord, failure]
  · simp [ActionFamily.setupFailure, failure]
  · rw [ActionFamily.conditionedSetup, failure]
    apply OracleComp.totalConditionedSome_of_not_exists
    simp

/-- The replay uses the supplied tape, which is available to the caller as a classical word. -/
theorem tape_replay (F : ActionFamily) (good : F.coh (two.pp, [true]) = tapeCircuit)
    (other : F.coh (two.pp, [false]) = ⟨0, []⟩) (width : F.tapeBits 2 = 1) :
    F.GoodTape two [true] ∧ ¬ F.GoodTape two [true, false] ∧
    F.actWithTape 2 2 two.pp [true] [true, false] [false, true] = [true, true] ∧
    F.actWithTape 2 2 two.pp [false] [true, false] [false, true] = [false, false] := by
  simp [ActionFamily.GoodTape, ActionFamily.actWithTape, width, good, other, tape_quality.1]
  exact ⟨rfl, rfl⟩

/-- The raw wrapper threads the public word, actor and point in the distinct argument positions. -/
theorem act_wrapper (F : ActionFamily)
    (output : F.act (two.pp, [true, false], [false, true]) = pure [true, true]) :
    ProbComp.eval (F.runAct two.pp [true, false] [false, true]) = PMF.pure [true, true] := by
  simp [ActionFamily.runAct, output]

/-- Model clauses remain separated: good setup and correct Act do not imply correct Coh. -/
theorem all_action_bounds (F : ActionFamily) (setup : SetupBound F.setup 2)
    (act : ∀ D : GroupAction 2, F.ValidDescription D → ActBound F.act D)
    (tape : ∀ D : GroupAction 2, F.ValidDescription D → CohBound F.coh (F.tapeBits 2) D) :
    F.BoundsHoldAt 2 := ⟨setup, act, tape⟩

theorem missing_tape_bound (F : ActionFamily) (valid : F.ValidDescription two)
    (bad : ¬ CohBound F.coh (F.tapeBits 2) two) : ¬ F.BoundsHoldAt 2 :=
  fun bounds => bad (bounds.2.2 two valid)

end LevelledHE.Sanity.G.Family
