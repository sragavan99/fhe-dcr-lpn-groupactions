module

public import LevelledHE.Defs.G.DDH
public import LevelledHE.Sanity.G.Action
public import LevelledHE.Sanity.P2.Assumptions

/-! Positive and negative support controls for the sampled-description games. -/

@[expose] public section

namespace LevelledHE.Sanity.G.DDH

open LevelledHE.G Cslib Cslib.Probability
open LevelledHE.Sanity.G.Action (two)

/-- The exact input order is public description, origin, and three translated points. -/
theorem ddh_word : encodeDDH two 0 0 0 1 =
    two.pp ++ [false, true, false, true, false, true, true, true] := rfl

/-- A non-base origin is legal. An inconsistent last point is in the random law only. -/
theorem ddh_origin_and_last_point :
    encodeDDH two 1 0 0 1 ∈ (ddhRealAt two).support ∧
    encodeDDH two 0 0 0 1 ∈ (ddhRandomAt two).support ∧
    encodeDDH two 0 0 0 1 ∉ (ddhRealAt two).support :=
  ⟨LevelledHE.Sanity.P2.Assumptions.gadh_nonbase_origin,
    LevelledHE.Sanity.P2.Assumptions.gadh_independent_fourth⟩

noncomputable def mixedSetup : ProbComp (Option (List Bool)) :=
  (fun b : Bool => if b then some two.pp else none) <$> ProbComp.uniform Bool

/-- The raw sampler can fail in the toy instance. Conditioning retains its successful word
and excludes the failed draw. This uses the actual conditioned Setup wrapper. -/
theorem conditioned_success (F : ActionFamily) (h : F.setup 2 = mixedSetup) :
    some two.pp ∈ (F.conditionedSetup 2).support ∧ none ∉ (F.conditionedSetup 2).support := by
  have hs : some two.pp ∈ (ProbComp.eval mixedSetup).support := by
    rw [mixedSetup, ProbComp.eval_map]
    apply (PMF.mem_support_map_iff _ _ _).2
    refine ⟨true, ?_, rfl⟩
    simp
  have hgood : ∃ o ∈ {o : Option (List Bool) | o.isSome = true},
      o ∈ (ProbComp.eval mixedSetup).support := ⟨some two.pp, rfl, hs⟩
  rw [ActionFamily.conditionedSetup, h, OracleComp.totalConditionedSome_of_exists mixedSetup hgood,
    OracleComp.conditionedSome, PMF.support_filter]
  exact ⟨⟨rfl, hs⟩, fun hnone => Bool.noConfusion hnone.1⟩

/-- Once the sampled description is fixed, both outer games use that description's tuple law. -/
theorem fixed_setup_laws (F : ActionFamily) (setup : F.conditionedSetup 2 = PMF.pure (some two.pp))
    (semantics : F.ValidDescription two) : ddhReal F 2 = ddhRealAt two ∧
    ddhRandom F 2 = ddhRandomAt two := by
  unfold ActionFamily.ValidDescription at semantics
  constructor <;> simp [ddhReal, ddhRandom, setup, semantics]

/-- Four point fields are charged in the input register and the continuous exponent is `b^εA`. -/
theorem quantitative_parameters (F : ActionFamily) (pp : F.descriptionBits 2 = two.pp.length)
    (points : F.pointBits 2 = 2) : ddhInputWidth F 2 = two.pp.length + 8 ∧
    ddhExponent 3 2 = 9 ∧ ¬ DDHAssumption F 0 ∧ ¬ PointwiseDDH F 0 := by
  norm_num [ddhInputWidth, pp, points, ddhExponent, DDHAssumption, PointwiseDDH]

end LevelledHE.Sanity.G.DDH
