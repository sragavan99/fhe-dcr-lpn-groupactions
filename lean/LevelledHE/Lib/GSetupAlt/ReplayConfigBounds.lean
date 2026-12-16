module

public import LevelledHE.Lib.GSetupAlt.ReplayWidths
public import LevelledHE.Lib.GSecurity.ReplaySimulation

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Cslib.Encoding Filter G GSecurity
open Turing.MultiTapeTM

private theorem replayConfig_length_le (x : ReplayConfig) :
    (encReplayConfig x).length ≤
      32 * (x.descriptionWidth + x.pointWidth + x.outputWidth + x.inspectFuel + x.actFuel +
        x.actorBits + x.depth + x.target + x.cut + ((encList (encList encNat)) x.dictionary).length + 1) := by
  simp only [encReplayConfig, length_encProd, encUnary_apply, List.length_replicate, Turing.MultiTapeTM.encBool_apply,
    List.length_singleton, ReplayConfig.descriptionWidth, ReplayConfig.pointWidth, ReplayConfig.outputWidth,
    ReplayConfig.inspectFuel, ReplayConfig.actFuel, ReplayConfig.actorBits, ReplayConfig.depth,
    ReplayConfig.target, ReplayConfig.cut, ReplayConfig.dictionary]
  omega

private def replayConfigLengthBudget (F : ActionFamily) (p : Params) (L inspectFuel actFuel : ℕ) : ℕ :=
  32 * (F.descriptionBits p.b + F.pointBits p.b +
    (2 * levelledViewWidth L p.dictionaryList.length (F.descriptionBits p.b) (F.pointBits p.b) + 1) +
    inspectFuel + actFuel + p.b + L + L + L * p.dictionaryList.length +
    p.dictionaryList.length * (2 * (p.b * (2 * p.b + 1)) + 1) + 1)

private theorem replayConfigAt_length_le (F : ActionFamily) (p : Params) (L inspectFuel actFuel : ℕ)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) :
    (encReplayConfig (replayConfigAt F p L inspectFuel actFuel step bit)).length ≤
      replayConfigLengthBudget F p L inspectFuel actFuel := by
  have h := replayConfig_length_le (replayConfigAt F p L inspectFuel actFuel step bit)
  have htarget : step.targetLevel.val ≤ L := Nat.le_of_lt_succ step.targetLevel.isLt
  have hcut := hybridStep_index_le step
  have hdict := dictionaryIndexWords_length_le p.dictionaryList
  change ((encList (encList encNat)) (replayDictionary p)).length ≤
    p.dictionaryList.length * (2 * (p.b * (2 * p.b + 1)) + 1) at hdict
  dsimp only [replayConfigAt, ReplayConfig.descriptionWidth, ReplayConfig.pointWidth, ReplayConfig.outputWidth,
    ReplayConfig.inspectFuel, ReplayConfig.actFuel, ReplayConfig.actorBits, ReplayConfig.depth,
    ReplayConfig.target, ReplayConfig.cut, ReplayConfig.dictionary] at h
  exact h.trans (by unfold replayConfigLengthBudget; omega)

/-- One polynomial bounds the entire encoded replay configuration, uniformly over the
hybrid position and challenge bit. The two clock polynomials run in the action bit length. -/
theorem replayConfigAt_length_le_polynomial (F : ActionFamily) (depths : ℕ → ℕ)
    (hdepths : PolynomiallyBounded depths) (Pi Pa : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ᶠ lam in atTop,
      ∀ (step : LevelledHybridStep (depths lam) (G.params lam).dictionaryList.length) (bit : Bool),
        (encReplayConfig (replayConfigAt F (G.params lam) (depths lam)
          (Pi.eval (G.params lam).b) (Pa.eval (G.params lam).b) step bit)).length ≤ P.eval lam := by
  let budget := fun lam => replayConfigLengthBudget F (G.params lam) (depths lam)
    (Pi.eval (G.params lam).b) (Pa.eval (G.params lam).b)
  have hb := GSetup.params_b_polynomiallyBounded
  have hJ := paramsDictionaryLength_polynomiallyBounded
  have hDp := paramsDescriptionWidth_polynomiallyBounded F
  have hWp := paramsPointWidth_polynomiallyBounded F
  have hout := framedLevelledViewWidth_polynomiallyBounded F hdepths
  have hbudget : PolynomiallyBounded budget := by
    dsimp only [budget, replayConfigLengthBudget]
    fun_prop
  obtain ⟨P, hP⟩ := hbudget.exists_polynomial_le
  refine ⟨P, Eventually.of_forall fun lam step bit => ?_⟩
  exact (replayConfigAt_length_le F _ _ _ _ step bit).trans (hP lam).2

/-- One polynomial bounds the sampler's output width uniformly at every hybrid step. -/
theorem replayConfigAt_outputWidth_le_polynomial (F : ActionFamily) (depths : ℕ → ℕ)
    (hdepths : PolynomiallyBounded depths) (Pi Pa : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ lam
      (step : LevelledHybridStep (depths lam) (G.params lam).dictionaryList.length) (bit : Bool),
        (replayConfigAt F (G.params lam) (depths lam)
          (Pi.eval (G.params lam).b) (Pa.eval (G.params lam).b) step bit).outputWidth ≤ P.eval lam := by
  obtain ⟨P, hP⟩ := (framedLevelledViewWidth_polynomiallyBounded F hdepths).exists_polynomial_le
  exact ⟨P, fun lam _ _ => (hP lam).2⟩

end LevelledHE.Lib.GSetupAlt

end
