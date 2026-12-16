module

public import LevelledHE.Statements.lem_g_lane
public import LevelledHE.Proofs.lem_g_phase
public import LevelledHE.Lib.GInfra.Precision
public import LevelledHE.Lib.GRead.LaneComposition
public import LevelledHE.Lib.GRead.LaneBound
public import LevelledHE.Lib.GRead.LaneMixture
public import LevelledHE.Lib.GSetup.ScheduleHybrid
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace LevelledHE

open G Lib.GRead Lib.GInfra Lib.GTransition Cslib.Probability
open P2 (PointPair bitNat groupTurns equatorialDensity)

private theorem laneReadProbability_sub_le {p : Grid} {μ ν : PMF (Lane p)} {ε : ℝ}
    (hε : 0 ≤ ε) (h : CloseTo μ ν (ENNReal.ofReal ε)) (actor : ℕ) (bit : Bool) :
    laneReadProbability μ actor bit - ε ≤ laneReadProbability ν actor bit := by
  let read := fun lane : Lane p => lane.read actor == bit
  have hp := h.map read ({true} : Set Bool)
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hp
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) hp
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at hr
  exact sub_le_iff_le_add.mpr hr

/-- The standalone lane read bound, following the first-grid, CRT, stochastic rounding and
measurement paragraphs of `lem:g-lane(a)` in `g_read.tex`. -/
private theorem standalone_lane_read_bound (p : Grid) (hb : 1 ≤ p.b)
    (D : GroupAction p.b) (actor header : D.Group) (bit : Bool)
    (φ ζ : ℝ) (period : ℤ)
    (hφ : φ = groupTurns (header * actor) + (bitNat bit : ℝ) / 2 + ζ + period) :
    3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15 + 1 / (2 : ℝ) ^ 13) -
        actionError p.b * p.primes.sum ≤
      laneReadProbability (formLaneLaw p D header (equatorialDensity φ)) actor.val bit := by
  have hε : 0 ≤ actionError p.b * p.primes.sum := by
    unfold actionError
    positivity
  exact (sub_le_sub_right (idealLane_read_bound p hb D actor header bit φ ζ period hφ) _).trans
    (laneReadProbability_sub_le hε (formLaneLaw_closeTo_idealLaneLaw p D header (equatorialDensity φ)).symm
      actor.val bit)

private theorem phaseLane_good_component (p : Grid) (D : GroupAction p.b)
    (J : ℕ) (hJ : 1 ≤ J) (hb : 1 ≤ p.b) (horder : 2 ^ 14 * J ≤ D.order)
    (hsampling : actionError p.b * p.primes.sum ≤ 1 / 1000)
    (actor header : D.Group) (bit : Bool) (target φ ζ : ℝ) (period : ℤ)
    (htarget : distToInt (target - (bitNat bit : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20)
    (hζ : |ζ| ≤ phaseTolerance J D.order)
    (hφ : φ = groupTurns (header * actor) + target + ζ + period) :
    3 / 4 - 289 * Real.pi / (2 : ℝ) ^ 20 - 1 / 1000 ≤
      laneReadProbability (formLaneLaw p D header (equatorialDensity φ)) actor.val bit := by
  let n : ℤ := round (target - (bitNat bit : ℝ) / 2)
  let δ := target - (bitNat bit : ℝ) / 2 - n
  have hn : |δ| ≤ 1 / (2 : ℝ) ^ 20 := htarget
  have horder' : (2 : ℝ) ^ 14 * J ≤ D.order := by exact_mod_cast horder
  have hD : 0 < (D.order : ℝ) := lt_of_lt_of_le (by positivity) horder'
  have hdiv : (J : ℝ) / D.order ≤ 1 / (2 : ℝ) ^ 14 := by
    apply (div_le_div_iff₀ hD (by positivity)).2
    linarith only [horder']
  have habs : |δ + ζ| ≤ 1 / (2 : ℝ) ^ 20 + 1 / (2 : ℝ) ^ 13 := by
    refine (abs_add_le _ _).trans (add_le_add hn (hζ.trans ?_))
    unfold phaseTolerance
    linarith only [hdiv]
  have hp : φ = groupTurns (header * actor) + (bitNat bit : ℝ) / 2 + (δ + ζ) + (n + period : ℤ) := by
    rw [hφ, Int.cast_add]
    dsimp [δ]
    ring
  refine le_trans ?_ (standalone_lane_read_bound p hb D actor header bit φ (δ + ζ) _ hp)
  have hbound : |δ + ζ| + 1 / (2 : ℝ) ^ 15 + 1 / (2 : ℝ) ^ 13 ≤ 289 / (2 : ℝ) ^ 20 := by
    linarith only [habs]
  have hbound' := mul_le_mul_of_nonneg_left hbound Real.pi_pos.le
  linarith only [hbound', hsampling]

set_option backward.isDefEq.respectTransparency false in
theorem lem_g_lane : Statements.lem_g_lane := by
  refine ⟨standalone_lane_read_bound, ?_⟩
  intro p F D hdesc hcoh J v m hJ hv hJv hb hm horder hsampling actor bit pairs bits coefficients
    hshift hcoeff htarget terms proc run read actual lower
  have hphase := (lem_g_phase F).2 p.b D hdesc hcoh J v m hJ hv hJv hb hm
    actor pairs bits coefficients hshift hcoeff
  obtain ⟨hterm, _, _, hphaseSup, hexactMix, _, htotal, _, _⟩ := hphase
  have hactcount := phaseLaneProgramRaw_action_calls p D.order D.pointBits J v
    (terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient))
  have hact : G.Program.OnlyAction proc.program := hactcount.1
  have hsup : proc.program.SupportedCalls D.toGroupAction proc.initialState :=
    phaseLaneProcedure_supported p D J v terms hphaseSup
  have hcount : proc.program.maxOperations true ≤ phaseTrialCap J v := by
    apply le_trans hactcount.2
    simpa only [terms, List.length_map, List.length_ofFn] using hterm
  have hlaw := phaseLaneProcedure_result p D J v terms
  have hclose (s : FixedSchedule p.b D.pointBits) (ε : ℝ) (he : s.HasError (D := D) ε) :
      CloseTo (run .exact) (run s) (ENNReal.ofReal ((phaseTrialCap J v : ℝ) * ε)) :=
    Lib.GSetup.controller_closeTo_of_hasError D s he proc.program hact proc.initialState hsup
      (phaseTrialCap J v) hcount
  have hstrict : 74 / 100 < lower := by
    dsimp [lower]
    linarith only [Real.pi_lt_four]
  have hb' : 1 ≤ p.b := by omega
  have hε : 0 ≤ (phaseTrialCap J v : ℝ) * actionError p.b := by
    unfold actionError
    positivity
  let goodLower : ℝ := 3 / 4 - 289 * Real.pi / (2 : ℝ) ^ 20 - 1 / 1000
  have goodUpper : goodLower ≤ 1 := by
    dsimp [goodLower]
    linarith only [Real.pi_pos]
  have hgood : ∀ (header : D.Group) (φ ζ : ℝ) (period : ℤ),
      |ζ| ≤ phaseTolerance J D.order →
      φ = groupTurns (header * actor) + phaseTarget coefficients bits + ζ + period →
      goodLower ≤ laneReadProbability (formLaneLaw p D header (equatorialDensity φ)) actor.val bit :=
    fun header φ ζ period => phaseLane_good_component p D J hJ hb' horder hsampling actor header
      bit (phaseTarget coefficients bits) φ ζ period htarget
  have hexact : goodLower - phaseExactError p.b J v ≤ read .exact := by
    change goodLower - phaseExactError p.b J v ≤
      laneReadProbability ((G.Procedure.runWithSchedule D .exact (phaseLaneProcedure p D J v terms)).map
        Prod.snd) actor.val bit
    rw [hlaw]
    have hcont : (fun (header, qubit) =>
        match header with
        | none => PMF.pure (zeroLane p)
        | some header => formLaneLaw p D header qubit) = laneFromPhase p D := by
      funext z
      rcases z with ⟨header, qubit⟩
      cases header <;> rfl
    calc
      _ ≤ laneReadProbability ((phaseOutputLaw D .exact J v terms).bind (laneFromPhase p D))
          actor.val bit :=
        phaseMixture_lane_read_bound p D actor bit _ _ _ _ _ hexactMix goodUpper hgood
      _ = _ := congrArg (fun f => laneReadProbability ((phaseOutputLaw D .exact J v terms).bind f)
        actor.val bit) hcont.symm
  have htransfer (s : FixedSchedule p.b D.pointBits) (he : s.HasError (D := D) (actionError p.b)) :
      lower ≤ read s := by
    have hread := laneReadProbability_sub_le hε ((hclose s _ he).map Prod.snd) actor.val bit
    change read .exact - (phaseTrialCap J v : ℝ) * actionError p.b ≤ read s at hread
    dsimp only [lower, goodLower] at hread hexact ⊢
    linarith only [hread, hexact, htotal]
  refine ⟨hact, hsup, hcount, hlaw, hclose, hstrict, ?_,
    htransfer actual (fixedSchedule_ofCoh_hasError F D hdesc hcoh), htransfer⟩
  dsimp only [lower, goodLower] at hexact ⊢
  linarith only [hexact, htotal, hε]

end LevelledHE

end
