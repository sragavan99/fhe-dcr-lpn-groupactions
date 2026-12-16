module

public import LevelledHE.Lib.GSecurity.ReplaySimulation
public import LevelledHE.Lib.GSecurity.ReplayLaw

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open Cslib.Encoding (delimit)
open Turing.MultiTapeTM (length_delimit)
open LevelledHE.Lib.GSetup (CappedActReplayInput)

private theorem rawPoint_width {input : List Bool} {start width i : ℕ}
    (hinput : input.length = start + 4 * width) (hi : i < 4) :
    ((input.drop (start + i * width)).take width).length = width := by
  have hs : (i + 1) * width ≤ 4 * width := Nat.mul_le_mul_right width (by omega)
  rw [Nat.add_mul, one_mul] at hs
  rw [List.length_take, List.length_drop, min_eq_left (by omega)]

theorem replayDDH_eq_simulation (F : ActionFamily) (p : Params) (L : ℕ)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    {inspect : List Bool × List Bool → Option DescriptionHeader}
    {evaluate : CappedActReplayInput → List Bool}
    (inspectFuel actFuel : ℕ)
    (hinspect : ∀ pp, F.ValidWord p.b pp →
      inspect (List.replicate inspectFuel false, pp) = F.inspect pp)
    (hreplay : ∀ pp actor point fallback, F.ValidWord p.b pp → actor.length = p.b →
      point.length = F.pointBits p.b →
      (ProbComp.eval (F.act (pp, actor, point))).map
        (fun output => if output.length = point.length then output else fallback) =
          (BitString.uniformList actFuel).map
            (fun tape => evaluate (tape, (pp, actor, point), fallback)))
    (input : List Bool) (hinput : input.length = ddhInputWidth F p.b)
    (hvalid : F.ValidWord p.b (input.take (F.descriptionBits p.b))) :
    let cfg := replayConfigAt F p L inspectFuel actFuel step bit
    ProbComp.eval (replayDDH inspect evaluate (cfg, input)) =
      (levelledDDHSimulation F p L step bit input).map delimit ∧
      ∀ word ∈ (ProbComp.eval (replayDDH inspect evaluate (cfg, input))).support,
        word.length = cfg.outputWidth := by
  let pp := input.take (F.descriptionBits p.b)
  obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp hvalid
  have hpp := F.descriptionWord p.b pp D hD
  have hvalidD : F.ValidDescription D := by
    unfold ActionFamily.ValidDescription
    rwa [hpp]
  have hwidth := F.pointWidth p.b pp D hD
  have hdescription := F.descriptionWidth p.b pp hvalid
  let point (i : ℕ) := (input.drop (F.descriptionBits p.b + i * F.pointBits p.b)).take (F.pointBits p.b)
  let supplied : LevelledHybridInput L p.dictionaryList.length (List Bool) :=
    ⟨step, (point 0, point 1), (point 2, point 3)⟩
  have hw (i : ℕ) (hi : i < 4) : (point i).length = D.pointBits :=
    (rawPoint_width hinput hi).trans hwidth.symm
  have hpp' : D.pp = input.take (F.descriptionBits p.b) := hpp
  have hi : F.inspect (input.take (F.descriptionBits p.b)) =
      some ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩ :=
    F.inspectSpec p.b pp D hD
  have hreplayInspect : inspect (List.replicate inspectFuel false, input.take (F.descriptionBits p.b)) =
      some ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩ :=
    (hinspect pp hvalid).trans hi
  have hprepared : replayPrepare inspect (replayConfigAt F p L inspectFuel actFuel step bit, input) =
      replayBodyAt p L D actFuel supplied bit := by
    simp only [replayPrepare, replayConfigAt, ReplayConfig.descriptionWidth, ReplayConfig.pointWidth,
      ReplayConfig.inspectFuel, ReplayConfig.actorBits, ReplayConfig.actFuel, ReplayConfig.depth,
      ReplayConfig.target, ReplayConfig.cut, ReplayConfig.dictionary, ReplayConfig.bit,
      hreplayInspect, Option.getD_some, replayBodyAt, replayActionContextAt]
    rw [← hpp']
  have hsim : levelledDDHSimulation F p L step bit input = ProbComp.eval (sampleLevelledHybrid p L
      (cappedAt F D) D.pp id step.index bit (some supplied)) := by
    simp only [levelledDDHSimulation, hi]
    rw [← hpp']
  have hcore := replayBody_eval p L F D evaluate actFuel
    (replayAction_act_eq_capped F D hvalidD (fun actor point ha hx =>
      hreplay D.pp actor point _ (by rwa [hpp]) ha hx))
    supplied bit (hw 0 (by decide)) (hw 1 (by decide)) (hw 3 (by decide))
  dsimp only
  simp only [replayDDH, ProbComp.eval_map, hprepared, hcore, hsim]
  refine ⟨rfl, ?_⟩
  intro word hs
  obtain ⟨w, hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  rw [length_delimit, cappedHybrid_injected_support_width F p L D supplied bit
    (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) hw', hpp, hdescription, hwidth]
  rfl

end LevelledHE.Lib.GSecurity

end
