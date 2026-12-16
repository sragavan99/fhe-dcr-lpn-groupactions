module

public import LevelledHE.Lib.GSecurity.View
public import LevelledHE.Lib.GSetup.Actor
public import LevelledHE.Lib.GSetup.ReplayPorts
public import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import LevelledHE.Lib.Efficiency.Enc
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open LevelledHE.Lib.GSetup (CappedActReplayInput encCappedActReplayInput)

/-- The bit length, random tape budget, order, description, and fallback point at a
capped action call. The bit length and random tape budget are encoded in unary. -/
abbrev ReplayActionContext := (ℕ × ℕ) × ℕ × List Bool × List Bool

abbrev encReplayActionContext : ReplayActionContext ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encNat (encProd encBits encBits))

abbrev ReplayLevel := ℕ × P2.PointPair (List Bool)
abbrev encReplayPointPair : P2.PointPair (List Bool) ↪ List Bool := encProd encBits encBits
abbrev encReplayLevel : ReplayLevel ↪ List Bool := encProd encNat encReplayPointPair

/-- A strict sampler for the action operations. The clock bounds the tape independently of
the sampled actor and point. -/
noncomputable def replayLevelledActions (evaluate : CappedActReplayInput → List Bool)
    (ctx : ReplayActionContext) : LevelledActions (List Bool) where
  order := ctx.2.1
  basePoint := ctx.2.2.2
  draw := drawActor ctx.1.1 ctx.2.1
  act := fun actor point => do
    let tape ← BitString.sampleList ctx.1.2
    pure (evaluate (tape, (ctx.2.2.1, writeBits ctx.1.1 actor, point), ctx.2.2.2))

variable {evaluate : CappedActReplayInput → List Bool}
  (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits)

theorem replayAction_draw_isPPTOn :
    IsPPTOn encReplayActionContext encNat
      (fun ctx => (replayLevelledActions evaluate ctx).draw) := by
  exact LevelledHE.Lib.GSetup.drawActor_isPPTOn.preprocess (prepare := fun ctx : ReplayActionContext => (ctx.1.1, ctx.2.1))
    (by polytime)

include hevaluate

theorem replayAction_act_isPPTOn :
    IsPPTOn (encProd encReplayActionContext (encProd encNat encBits)) encBits
      (fun x => (replayLevelledActions evaluate x.1).act x.2.1 x.2.2) := by
  let input := encProd encReplayActionContext (encProd encNat encBits)
  have hfuel : ComputableInPolyTime (fun x : ReplayActionContext × ℕ × List Bool => x.1.1.2)
      input encUnary := by polytime
  have hargs : ComputableInPolyTime
      (fun x : (ReplayActionContext × ℕ × List Bool) × List Bool =>
        (x.2, (x.1.1.2.2.1, writeBits x.1.1.1.1 x.1.2.1, x.1.2.2), x.1.1.2.2.2))
      (encProd input encBits) encCappedActReplayInput := by
    have hactor : ComputableInPolyTime
        (fun x : (ReplayActionContext × ℕ × List Bool) × List Bool =>
          writeBits x.1.1.1.1 x.1.2.1) (encProd input encBits) encBits :=
      LevelledHE.Lib.Efficiency.polyTime_writeBits (by polytime) (by polytime)
    change ComputableInPolyTime _ _ (encProd encBits (encProd
      (encProd encBits (encProd encBits encBits)) encBits))
    polytime [input]
  simpa only [replayLevelledActions, map_eq_bind_pure_comp, Function.comp_def] using
    hfuel.sampleList.map_with (hevaluate.comp hargs)

theorem replayAction_point_isPPTOn :
    IsPPTOn encReplayActionContext encBits
      (fun ctx => (replayLevelledActions evaluate ctx).point) := by
  unfold LevelledActions.point
  apply (replayAction_draw_isPPTOn (evaluate := evaluate)).bind_with
  exact (replayAction_act_isPPTOn hevaluate).preprocess
    (prepare := fun x : ReplayActionContext × ℕ => (x.1, x.2, x.1.2.2.2)) (by polytime)

theorem replayAction_level_isPPTOn :
    IsPPTOn encReplayActionContext encReplayLevel
      (fun ctx => (replayLevelledActions evaluate ctx).level) := by
  unfold LevelledActions.level
  apply (replayAction_draw_isPPTOn (evaluate := evaluate)).bind_with
  have hpoint := (replayAction_point_isPPTOn hevaluate).preprocess
    (input := encProd encReplayActionContext encNat) (prepare := fun x : ReplayActionContext × ℕ => x.1) (by polytime)
  apply hpoint.bind_with
  have hact := (replayAction_act_isPPTOn hevaluate).preprocess
    (input := encProd (encProd encReplayActionContext encNat) encBits) (prepare := fun x : (ReplayActionContext × ℕ) × List Bool => (x.1.1, x.1.2, x.2)) (by polytime)
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    hact.map_with (f := fun x y => (x.1.2, x.2, y)) (by polytime)

theorem replayAction_pair_isPPTOn :
    IsPPTOn (encProd encReplayActionContext (encProd encReplayPointPair encBool))
      encReplayPointPair
      (fun input => (replayLevelledActions evaluate input.1).pair input.2.1 input.2.2) := by
  let enc := encProd encReplayActionContext (encProd encReplayPointPair encBool)
  unfold LevelledActions.pair
  have hdraw := (replayAction_draw_isPPTOn (evaluate := evaluate)).preprocess
    (input := enc) (prepare := fun x => x.1) (by polytime)
  apply hdraw.bind_with
  have hfirst := (replayAction_act_isPPTOn hevaluate).preprocess
    (input := encProd enc encNat)
    (prepare := fun x => (x.1.1, x.2, x.1.2.1.1)) (by polytime)
  apply hfirst.bind_with
  have hbit : ComputableInPolyTime (fun x : Bool => P2.bitNat x) encBool encNat := by
    exact (ite' (id' : ComputableInPolyTime id encBool encBool) (const 1) (const 0)).of_enc_eq
      fun x => rfl
  have hsecond := (replayAction_act_isPPTOn hevaluate).preprocess
    (input := encProd (encProd enc encNat) encBits)
    (prepare := fun x => (x.1.1.1, (x.1.2 + P2.bitNat x.1.1.2.2) % x.1.1.1.2.1, x.1.1.2.1.2))
    (by polytime)
  simpa only [replayLevelledActions, map_eq_bind_pure_comp, Function.comp_def] using
    hsecond.map_with (f := fun x y => (x.2, y)) (by polytime)

omit hevaluate

/-- Action replay configuration at a semantic description. -/
def replayActionContextAt {b : ℕ} (D : GroupAction b) (fuel : ℕ) : ReplayActionContext :=
  ((b, fuel), D.order, D.pp, D.pointWord D.basePoint)

/-- The Act replay law specialized to typed descriptions and all fixed-width raw point words. -/
theorem replayAction_act_eq_capped (F : ActionFamily) {b fuel : ℕ} (D : GroupAction b)
    (hD : F.ValidDescription D)
    (hreplay : ∀ actor point, actor.length = b → point.length = F.pointBits b →
      (ProbComp.eval (F.act (D.pp, actor, point))).map
        (fun result => if result.length = point.length then result else D.pointWord D.basePoint) =
        (BitString.uniformList fuel).map
          (fun tape => evaluate (tape, (D.pp, actor, point), D.pointWord D.basePoint)))
    (a : ℕ) (x : List Bool) (hx : x.length = D.pointBits) :
    ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x) := by
  have h := hreplay (writeBits b a) x List.length_ofFn
    (hx.trans (F.pointWidth b D.pp D hD))
  simp only [replayLevelledActions, replayActionContextAt, cappedLevelledActions,
    ActionFamily.runAct, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  change (BitString.uniformList fuel).map
      (fun tape => evaluate (tape, (D.pp, writeBits b a, x), D.pointWord D.basePoint)) =
    (ProbComp.eval (F.act (D.pp, writeBits b a, x))).map
      (fun z => if z.length = D.pointBits then z else D.pointWord D.basePoint)
  rw [← h, hx]

theorem replayAction_point_eq_capped (F : ActionFamily) {b fuel : ℕ} (D : GroupAction b)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x)) :
    ProbComp.eval (replayLevelledActions evaluate (replayActionContextAt D fuel)).point =
      ProbComp.eval (cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).point := by
  simp only [LevelledActions.point, ProbComp.eval_bind]
  apply congrArg ((ProbComp.eval (drawActor b D.order)).bind)
  funext a
  exact heq a _ (pointWord_length _ _)

theorem replayAction_level_eq_capped (F : ActionFamily) {b fuel : ℕ} (D : GroupAction b)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x)) :
    ProbComp.eval (replayLevelledActions evaluate (replayActionContextAt D fuel)).level =
      ProbComp.eval (cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).level := by
  simp only [LevelledActions.level, ProbComp.eval_bind, ProbComp.eval_pure,
    replayAction_point_eq_capped F D heq]
  apply congrArg ((ProbComp.eval (drawActor b D.order)).bind)
  funext a
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  rw [heq a x]
  simp only [LevelledActions.point, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨r, _, hr⟩ := hx
  exact cappedAct_support_width F D r _ _ hr

theorem replayAction_pair_eq_capped (F : ActionFamily) {b fuel : ℕ} (D : GroupAction b)
    (heq : ∀ a x, x.length = D.pointBits →
      ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).act a x) =
      ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).act a x))
    (points : P2.PointPair (List Bool))
    (hx : points.1.length = D.pointBits) (hy : points.2.length = D.pointBits) (bit : Bool) :
    ProbComp.eval ((replayLevelledActions evaluate (replayActionContextAt D fuel)).pair points bit) =
      ProbComp.eval ((cappedLevelledActions F b D.pp D.order D.pointBits
        (D.pointWord D.basePoint)).pair points bit) := by
  simp only [LevelledActions.pair, ProbComp.eval_bind, ProbComp.eval_pure]
  apply congrArg ((ProbComp.eval (drawActor b D.order)).bind)
  funext a
  rw [heq a points.1 hx]
  have horder :
      (replayLevelledActions evaluate (replayActionContextAt D fuel)).order =
        (cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)).order := rfl
  rw [horder, heq _ points.2 hy]

end LevelledHE.Lib.GSecurity

end
