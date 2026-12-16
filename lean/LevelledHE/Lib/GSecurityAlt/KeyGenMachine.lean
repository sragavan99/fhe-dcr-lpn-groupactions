module

public import LevelledHE.Lib.GSecurityAlt.KeyGenReplay
public import LevelledHE.Lib.GSecurityAlt.KeyGenPreparation
import LevelledHE.Lib.GSetupAlt.DecMachine
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open Cslib Cslib.Probability LevelledHE.G
open Cslib.Encoding (length_encProd)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Lib.GSetup (CappedActReplayInput encCappedActReplayInput
  actionFamily_inspect_typed_replay actionFamily_cappedAct_replay)
open Lib.GSetupAlt (params_b_unary)
open Lib.GSecurity (replayActionContextAt replayAction_act_eq_capped)

private abbrev KeyInput := ℕ × ℕ
private abbrev encInput : KeyInput ↪ List Bool := encProd encUnary encUnary

private abbrev SetupInput := KeyInput × Option (List Bool)
private abbrev encSetupInput : SetupInput ↪ List Bool :=
  encProd encInput (encSilentOption encBits)

private def keyGenPrepare (inspect : List Bool × List Bool → Option DescriptionHeader)
    (inspectClock actClock : Polynomial ℕ) (x : SetupInput) : KeyGenReplayInput :=
  let p := G.params x.1.1
  let pp := x.2.getD []
  let header := (inspect (List.replicate (inspectClock.eval p.b) false, pp)).getD ⟨0, 0, [], 0⟩
  (((p.b, actClock.eval p.b), header.order, pp, header.baseWord),
    x.1.2, paramsMasks x.1.1)

private theorem keyGenPrepare_polyTime
    {inspect : List Bool × List Bool → Option DescriptionHeader}
    (hinspect : ComputableInPolyTime inspect (encProd encBits encBits)
      (encSilentOption DescriptionHeader.enc)) (PI PA : Polynomial ℕ) :
    ComputableInPolyTime (keyGenPrepare inspect PI PA) encSetupInput encKeyGenReplayInput := by
  have hx := fst encInput (encSilentOption encBits)
  have hb := params_b_unary.comp hx.fst'
  have hpp := optionGetDWithInput (snd encInput (encSilentOption encBits)) (const [])
  have hclock := (bitsReplicate false).comp ((unary_eval PI).comp hb)
  have hheader := optionGetDWithInput (hinspect.comp (hclock.prod hpp))
    (const (⟨0, 0, [], 0⟩ : DescriptionHeader))
  have hfields : ComputableInPolyTime (fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
      DescriptionHeader.enc (encProd encNat (encProd encNat (encProd encBits encNat))) :=
    .of_eq (fun _ => rfl)
  have hread := hfields.comp hheader
  exact ((hb.prod ((unary_eval PA).comp hb)).prod
    (hread.fst'.prod (hpp.prod hread.snd'.snd'.fst'))).prod
    (hx.snd'.prod (paramsMasks_polyTime.comp hx.fst'))

private noncomputable def keyGenFinish
    (inspect : List Bool × List Bool → Option DescriptionHeader)
    (evalAct : CappedActReplayInput → List Bool) (PI PA : Polynomial ℕ) (x : SetupInput) :
    ProbComp P2.QuantumKeys :=
  if x.2.isSome then keyGenReplay evalAct (keyGenPrepare inspect PI PA x)
  else pure (levelledFailureKeys (G.params x.1.1).b)

private theorem keyGenFinish_isPPTOn
    {inspect : List Bool × List Bool → Option DescriptionHeader}
    (hinspect : ComputableInPolyTime inspect (encProd encBits encBits)
      (encSilentOption DescriptionHeader.enc))
    {evalAct : CappedActReplayInput → List Bool}
    (hact : ComputableInPolyTime evalAct encCappedActReplayInput encBits)
    (PI PA : Polynomial ℕ) :
    IsPPTOn encSetupInput P2.encQuantumKeys (keyGenFinish inspect evalAct PI PA) := by
  have htest := optionIsSome (snd encInput (encSilentOption encBits))
  have hsuccess := (keyGenReplay_isPPTOn hact).preprocess (keyGenPrepare_polyTime hinspect PI PA)
  have hwidth := params_b_unary.comp (fst encInput (encSilentOption encBits)).fst'
  have hzeros := (bitsReplicate false).comp hwidth
  have hmk : ComputableInPolyTime (fun y : List Bool × List Bool × List Bool =>
      (⟨y.1, y.2.1, y.2.2⟩ : P2.QuantumKeys)) (encProd encBits (encProd encBits encBits))
      P2.encQuantumKeys := .of_eq (fun _ => rfl)
  exact IsPPTOn.cond htest hsuccess (hmk.comp ((const []).prod ((const []).prod hzeros))).isPPTOn

/-- Setup and the capped level and dictionary samplers admit a single strict PPT machine. -/
theorem levelledKeyGen_isPPTOn (F : ActionFamily) :
    IsPPTOn (encProd encUnary encUnary) P2.encQuantumKeys (levelledScheme F).keyGenOn := by
  obtain ⟨PI, inspect, hinspect, hInspectSpec⟩ := actionFamily_inspect_typed_replay F
  obtain ⟨PA, evalAct, hact, hActSpec⟩ := actionFamily_cappedAct_replay F
  have hsetup := (setup_isPPTOn F).preprocess (params_b_unary.comp (fst encUnary encUnary))
  refine (hsetup.bind_with (second := fun x description =>
    keyGenFinish inspect evalAct PI PA (x, description))
    (keyGenFinish_isPPTOn hinspect hact PI PA)).congr fun x => ?_
  let p := G.params x.1
  change (ProbComp.eval (do
    let description ← F.setup p.b
    keyGenFinish inspect evalAct PI PA (x, description))) =
      ProbComp.eval (levelledKeyGen F p x.2)
  simp only [levelledKeyGen, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support (ProbComp.eval (F.setup p.b)) _ _ ?_
  intro description hs
  cases description with
  | none => rfl
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport _ _).1 hs
    have hpp := F.descriptionWord _ _ _ hD
    subst pp
    have hvalid : F.ValidDescription D := hD
    have hheader :
        inspect (List.replicate (PI.eval (G.params x.1).b) false, D.pp) =
          some ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits p.b⟩ :=
      (hInspectSpec p.b D.pp hs (List.replicate (PI.eval p.b) false) (by simp)).trans
        (F.inspectSpec p.b D.pp D hD)
    have hcfg : keyGenPrepare inspect PI PA (x, some D.pp) =
        (replayActionContextAt D (PA.eval p.b), x.2, p.dictionaryList.map monomialMask) := by
      unfold keyGenPrepare
      simp only [Option.getD_some, hheader, replayActionContextAt, paramsMasks_eq, p]
    have hEq := keyGenReplay_eval (p := p) x.2 evalAct F D hD (PA.eval p.b)
      (replayAction_act_eq_capped F D hvalid (fun actor point ha hw =>
        hActSpec p.b D.pp actor point (D.pointWord D.basePoint) hs ha hw _ le_rfl))
    simpa only [keyGenFinish, Option.isSome_some, Bool.true_eq, ite_true, hcfg] using hEq

/-- The depth and security parameter are both supplied in unary, so the full KeyGen clock
is polynomial in the product `(L + 1) * (lam + 1)`. -/
theorem levelledKeyGen_timed (F : ActionFamily) :
    ∃ P : Polynomial ℕ,
      TimedOn (encProd encUnary encUnary) P2.encQuantumKeys (levelledScheme F).keyGenOn
        (fun _ : Unit => Set.univ) (fun _ x => P.eval ((x.2 + 1) * (x.1 + 1))) := by
  refine Lib.Efficiency.timedOn_of_isPPTOn (levelledKeyGen_isPPTOn F) ⟨2 * Polynomial.X, ?_⟩
  intro _ x _
  simp only [length_encProd, encUnary_apply, List.length_replicate, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith only [Nat.zero_le (x.1 * x.2), Nat.zero_le x.2]

end LevelledHE.Lib.GSecurityAlt

end
