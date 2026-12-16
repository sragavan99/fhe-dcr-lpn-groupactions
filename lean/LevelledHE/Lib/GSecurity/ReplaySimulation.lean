module

public import LevelledHE.Lib.GSecurity.ReplayBody
public import LevelledHE.Lib.GSetup.ReplayPorts
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open LevelledHE.Lib.GSetup (CappedActReplayInput encCappedActReplayInput)

/-- Public dimensions and clock lengths, then bit length, depth, target level, cut, the
dictionary and the challenge bit. The numeric dimensions and clocks are encoded in unary. -/
abbrev ReplayConfig :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × List (List ℕ) × Bool

abbrev encReplayConfig : ReplayConfig ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd (encProd encUnary encUnary) (encProd
      (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
      (encProd (encList (encList encNat)) encBool)))

namespace ReplayConfig

abbrev descriptionWidth (x : ReplayConfig) : ℕ := x.1.1
abbrev pointWidth (x : ReplayConfig) : ℕ := x.1.2.1
abbrev inputWidth (x : ReplayConfig) : ℕ := x.descriptionWidth + 4 * x.pointWidth
abbrev outputWidth (x : ReplayConfig) : ℕ := x.1.2.2
abbrev inspectFuel (x : ReplayConfig) : ℕ := x.2.1.1
abbrev actFuel (x : ReplayConfig) : ℕ := x.2.1.2
abbrev actorBits (x : ReplayConfig) : ℕ := x.2.2.1.1
abbrev depth (x : ReplayConfig) : ℕ := x.2.2.1.2.1
abbrev target (x : ReplayConfig) : ℕ := x.2.2.1.2.2.1
abbrev cut (x : ReplayConfig) : ℕ := x.2.2.1.2.2.2
abbrev dictionary (x : ReplayConfig) : List (List ℕ) := x.2.2.2.1
abbrev bit (x : ReplayConfig) : Bool := x.2.2.2.2

theorem inputWidth_polytime :
    ComputableInPolyTime inputWidth encReplayConfig encUnary := by
  change ComputableInPolyTime (fun x : ReplayConfig => x.1.1 + 4 * x.1.2.1) _ _
  polytime

theorem outputWidth_polytime :
    ComputableInPolyTime outputWidth encReplayConfig encUnary :=
  (fst _ _).snd'.snd'

end ReplayConfig

/-- Parse the DDH word and recover the action header with the saved Inspect clock. -/
def replayPrepare
    (inspect : List Bool × List Bool → Option DescriptionHeader)
    (x : ReplayConfig × List Bool) : ReplayBodyInput :=
  let cfg := x.1
  let pp := x.2.take cfg.descriptionWidth
  let point (i : ℕ) := (x.2.drop (cfg.descriptionWidth + i * cfg.pointWidth)).take cfg.pointWidth
  let header := (inspect (List.replicate cfg.inspectFuel false, pp)).getD ⟨0, 0, [], 0⟩
  (((cfg.actorBits, cfg.actFuel), header.order, pp, header.baseWord),
    ((point 0, point 1), (point 2, point 3)), (cfg.depth, cfg.target, cfg.cut), cfg.dictionary, cfg.bit)

theorem replayPrepare_polytime
    {inspect : List Bool × List Bool → Option DescriptionHeader}
    (hinspect : ComputableInPolyTime inspect
      (encProd encBits encBits) (encSilentOption DescriptionHeader.enc)) :
    ComputableInPolyTime (replayPrepare inspect) (encProd encReplayConfig encBits) encReplayBodyInput := by
  let enc := encProd encReplayConfig encBits
  have hcfg := fst encReplayConfig encBits
  have hword := snd encReplayConfig encBits
  have hpp := bitsTakeWithInput hword hcfg.fst'.fst'
  have hwidth := hcfg.fst'.snd'.fst'
  have hclock := (bitsReplicate false).comp hcfg.snd'.fst'.fst'
  have hheader := optionGetDWithInput (hinspect.comp (hclock.prod hpp))
    (const (⟨0, 0, [], 0⟩ : DescriptionHeader))
  have hpoint (i : ℕ) : ComputableInPolyTime
      (fun x : ReplayConfig × List Bool => (x.2.drop (x.1.descriptionWidth + i * x.1.pointWidth)).take
        x.1.pointWidth) enc encBits :=
    bitsTakeWithInput (bitsDropWithInput hword
      (unary_add' hcfg.fst'.fst' (unary_mul' (const i) hwidth))) hwidth
  have hfields : ComputableInPolyTime
      (fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
      DescriptionHeader.enc (encProd encNat (encProd encNat (encProd encBits encNat))) :=
    .of_eq (fun _ => rfl)
  have horder : ComputableInPolyTime DescriptionHeader.order DescriptionHeader.enc encNat :=
    hfields.fst'
  have hbase : ComputableInPolyTime DescriptionHeader.baseWord DescriptionHeader.enc encBits :=
    hfields.snd'.snd'.fst'
  exact ((hcfg.snd'.snd'.fst'.fst'.prod hcfg.snd'.fst'.snd').prod
    ((horder.comp hheader).prod (hpp.prod (hbase.comp hheader)))).prod
    (((hpoint 0).prod (hpoint 1)).prod ((hpoint 2).prod (hpoint 3)) |>.prod
      (hcfg.snd'.snd'.fst'.snd'.prod hcfg.snd'.snd'.snd'))

/-- The strict PPT preprocessor produces the delimited word occupying the adversary's input. -/
noncomputable def replayDDH
    (inspect : List Bool × List Bool → Option DescriptionHeader)
    (evaluate : CappedActReplayInput → List Bool)
    (x : ReplayConfig × List Bool) : ProbComp (List Bool) :=
  delimit <$> replayBody evaluate (replayPrepare inspect x)

theorem replayDDH_isPPTOn
    {inspect : List Bool × List Bool → Option DescriptionHeader}
    (hinspect : ComputableInPolyTime inspect
      (encProd encBits encBits) (encSilentOption DescriptionHeader.enc))
    {evaluate : CappedActReplayInput → List Bool}
    (hevaluate : ComputableInPolyTime evaluate encCappedActReplayInput encBits) :
    IsPPTOn (encProd encReplayConfig encBits) encBits (replayDDH inspect evaluate) :=
  ((replayBody_isPPTOn hevaluate).preprocess (replayPrepare_polytime hinspect)).map delimit

/-- Configuration at a fixed reduction position. Both clock lengths depend only on the action
family and the public bit length. -/
def replayConfigAt (F : ActionFamily) (p : Params) (L inspectFuel actFuel : ℕ)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) : ReplayConfig :=
  ((F.descriptionBits p.b, F.pointBits p.b,
    2 * levelledViewWidth L p.dictionaryList.length (F.descriptionBits p.b) (F.pointBits p.b) + 1),
    (inspectFuel, actFuel), (p.b, L, step.targetLevel.val, step.index), replayDictionary p, bit)

end LevelledHE.Lib.GSecurity

end
