module

public import LevelledHE.Lib.GInfraAlt.ClosedKeyWordsMachine
import LevelledHE.Lib.GInfraAlt.CohReplay
import LevelledHE.Lib.GSecurityAlt.KeyGenPreparation
import LevelledHE.Lib.GSetup.ReplayPorts
import LevelledHE.Lib.GSetupAlt.DecMachine
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling

/-! # The closed KeyGen machine and its clock -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GCycle GSetup GSetupAlt GSecurityAlt Cslib Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Inspect := List Bool × List Bool → Option DescriptionHeader
private abbrev Coh := List Bool × List Bool × List Bool → ReversibleCircuit

private abbrev SetupResult := ℕ × Option (List Bool)
private abbrev encSetupResult : SetupResult ↪ List Bool := encProd encUnary (encSilentOption encBits)

private abbrev ClosedHeaderFields := ℕ × List Bool × DescriptionHeader
private abbrev encClosedHeaderFields : ClosedHeaderFields ↪ List Bool :=
  encProd encUnary (encProd encBits DescriptionHeader.enc)

private def keyGenHeader (inspect : Inspect) (clock : Polynomial ℕ) (x : SetupResult) : ClosedHeaderFields :=
  let pp := x.2.getD []
  let b := (G.params x.1).b
  let header := (inspect (List.replicate (clock.eval b) false, pp)).getD ⟨0, 0, [], 0⟩
  (x.1, pp, header)

private theorem keyGenHeader_polyTime {inspect : Inspect}
    (H : ComputableInPolyTime inspect (encProd encBits encBits) (encSilentOption DescriptionHeader.enc))
    (clock : Polynomial ℕ) :
    ComputableInPolyTime (keyGenHeader inspect clock) encSetupResult encClosedHeaderFields := by
  have hlam := fst encUnary (encSilentOption encBits)
  have hb := params_b_unary.comp hlam
  have hPP := optionGetDWithInput (snd encUnary (encSilentOption encBits)) (const [])
  have hclock := (bitsReplicate false).comp ((unary_eval clock).comp hb)
  have hh := optionGetDWithInput (H.comp (hclock.prod hPP)) (const ⟨0, 0, [], 0⟩)
  exact hlam.prod (hPP.prod hh)

private theorem polyTime_headerFields :
    ComputableInPolyTime (fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
      DescriptionHeader.enc (encProd encNat (encProd encNat (encProd encBits encNat))) :=
  .of_eq fun _ => rfl

private def keyGenTapeLength (cap : Polynomial ℕ) (x : ClosedHeaderFields) : ℕ :=
  min (cap.eval (G.params x.1).b) x.2.2.tapeBits

private theorem keyGenTapeLength_polyTime (cap : Polynomial ℕ) :
    ComputableInPolyTime (keyGenTapeLength cap) encClosedHeaderFields encUnary := by
  have hlam := fst encUnary (encProd encBits DescriptionHeader.enc)
  have hh := (snd encUnary (encProd encBits DescriptionHeader.enc)).snd'
  exact binary_min_unary' ((unary_eval cap).comp (params_b_unary.comp hlam))
    (polyTime_headerFields.comp hh).snd'.snd'.snd'

private def keyGenConfig (coh : Coh) (clock : Polynomial ℕ) (x : ClosedHeaderFields × List Bool) :
    ClosedKeyFields :=
  let p := G.params x.1.1
  let pp := x.1.2.1
  let header := x.1.2.2
  let tape := x.2
  let circuit := coh (List.replicate (clock.eval p.b) false, pp, tape)
  ((p.b, header.baseWord.length, circuit, header.order), header.baseWord, pp, tape, paramsMasks x.1.1)

private theorem keyGenConfig_polyTime {coh : Coh}
    (H : ComputableInPolyTime coh (encProd encBits encCohInput) ReversibleCircuit.enc)
    (clock : Polynomial ℕ) :
    ComputableInPolyTime (keyGenConfig coh clock) (encProd encClosedHeaderFields encBits) encClosedKeyFields := by
  have hx := fst encClosedHeaderFields encBits
  have hlam := hx.fst'
  have hPP := hx.snd'.fst'
  have hh := polyTime_headerFields.comp hx.snd'.snd'
  have htape := snd encClosedHeaderFields encBits
  have hbase := hh.snd'.snd'.fst'
  have hb := params_b_unary.comp hlam
  have hfuel := (bitsReplicate false).comp ((unary_eval clock).comp hb)
  have hc := H.comp (hfuel.prod (hPP.prod htape))
  exact (hb.prod ((length_bits_comp hbase).prod (hc.prod hh.fst'))).prod
    (hbase.prod (hPP.prod (htape.prod (paramsMasks_polyTime.comp hlam))))

private noncomputable def closedKeyGenAfterHeader (coh : Coh) (clock cap : Polynomial ℕ)
    (x : ClosedHeaderFields) : ProbComp P2.QuantumKeys := do
  let tape ← BitString.sampleList (keyGenTapeLength cap x)
  closedKeyMaskSampling (keyGenConfig coh clock (x, tape))

private theorem closedKeyGenAfterHeader_isPPTOn {coh : Coh}
    (H : ComputableInPolyTime coh (encProd encBits encCohInput) ReversibleCircuit.enc)
    (clock cap : Polynomial ℕ) :
    IsPPTOn encClosedHeaderFields P2.encQuantumKeys (closedKeyGenAfterHeader coh clock cap) :=
  (keyGenTapeLength_polyTime cap).sampleList.bind_with
    (closedKeyMaskSampling_isPPTOn.preprocess (keyGenConfig_polyTime H clock))

private noncomputable def closedKeyGenAfterSetup (inspect : Inspect) (coh : Coh)
    (inspectClock cohClock cap : Polynomial ℕ) (x : SetupResult) : ProbComp P2.QuantumKeys :=
  if x.2.isSome then
    closedKeyGenAfterHeader coh cohClock cap (keyGenHeader inspect inspectClock x)
  else pure (closedKeyWords (p := G.params x.1) none)

private theorem closedKeyGenAfterSetup_isPPTOn {inspect : Inspect} {coh : Coh}
    (HI : ComputableInPolyTime inspect (encProd encBits encBits) (encSilentOption DescriptionHeader.enc))
    (HC : ComputableInPolyTime coh (encProd encBits encCohInput) ReversibleCircuit.enc)
    (inspectClock cohClock cap : Polynomial ℕ) :
    IsPPTOn encSetupResult P2.encQuantumKeys (closedKeyGenAfterSetup inspect coh inspectClock cohClock cap) := by
  have ht := optionIsSome (snd encUnary (encSilentOption encBits))
  have hsuccess := (closedKeyGenAfterHeader_isPPTOn HC cohClock cap).preprocess
    (keyGenHeader_polyTime HI inspectClock)
  exact IsPPTOn.cond ht hsuccess
    ((const (⟨[], [], []⟩ : P2.QuantumKeys)).isPPTOn)

private theorem closedKeyGenAfterSetup_eval (F : ActionFamily)
    (inspect : Inspect) (coh : Coh) (PI PC PT : Polynomial ℕ)
    (hI : ∀ b pp, F.ValidWord b pp → ∀ clock : List Bool, PI.eval b ≤ clock.length →
      inspect (clock, pp) = F.inspect pp)
    (hC : ∀ b pp tape, F.ValidWord b pp → tape.length = F.tapeBits b →
      ∀ clock : List Bool, PC.eval b ≤ clock.length → coh (clock, pp, tape) = F.coh (pp, tape))
    (hT : ∀ b, F.tapeBits b ≤ PT.eval b) (lam : ℕ) (o : Option (List Bool))
    (ho : o ∈ (ProbComp.eval (F.setup (G.params lam).b)).support) :
    ProbComp.eval (closedKeyGenAfterSetup inspect coh PI PC PT (lam, o)) =
      (closedKeyAfterSetup F (G.params lam) o).map closedKeyWords := by
  cases o with
  | none => simp [closedKeyGenAfterSetup, closedKeyAfterSetup, ProbComp.eval_pure, PMF.pure_map]
  | some pp =>
    let p := G.params lam
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).1 ho
    have hpp := F.descriptionWord p.b pp D hD
    subst pp
    have hheader : keyGenHeader inspect PI (lam, some D.pp) = (lam, D.pp, cycleDescriptionHeader F D) := by
      unfold keyGenHeader
      dsimp only
      rw [show (some D.pp : Option (List Bool)).getD [] = D.pp from rfl,
        hI p.b D.pp ho (List.replicate (PI.eval p.b) false) (by simp),
        F.inspectSpec p.b D.pp D hD]
      rfl
    have hcap : keyGenTapeLength PT (lam, D.pp, cycleDescriptionHeader F D) = F.tapeBits p.b :=
      min_eq_right (hT p.b)
    have hdesc : F.description (G.params lam).b D.pp = some D := hD
    simp only [closedKeyGenAfterSetup, Option.isSome_some, ite_true, hheader,
      closedKeyGenAfterHeader, hcap, closedKeyAfterSetup, Option.bind_some, hdesc, ProbComp.eval_bind,
      PMF.map_bind, PMF.map_comp]
    apply Probability.PMF.bind_congr_on_support
    intro tape ht
    have htape : tape.length = F.tapeBits p.b :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ ht)
    have hcfg : keyGenConfig coh PC ((lam, D.pp, cycleDescriptionHeader F D), tape) =
        ((p.b, D.pointBits, F.coh (D.pp, tape), D.order), D.pointWord D.basePoint, D.pp, tape,
          p.dictionaryList.map monomialMask) := by
      simp only [keyGenConfig, cycleDescriptionHeader, Lib.GClosed.pointWord_length,
        paramsMasks_eq]
      rw [hC (G.params lam).b D.pp tape ho htape (List.replicate (PC.eval (G.params lam).b) false) (by simp)]
    rw [hcfg]
    exact closedKeyMaskSampling_eval F p D tape

/-- Closed KeyGen has a strict fair-coin machine on the unary security parameter. -/
theorem closedKeyGen_isPPTOn (F : ActionFamily) :
    IsPPTOn (encProd encUnary (Cslib.Encoding.encSubsingleton Unit))
      P2.encQuantumKeys (closedScheme F).keyGenOn := by
  obtain ⟨PI, inspect, HI, hI⟩ := actionFamily_inspect_typed_replay F
  obtain ⟨PC, coh, HC, hC⟩ := actionFamily_coh_typed_replay F
  obtain ⟨PT, hT⟩ := F.tapeSize.exists_polynomial_le
  have hs := (setup_isPPTOn F).preprocess params_b_unary
  have hm := hs.bind_with (second := fun lam o => closedKeyGenAfterSetup inspect coh PI PC PT (lam, o))
    (closedKeyGenAfterSetup_isPPTOn HI HC PI PC PT)
  have hraw : IsPPTOn encUnary P2.encQuantumKeys (fun lam => closedKeyGen F (G.params lam)) := by
    apply hm.congr
    intro lam
    rw [closedKeyGen, ProbComp.eval_map, eval_closedKeyGenWitness, PMF.map_bind, ProbComp.eval_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ (fun o ho =>
      closedKeyGenAfterSetup_eval F inspect coh PI PC PT hI hC (fun b => (hT b).2) lam o ho)
  exact hraw.preprocess (fst encUnary (Cslib.Encoding.encSubsingleton Unit))

/-- The closed KeyGen runtime is a polynomial in the security parameter. -/
theorem closedKeyGen_timed (F : ActionFamily) :
    ∃ P : Polynomial ℕ,
      TimedOn (encProd encUnary (Cslib.Encoding.encSubsingleton Unit))
        P2.encQuantumKeys (closedScheme F).keyGenOn
        (fun _ : Unit => Set.univ) (fun _ input => P.eval input.1) := by
  refine Lib.Efficiency.timedOn_of_isPPTOn (closedKeyGen_isPPTOn F) ⟨2 * Polynomial.X + 1, ?_⟩
  intro _ x _
  simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate,
    Cslib.Encoding.encSubsingleton_apply, List.length_nil, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  omega

end LevelledHE.Lib.GInfraAlt

end
