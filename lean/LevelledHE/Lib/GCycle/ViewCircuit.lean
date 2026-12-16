module

public import LevelledHE.Lib.GCycle.Comparison
public import LevelledHE.Lib.GCycle.Advised
public import LevelledHE.Lib.GInfraAlt.SamplerCircuit
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Encoding Cslib.Probability Cslib.Complexity
open Turing.MultiTapeTM hiding encBits
open ComputableInPolyTime
open P2 (QuantumTest QuantumCircuit QWord)

abbrev CycleCircuitConfig := ℕ × ℕ × ℕ × ℕ × ℕ

def encCycleCircuitConfig : CycleCircuitConfig ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def cycleCircuitWidth (cfg : CycleCircuitConfig) : ℕ :=
  cfg.1 + (4 + 2 * cfg.2.2.1) * cfg.2.1

def cycleCircuitConfig (F : ActionFamily) (p : Params) (output : ℕ) : CycleCircuitConfig :=
  (F.descriptionBits p.b, F.pointBits p.b, p.grid.dictionaryList.length, F.tapeBits p.b, output)

theorem cycleCircuitWidth_eq (F : ActionFamily) (p : Params) (output : ℕ) :
    cycleCircuitWidth (cycleCircuitConfig F p output) = closedCycleWidth F p := rfl

def cyclePublishCircuitFn (p : CycleCircuitConfig × List Bool) : List Bool :=
  let f := readClosedCycle p.1.1 p.1.2.1 p.1.2.2.1 (p.2.take (cycleCircuitWidth p.1))
  let tape := p.2.drop (cycleCircuitWidth p.1)
  let (pk, evk, ct) := f.publish tape
  (QuantumTest.padInput p.1.2.2.2.2 (G.quantumINDCPAWord pk evk ct)).take p.1.2.2.2.2

theorem cycleCircuitWidth_pt :
    ComputableInPolyTime cycleCircuitWidth encCycleCircuitConfig encUnary := by
  exact unary_add' (fst _ _) (unary_mul'
    (unary_add' (.const 4) (unary_mul' (.const 2) (snd _ _).snd'.fst'))
    (snd _ _).fst')

theorem padInput_take_pt {X : Type} {enc : X ↪ List Bool}
    {width : X → ℕ} {word : X → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime
      (fun a => (QuantumTest.padInput (width a) (word a)).take (width a)) enc encBits := by
  have hframe := (ComputableInPolyTime.delimit).comp hword
  have hzero := (bitsReplicate false).comp (unary_sub' hw (length_bits.comp hframe))
  exact bitsTakeWithInput (hframe.bitsAppend hzero) hw

theorem cyclePublishCircuitFn_pt :
    ComputableInPolyTime cyclePublishCircuitFn (encProd encCycleCircuitConfig encBits) encBits := by
  let enc := encProd encCycleCircuitConfig encBits
  have hcfg : ComputableInPolyTime Prod.fst enc encCycleCircuitConfig := fst _ _
  have hw := cycleCircuitWidth_pt.comp hcfg
  have hpp := hcfg.fst'
  have hpt := hcfg.snd'.fst'
  have hJ := hcfg.snd'.snd'.fst'
  have hword : ComputableInPolyTime Prod.snd enc encBits := snd _ _
  have hflat := bitsTakeWithInput hword hw
  have htape := bitsDropWithInput hword hw
  have hdesc := bitsTakeWithInput hflat hpp
  have hpub0 := bitsTakeWithInput (bitsDropWithInput hflat hpp) hpt
  have hpub1 := bitsTakeWithInput (bitsDropWithInput hflat (unary_add' hpp hpt)) hpt
  have hpairStart := unary_add' hpp (unary_mul' (.const 2) hpt)
  have hpairs := unary_mul' hJ (unary_mul' (.const 2) hpt)
  have hpairWord := bitsTakeWithInput (bitsDropWithInput hflat hpairStart) hpairs
  have hchallenge := bitsDropWithInput hflat (unary_add' hpairStart hpairs)
  have htag := (ComputableInPolyTime.const (encIn := enc) (encOut := encBits) [false]).bitsAppend
    hchallenge
  have hframe := (ComputableInPolyTime.delimit).comp hdesc
  have hpubkey := hframe.bitsAppend htape |>.bitsAppend hpub0 |>.bitsAppend hpub1
  have hevalkey := hframe.bitsAppend hpub0 |>.bitsAppend hpub1 |>.bitsAppend hpairWord
  have hind := ((ComputableInPolyTime.delimit).comp hpubkey).bitsAppend
    (((ComputableInPolyTime.delimit).comp hevalkey).bitsAppend htag)
  exact (padInput_take_pt hcfg.snd'.snd'.snd'.snd' hind).of_enc_eq (fun x => rfl)

theorem cyclePublishCircuitFn_len (p : CycleCircuitConfig × List Bool) :
    (cyclePublishCircuitFn p).length = p.1.2.2.2.2 := by
  simp only [cyclePublishCircuitFn, QuantumTest.padInput, List.length_take, List.length_append,
    List.length_replicate]
  omega

theorem cyclePublishCircuitFn_eq (F : ActionFamily) (p : Params) (output : ℕ)
    (word tape : List Bool) (hword : word.length = closedCycleWidth F p) :
    cyclePublishCircuitFn (cycleCircuitConfig F p output, word ++ tape) =
      (QuantumTest.padInput output (cyclePublishAtTape F p tape word)).take output := by
  unfold cyclePublishCircuitFn
  rw [cycleCircuitWidth_eq, ← hword, List.take_left, List.drop_left]
  rfl

theorem exists_cyclePublishCircuit :
    ∃ (C : (cfg : CycleCircuitConfig) →
      BooleanSampler (cycleCircuitWidth cfg) cfg.2.2.2.1 cfg.2.2.2.2) (P : Polynomial ℕ),
      (∀ cfg, (C cfg).size ≤ P.eval (encCycleCircuitConfig cfg).length) ∧
      ∀ cfg raw, raw.length = cycleCircuitWidth cfg + cfg.2.2.2.1 →
        evalCircuitOutputs (C cfg).code raw = cyclePublishCircuitFn (cfg, raw) := by
  obtain ⟨C, P, _, hP, hrun⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    (unary_add' cycleCircuitWidth_pt (snd _ _).snd'.snd'.fst')
    (snd _ _).snd'.snd'.snd' cyclePublishCircuitFn_pt
    (fun cfg word _ => cyclePublishCircuitFn_len (cfg, word))
  exact ⟨C, P, hP, hrun⟩

theorem cycleCircuitConfig_polynomial (hp : Statements.lem_g_params) (F : ActionFamily)
    {output : ℕ → ℕ} (hout : PolynomiallyBounded output) :
    PolynomiallyBounded (fun lam =>
      (encCycleCircuitConfig (cycleCircuitConfig F (G.params lam) (output lam))).length) := by
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  have hd := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have ht := F.tapeSize.comp hb
  have hw := F.pointSize.comp hb
  have hj : PolynomiallyBounded (fun lam => (G.params lam).grid.dictionaryList.length) := by
    simpa only [show ∀ lam, (G.params lam).grid.dictionaryList.length = (G.params lam).J from
      fun lam => (hp.1 lam).2.2.2.2] using Lib.GSecurity.dictionarySize_polynomiallyBounded hp
  have hu (n : ℕ) : (encUnary n).length = n := List.length_replicate
  simp only [encCycleCircuitConfig, cycleCircuitConfig, length_encProd, hu]
  fun_prop

theorem quantumTest_input_polynomial (A : QuantumTest.Family) (hA : QuantumTest.PolynomialSize A) :
    PolynomiallyBounded (fun lam => (A lam).inputQubits) := by
  apply hA.mono_of_le
  intro lam
  simp only [QuantumTest.size, QuantumCircuit.size]
  omega

theorem cyclePublish_advised (hp : Statements.lem_g_params) (F : ActionFamily)
    (A : QuantumTest.Family) (hA : QuantumTest.PolynomialSize A) :
    ∃ B : QuantumTest.Family, QuantumTest.PolynomialSize B ∧
      (∀ lam, (B lam).inputQubits = closedCycleWidth F (G.params lam)) ∧
      ∀ lam, (B lam).RunsOnce (A lam) ∧
        ∀ word, word.length = closedCycleWidth F (G.params lam) →
          (B lam).run word = (closedCyclePublish F (G.params lam) word).bind
            (fun view => (A lam).run (QuantumTest.padInput (A lam).inputQubits view)) := by
  obtain ⟨C, P, hP, hsem⟩ := exists_cyclePublishCircuit
  let cfg (lam : ℕ) := cycleCircuitConfig F (G.params lam) (A lam).inputQubits
  have hfit (lam : ℕ) : (cfg lam).2.2.2.2 ≤ (A lam).inputQubits := by rfl
  let B (lam : ℕ) := advisedSampler (A lam) (C (cfg lam)) (hfit lam)
  have hout := quantumTest_input_polynomial A hA
  have hcode := cycleCircuitConfig_polynomial hp F hout
  have hsize : PolynomiallyBounded (fun lam => (C (cfg lam)).size) :=
    ((PolynomiallyBounded.polynomial_eval P).comp hcode).mono_of_le fun lam => hP (cfg lam)
  have hinput : PolynomiallyBounded (fun lam => cycleCircuitWidth (cfg lam)) := by
    have hb := Lib.GSetup.params_b_polynomiallyBounded
    have hd := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
    have hw := F.pointSize.comp hb
    have hj : PolynomiallyBounded (fun lam => (G.params lam).grid.dictionaryList.length) := by
      simpa only [show ∀ lam, (G.params lam).grid.dictionaryList.length = (G.params lam).J from
        fun lam => (hp.1 lam).2.2.2.2] using Lib.GSecurity.dictionarySize_polynomiallyBounded hp
    simp only [cfg, cycleCircuitWidth_eq, closedCycleWidth]
    fun_prop
  have hcoins := F.tapeSize.comp Lib.GSetup.params_b_polynomiallyBounded
  refine ⟨B, advisedSampler_poly A _ _ _ (fun lam => C (cfg lam)) _ hA hinput hcoins hout hsize,
    fun _ => rfl, ?_⟩
  intro lam
  refine ⟨advisedSampler_runsOnce _ _ _, fun word hword => ?_⟩
  dsimp only [B]
  rw [advisedSampler_run, closedCyclePublish_eq, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp, PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (QWord (cfg lam).2.2.2.1)).bind
  funext tape
  have hx := ofFn_samplerInputWord_of_length (input := cycleCircuitWidth (cfg lam)) hword
  have heq := hsem (cfg lam) (word ++ List.ofFn tape) (by
    rw [List.length_append, List.length_ofFn, hword, cycleCircuitWidth_eq])
  rw [← hx, ← List.ofFn_fin_append, evalCircuitOutputs_code, List.ofFn_fin_append, hx] at heq
  change (A lam).run (samplerView (C (cfg lam)) word tape) =
    (A lam).run (QuantumTest.padInput (A lam).inputQubits
      (cyclePublishAtTape F (G.params lam) (List.ofFn tape) word))
  rw [show samplerView (C (cfg lam)) word tape = _ from heq,
    cyclePublishCircuitFn_eq F _ _ word _ hword, quantumTest_run_take_input]

end LevelledHE.Lib.GCycle

end
