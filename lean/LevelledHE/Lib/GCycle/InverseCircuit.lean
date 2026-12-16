module

public import LevelledHE.Lib.GCycle.ViewCircuit
public import LevelledHE.Lib.GCycle.Shape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Encoding Cslib.Probability Cslib.Complexity
open Turing.MultiTapeTM hiding encBits
open ComputableInPolyTime
open P2 (QuantumTest QuantumCircuit QWord)

def cycleUnpublishCircuitWidth (cfg : CycleCircuitConfig) : ℕ :=
  2 * ((2 * cyclePublicWidth cfg.1 cfg.2.2.2.1 cfg.2.1 + 1) +
    (2 * cycleEvalWidth cfg.1 cfg.2.1 cfg.2.2.1 + 1) + (1 + 2 * cfg.2.1)) + 1

def cycleUnpublishCircuitParse (p : CycleCircuitConfig × List Bool) : List Bool :=
  let view := Cslib.Encoding.undelimit p.2
  let pk := Cslib.Encoding.undelimit view
  let rest := Cslib.Encoding.dropDelimited view
  let evk := Cslib.Encoding.undelimit rest
  let ct := Cslib.Encoding.dropDelimited rest
  Cslib.Encoding.undelimit pk ++ (Cslib.Encoding.dropDelimited pk).drop p.1.2.2.2.1 ++
    (Cslib.Encoding.dropDelimited evk).drop (2 * p.1.2.1) ++ ct.drop 1

def zeroPadTake (width : ℕ) (word : List Bool) : List Bool :=
  (word ++ List.replicate width false).take width

def cycleUnpublishCircuitFn (p : CycleCircuitConfig × List Bool) : List Bool :=
  zeroPadTake p.1.2.2.2.2 (cycleUnpublishCircuitParse p)

theorem cycleUnpublishCircuitWidth_eq (F : ActionFamily) (p : Params) (output : ℕ) :
    cycleUnpublishCircuitWidth (cycleCircuitConfig F p output) = 2 * cycleINDCPAWidth F p + 1 := rfl

theorem cycleUnpublishCircuitWidth_pt :
    ComputableInPolyTime cycleUnpublishCircuitWidth encCycleCircuitConfig encUnary := by
  let enc := encCycleCircuitConfig
  have hd : ComputableInPolyTime Prod.fst enc encUnary := fst _ _
  have hw := (snd _ _ : ComputableInPolyTime Prod.snd enc _).fst'
  have hJ := (snd _ _ : ComputableInPolyTime Prod.snd enc _).snd'.fst'
  have ht := (snd _ _ : ComputableInPolyTime Prod.snd enc _).snd'.snd'.fst'
  have hdesc := unary_add' (unary_mul' (.const 2) hd) (.const 1)
  have hpoint := unary_mul' (.const 2) hw
  have hpk := unary_add' (unary_add' hdesc ht) hpoint
  have he := unary_add' (unary_add' hdesc hpoint) (unary_mul' hJ hpoint)
  have hframe {f : CycleCircuitConfig → ℕ} (hf : ComputableInPolyTime f enc encUnary) :=
    unary_add' (unary_mul' (.const 2) hf) (.const 1)
  exact hframe (unary_add' (unary_add' (hframe hpk) (hframe he)) (unary_add' (.const 1) hpoint))

theorem cycleUnpublishCircuitFn_pt :
    ComputableInPolyTime cycleUnpublishCircuitFn (encProd encCycleCircuitConfig encBits) encBits := by
  let enc := encProd encCycleCircuitConfig encBits
  have hcfg : ComputableInPolyTime Prod.fst enc encCycleCircuitConfig := fst _ _
  have hw := hcfg.snd'.fst'
  have ht := hcfg.snd'.snd'.snd'.fst'
  have ho := hcfg.snd'.snd'.snd'.snd'
  have hin : ComputableInPolyTime Prod.snd enc encBits := snd _ _
  have hview := ComputableInPolyTime.undelimit.comp hin
  have hpk := ComputableInPolyTime.undelimit.comp hview
  have hrest := ComputableInPolyTime.dropDelimited.comp hview
  have he := ComputableInPolyTime.undelimit.comp hrest
  have hct := ComputableInPolyTime.dropDelimited.comp hrest
  have hdesc := ComputableInPolyTime.undelimit.comp hpk
  have hxy := bitsDropWithInput (ComputableInPolyTime.dropDelimited.comp hpk) ht
  have hpairs := bitsDropWithInput (ComputableInPolyTime.dropDelimited.comp he)
    (unary_mul' (.const 2) hw)
  have hpair := bitsDropWithInput hct (.const 1)
  have hparse := hdesc.bitsAppend hxy |>.bitsAppend hpairs |>.bitsAppend hpair
  exact bitsTakeWithInput (hparse.bitsAppend ((bitsReplicate false).comp ho)) ho

theorem cycleUnpublishCircuitFn_len (p : CycleCircuitConfig × List Bool) :
    (cycleUnpublishCircuitFn p).length = p.1.2.2.2.2 := by
  simp only [cycleUnpublishCircuitFn, zeroPadTake, List.length_take, List.length_append,
    List.length_replicate]
  omega

private theorem zeroPadTake_run (A : QuantumTest) (word : List Bool) :
    A.run (zeroPadTake A.inputQubits word) = A.run word := by
  rw [zeroPadTake, quantumTest_run_take_input]
  have hbits : (fun i : Fin A.inputQubits =>
      (word ++ List.replicate A.inputQubits false)[i.val]?.getD false) =
      (fun i : Fin A.inputQubits => word[i.val]?.getD false) := by
    funext i
    by_cases hi : i.val < word.length
    · rw [List.getElem?_append_left hi]
    · simp [List.getElem?_append_right (Nat.le_of_not_gt hi), List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  simp only [QuantumTest.run, QuantumTest.initialState, hbits]

private theorem cycleUnpublishCircuitParse_fields (cfg : CycleCircuitConfig)
    (fields : ClosedCycleFields) (tape padding : List Bool)
    (ht : tape.length = cfg.2.2.2.1)
    (hxy : (fields.points.1 ++ fields.points.2).length = 2 * cfg.2.1) :
    cycleUnpublishCircuitParse (cfg, delimit (quantumINDCPAWord (fields.publish tape).1
      (fields.publish tape).2.1 (fields.publish tape).2.2) ++ padding) =
      fields.pp ++ (fields.points.1 ++ fields.points.2) ++ fields.pairWord ++
        fields.challengeWord := by
  let xy := fields.points.1 ++ fields.points.2
  have hkeys : fields.publish tape =
      (delimit fields.pp ++ (tape ++ xy), delimit fields.pp ++ (xy ++ fields.pairWord),
        false :: fields.challengeWord) := by
    simp only [ClosedCycleFields.publish, closedPublicKeyWord, xy, List.append_assoc]
  rw [hkeys]
  simp only [cycleUnpublishCircuitParse, undelimit_delimit_append, quantumINDCPAWord,
    Cslib.Encoding.encProd_apply, Cslib.Encoding.encBits_apply, id_eq, dropDelimited_delimit_append, List.drop_succ_cons,
    List.drop_zero, ← ht, List.drop_left]
  change _ ++ (xy ++ fields.pairWord).drop (2 * cfg.2.1) ++ _ = _
  rw [← hxy, List.drop_left]

private theorem cycleUnpublishCircuitParse_publish (F : ActionFamily) (p : Params) (output : ℕ)
    (word tape : List Bool) (ht : tape.length = F.tapeBits p.b)
    (hw : word.length = closedCycleWidth F p) :
    cycleUnpublishCircuitParse (cycleCircuitConfig F p output,
      QuantumTest.padInput (2 * cycleINDCPAWidth F p + 1) (cyclePublishAtTape F p tape word)) =
      word := by
  let d := F.descriptionBits p.b
  let w := F.pointBits p.b
  let J := p.grid.dictionaryList.length
  let fields := readClosedCycle d w J word
  change word.length = d + (4 + 2 * J) * w at hw
  have hw' : word.length = d + 2 * w + (2 * w + J * (2 * w)) := by rw [hw]; ring
  have hxy : (fields.points.1 ++ fields.points.2).length = 2 * w := by
    simp only [fields, readClosedCycle, List.length_append, List.length_take, List.length_drop]
    omega
  trans fields.pp ++ (fields.points.1 ++ fields.points.2) ++ fields.pairWord ++ fields.challengeWord
  · exact cycleUnpublishCircuitParse_fields (cycleCircuitConfig F p output) fields tape _ ht hxy
  change word.take d ++ ((word.drop d).take w ++ (word.drop (d + w)).take w) ++
    (word.drop (d + 2 * w)).take (J * (2 * w)) ++ word.drop (d + 2 * w + J * (2 * w)) = word
  simp only [List.append_assoc, List.drop_take_append_drop]
  rw [show d + 2 * w = (d + w) + w by omega, List.drop_take_append_drop,
    List.drop_take_append_drop, List.take_append_drop]

theorem exists_cycleUnpublishCircuit :
    ∃ (C : (cfg : CycleCircuitConfig) →
      BooleanSampler (cycleUnpublishCircuitWidth cfg) 0 cfg.2.2.2.2) (P : Polynomial ℕ),
      (∀ cfg, (C cfg).size ≤ P.eval (encCycleCircuitConfig cfg).length) ∧
      ∀ cfg raw, raw.length = cycleUnpublishCircuitWidth cfg →
        evalCircuitOutputs (C cfg).code raw = cycleUnpublishCircuitFn (cfg, raw) := by
  obtain ⟨C, P, _, hP, hrun⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    cycleUnpublishCircuitWidth_pt (snd _ _).snd'.snd'.snd' cycleUnpublishCircuitFn_pt
    (fun cfg word _ => cycleUnpublishCircuitFn_len (cfg, word))
  exact ⟨fun cfg => C cfg, P, hP, hrun⟩

theorem cyclePublishAtTape_mem_support (F : ActionFamily) (p : Params) (word tape : List Bool)
    (ht : tape.length = F.tapeBits p.b) :
    cyclePublishAtTape F p tape word ∈ (closedCyclePublish F p word).support := by
  rw [closedCyclePublish_eq, PMF.mem_support_map_iff, BitString.eval_sampleList]
  exact ⟨tape, BitString.mem_support_uniformList_iff.mpr ht, rfl⟩

private theorem cycleFailure_width_le (F : ActionFamily) (p : Params) :
    (quantumINDCPAWord [] [] []).length ≤ cycleINDCPAWidth F p := by
  change 2 ≤ cycleINDCPAWidth F p
  unfold cycleINDCPAWidth cyclePublicWidth cycleEvalWidth
  omega

private theorem cycleUnpublishCircuitParse_failure (F : ActionFamily) (p : Params) (output : ℕ) :
    cycleUnpublishCircuitParse (cycleCircuitConfig F p output,
      QuantumTest.padInput (2 * cycleINDCPAWidth F p + 1) (quantumINDCPAWord [] [] [])) = [] := by
  simp only [cycleUnpublishCircuitParse, QuantumTest.padInput, undelimit_delimit_append,
    show quantumINDCPAWord [] [] [] = [false, false] from rfl, undelimit_false_cons,
    dropDelimited_false_cons, undelimit_nil, dropDelimited_nil, List.drop_nil, List.append_nil]

private theorem unpackCycleFailure (d w t k width : ℕ) :
    let unpacked := do
      let (pk, rest) ← P2.readFrame (quantumINDCPAWord [] [] [])
      let (evk, ct) ← P2.readFrame rest
      closedCycleUnpublish d w t k pk evk ct
    unpacked.getD (List.replicate width false) = List.replicate width false := by
  dsimp only
  have h : closedCycleUnpublish d w t k [] [] [] = none := rfl
  simp only [show quantumINDCPAWord [] [] [] = [false, false] from rfl,
    P2.readFrame, Bind.bind, Option.bind, h, Option.getD_none]

private theorem closedCycleFromINDCPA_failure (F : ActionFamily) (p : Params) :
    closedCycleFromINDCPA F p (quantumINDCPAWord [] [] []) =
      List.replicate (closedCycleWidth F p) false :=
  unpackCycleFailure (F.descriptionBits p.b) (F.pointBits p.b) (F.tapeBits p.b)
    p.grid.dictionaryList.length (closedCycleWidth F p)

private theorem quantumTest_run_replicate_false (A : QuantumTest) (width : ℕ) :
    A.run (List.replicate width false) = A.run [] := by
  have hbits : (fun i : Fin A.inputQubits => (List.replicate width false)[i.val]?.getD false) =
      (fun i : Fin A.inputQubits => ([] : List Bool)[i.val]?.getD false) := by
    funext i
    simp
  simp only [QuantumTest.run, QuantumTest.initialState, hbits]

private theorem cyclePad_len (F : ActionFamily) (p : Params) {view : List Bool}
    (hw : view.length ≤ cycleINDCPAWidth F p) :
    (QuantumTest.padInput (2 * cycleINDCPAWidth F p + 1) view).length =
      2 * cycleINDCPAWidth F p + 1 := by
  simp only [QuantumTest.padInput, List.length_append, List.length_replicate, length_delimit]
  omega

/-- The converse circuit decodes the failure view and every publication with the advertised
field and tape widths. Its publication law holds even for a bad tape. -/
theorem cycleUnpublish_advised (hp : Statements.lem_g_params) (F : ActionFamily)
    (A : QuantumTest.Family) (hA : QuantumTest.PolynomialSize A) :
    ∃ B : QuantumTest.Family, QuantumTest.PolynomialSize B ∧
      (∀ lam, (B lam).inputQubits = 2 * cycleINDCPAWidth F (G.params lam) + 1) ∧
      ∀ lam, (B lam).RunsOnce (A lam) ∧
        ∀ view,
          (view = quantumINDCPAWord [] [] [] ∨
            ∃ word tape, word.length = closedCycleWidth F (G.params lam) ∧
              tape.length = F.tapeBits (G.params lam).b ∧
              view = cyclePublishAtTape F (G.params lam) tape word) →
          (B lam).run (QuantumTest.padInput (B lam).inputQubits view) =
            (A lam).run (closedCycleFromINDCPA F (G.params lam) view) := by
  classical
  obtain ⟨C, P, hP, hsem⟩ := exists_cycleUnpublishCircuit
  let cfg (lam : ℕ) := cycleCircuitConfig F (G.params lam) (A lam).inputQubits
  have hfit (lam : ℕ) : (cfg lam).2.2.2.2 ≤ (A lam).inputQubits := by rfl
  let B (lam : ℕ) := advisedSampler (A lam) (C (cfg lam)) (hfit lam)
  have hout := quantumTest_input_polynomial A hA
  have hcode := cycleCircuitConfig_polynomial hp F hout
  have hsize : PolynomiallyBounded (fun lam => (C (cfg lam)).size) :=
    ((PolynomiallyBounded.polynomial_eval P).comp hcode).mono_of_le fun lam => hP (cfg lam)
  have hinput : PolynomiallyBounded (fun lam => cycleUnpublishCircuitWidth (cfg lam)) := by
    simp only [cfg, cycleUnpublishCircuitWidth_eq]
    exact ((PolynomiallyBounded.const 2).mul (cycleINDCPA_width_polynomial hp F)).add
      (PolynomiallyBounded.const 1)
  refine ⟨B, advisedSampler_poly A _ _ _ (fun lam => C (cfg lam)) _ hA hinput
    (PolynomiallyBounded.const 0) hout hsize, fun _ => rfl, ?_⟩
  intro lam
  refine ⟨advisedSampler_runsOnce _ _ _, fun view hshape => ?_⟩
  let p := G.params lam
  let raw := QuantumTest.padInput (B lam).inputQubits view
  have hraw : raw.length = cycleUnpublishCircuitWidth (cfg lam) := by
    apply cyclePad_len F p
    obtain rfl | ⟨word, tape, hw, ht, rfl⟩ := hshape
    · exact cycleFailure_width_le F p
    · exact (cyclePublishAtTape_width F p ht hw).le
  let coin : QWord 0 := Fin.elim0
  have hu : PMF.uniformOfFintype (QWord 0) = PMF.pure coin := by
    ext bits
    have h : bits = coin := Subsingleton.elim _ _
    simp [PMF.uniformOfFintype_apply, PMF.pure_apply, h, P2.QWord]
  change (advisedSampler (A lam) (C (cfg lam)) (hfit lam)).run raw = _
  rw [advisedSampler_run, hu, PMF.pure_bind]
  have hx := ofFn_samplerInputWord_of_length hraw
  have heq := hsem (cfg lam) raw hraw
  have hstr := List.ofFn_fin_append (samplerInputWord (cycleUnpublishCircuitWidth (cfg lam)) raw) coin
  simp only [hx, List.ofFn_zero, List.append_nil] at hstr
  rw [← hstr, evalCircuitOutputs_code, hstr] at heq
  rw [show samplerView (C (cfg lam)) raw coin = _ from heq]
  change (A lam).run (zeroPadTake (A lam).inputQubits (cycleUnpublishCircuitParse (cfg lam, raw))) = _
  rw [zeroPadTake_run]
  obtain rfl | ⟨word, tape, hw, ht, rfl⟩ := hshape
  · change (A lam).run (cycleUnpublishCircuitParse (cycleCircuitConfig F p _,
      QuantumTest.padInput (2 * cycleINDCPAWidth F p + 1) (quantumINDCPAWord [] [] []))) = _
    rw [cycleUnpublishCircuitParse_failure, closedCycleFromINDCPA_failure,
      quantumTest_run_replicate_false]
  · change (A lam).run (cycleUnpublishCircuitParse (cycleCircuitConfig F p _,
      QuantumTest.padInput (2 * cycleINDCPAWidth F p + 1) (cyclePublishAtTape F p tape word))) = _
    rw [cycleUnpublishCircuitParse_publish F p _ word tape ht hw,
      closedCycle_unpublish F p word hw _ (cyclePublishAtTape_mem_support F p word tape ht)]


end LevelledHE.Lib.GCycle

end
