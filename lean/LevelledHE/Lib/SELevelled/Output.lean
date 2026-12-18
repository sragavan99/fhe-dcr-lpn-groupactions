module

public import LevelledHE.Lib.SELevelled.HistoryTails
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

/-- Present layer-zero wires carry one correct fresh or constant lane. -/
theorem initial_correct {lam L m : ℕ} {data : SE.LevelledKeyData} (ht : SE.SetupTests lam)
    (h : KeyDataFacts (SE.params lam) L data) (C : SE.SchemeCircuit m)
    (μ : Fin m → Bool) (cs : List (List Bool))
    (henc : ∀ i : Fin m, cs.getD i [] ∈ (SE.freshEnc lam (data.words (SE.params lam)).pk (μ i)).run.eval.support)
    (w : Wire m C.size) (hw : SE.isNode C data.ek.L w 0 = true) :
    ∃ c, SE.initialBundles (SE.params lam) data.ek.N C cs w = [c] ∧
      SE.CorrectLane data.ek.N (data.exponents.getD 0 0) c (SE.wireValue C μ w) := by
  let p := SE.params lam
  cases w with
  | input i =>
    have hi := henc i
    rw [ordinary_public_word h] at hi
    obtain ⟨c, hc, hword⟩ := SEClosed.freshEnc_pair ht h.modulus h.keyModulus
      h.base_lt h.base_unit (μ i) hi
    obtain ⟨r, hr⟩ := hc.1
    have hwidth : data.ek.N ^ 2 < 2 ^ (4 * p.t) := SEClosed.pair_field_bound h.keyModulus
    have hpair : SE.pairOfWord p.t (SE.pairWord p.t c) = c := by
      simpa only [List.append_nil] using SEClosed.pairOfWord_pairWord [] ⟨
        hr.1.1.1.trans hwidth, hr.1.1.2.trans hwidth⟩
    refine ⟨c, ?_, hc⟩
    rw [SE.initialBundles, SE.readInputPair, hword, hpair, ite_eq_left hr.1]
  | gate g =>
    have hk : Wire.gate g ∈ SE.keptWires C := ((isNode_iff C _ _ _).1 hw).2.1
    have hlen := initial_length C p data.ek.N cs data.ek.L (.gate g) hw
    rw [SE.initialBundles, ite_eq_left hk] at hlen ⊢
    cases hop : (C.program.lines g).op with
    | nand | ident => simp only [hop, List.length_nil, Nat.zero_ne_one] at hlen
    | const b =>
      have hb : SE.wireValue C μ (.gate g) = b := by
        change C.program.eval SE.schemeInterpretation μ g = b
        rw [← C.program.lines_eval SE.schemeInterpretation μ g]
        unfold Line.eval
        generalize C.program.lines g = line at hop ⊢
        rcases line with ⟨op, wires⟩
        cases hop
        rfl
      rw [hb]
      exact ⟨_, rfl, SEClosed.correctLane_constantPair h.keyModulus
        (SESecurity.one_lt_of_isModulus h.modulus) b⟩

private theorem decrypt_bundle {lam L : ℕ} {data : SE.LevelledKeyData} (ht : SE.SetupTests lam)
    (h : KeyDataFacts (SE.params lam) L data) (B : List SE.Pair)
    (hB : B.length = (SE.params lam).nu) (hr : ∀ c ∈ B, SE.PairInRange data.ek.N c) :
    SE.levelledDec lam (data.words (SE.params lam)).sk (B.flatMap (SE.pairWord (SE.params lam).t)) =
      majorityBit (B.map (SE.bitX data.ek.N
        (data.exponents.getD (L * ((SE.params lam).Gamma + 1)) 0))) := by
  let p := SE.params lam
  let x := data.exponents.getD (L * (p.Gamma + 1)) 0
  have hsk : SE.readSecretKey p.toTransitionParams (data.words p).sk = some (data.ek.N, x) := by
    rw [ordinary_secret_word h]
    exact SEClosed.readSecretKey_secretKeyWord h.keyModulus (exponent_getD_lt h _)
  have hwidth : data.ek.N ^ 2 < 2 ^ (4 * p.t) := SEClosed.pair_field_bound h.keyModulus
  have hread : SE.readPairArray p.t p.nu (B.flatMap (SE.pairWord p.t)) = B := by
    rw [← hB]
    simpa only [List.append_nil] using SEClosed.readPairArray_flatMap [] (B := B)
      (fun c hc => ⟨(hr c hc).1.trans hwidth, (hr c hc).2.trans hwidth⟩)
  have hlen : (B.flatMap (SE.pairWord p.t)).length = 8 * p.t * p.nu := by
    rw [SEClosed.length_flatMap_pairWord, hB]
  have htake : ((B.flatMap (SE.pairWord p.t)).take (8 * p.t * p.nu + 1)).length = 8 * p.t * p.nu := by
    rw [List.take_of_length_le (hlen.trans_le (Nat.le_succ _)), hlen]
  change SE.levelledDec lam (data.words p).sk (B.flatMap (SE.pairWord p.t)) = _
  rw [SE.levelledDec, ite_eq_left (SEClosed.testsPass_of_tests ht)]
  change (match SE.readSecretKey p.toTransitionParams (data.words p).sk with
    | none => false
    | some (N, x) =>
      if ((B.flatMap (SE.pairWord p.t)).take (8 * p.t * p.nu + 1)).length = 8 * p.t * p.nu then
        majorityBit ((SE.readPairArray p.t p.nu (B.flatMap (SE.pairWord p.t))).map (SE.bitX N x))
      else false) = _
  simp only [hsk, ite_eq_left htake, hread]
  rfl

set_option maxHeartbeats 500000 in
/-- The final word decodes to the output bundle's majority. At depth zero the sole
correct lane is replicated, so the error vanishes. This follows Part I's
Lib.Lanes.eval_error_of_tails with the SE pair codecs. -/
theorem eval_output_error {lam L m : ℕ} {data : SE.LevelledKeyData} (ht : SE.SetupTests lam)
    (h : KeyDataFacts (SE.params lam) L data) (C : SE.SchemeCircuit m) (hd : SE.schemeDepth C ≤ L)
    (μ : Fin m → Bool) (cs : List (List Bool))
    (henc : ∀ i : Fin m, cs.getD i [] ∈ (SE.freshEnc lam (data.words (SE.params lam)).pk (μ i)).run.eval.support)
    (hstep : NodeTails C lam data.ek cs μ
      (fun i => data.exponents.getD (i * ((SE.params lam).Gamma + 1)) 0)) :
    let p := SE.params lam
    let keys := data.words p
    let failure := Pr[(SE.DrawComp.run (SE.levelledEval lam keys.evk ⟨m, C⟩ cs)).eval,
      {c | SE.levelledDec lam keys.sk c ≠ C.eval SE.schemeInterpretation μ 0}]
    (L = 0 → failure = 0) ∧ (1 ≤ L →
      failure ≤ (2 : ℝ) ^ L * Real.exp (-(LevelledHE.nuL lam L : ℝ) / 50) +
        Real.exp (-(p.nu : ℝ) / 4)) := by
  dsimp only
  let p := SE.params lam
  let w := SE.outWire C
  let x (k : ℕ) := data.exponents.getD (k * (p.Gamma + 1)) 0
  have hd' : SE.schemeDepth C ≤ data.ek.L := h.depth.symm ▸ hd
  have hw : SE.isNode C data.ek.L w data.ek.L = true := outWire_isNode C hd'
  simp only [SE.levelledEval, SEClosed.testsPass_of_tests ht, ite_true, SE.levelledEvalAt,
    ordinary_evalKey h, ite_eq_right (not_lt_of_ge hd'), eval_draw_bind, eval_draw_pure]
  let history := (SE.DrawComp.run (SE.evalHistory lam p data.ek C cs data.ek.L)).eval
  let encode (past : List (Wire m C.size → List SE.Pair)) :=
    let out := (past.headD fun _ => []) w
    (if data.ek.L = 0 then List.replicate p.nu (out.headD (1, 1)) else out).flatMap (SE.pairWord p.t)
  let E : Set (List Bool) :=
    {c | SE.levelledDec lam (data.words p).sk c ≠ C.eval SE.schemeInterpretation μ 0}
  change (L = 0 → Pr[history.bind (PMF.pure ∘ encode), E] = 0) ∧
    (1 ≤ L → Pr[history.bind (PMF.pure ∘ encode), E] ≤ _)
  rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  constructor
  · intro hL
    have hk := h.depth.trans hL
    unfold history
    rw [hk, eval_history_zero, PMF.toOuterMeasure_pure_apply]
    have hw' := hw
    rw [hk] at hw'
    obtain ⟨c, hsingle, hcorrect⟩ := initial_correct ht h C μ cs henc w hw'
    obtain ⟨r, hr⟩ := hcorrect.1
    let B := List.replicate p.nu c
    have hB : B.length = p.nu := List.length_replicate
    have hrange : ∀ b ∈ B, SE.PairInRange data.ek.N b := by
      intro b hb
      have he : b = c := (List.mem_replicate.mp hb).2
      exact he.symm ▸ hr.1.1
    have hword : encode [SE.initialBundles p data.ek.N C cs] = B.flatMap (SE.pairWord p.t) := by
      dsimp only [encode, List.headD_cons]
      rw [ite_eq_left hk, hsingle]
      rfl
    have hclean : [SE.initialBundles p data.ek.N C cs] ∉ encode ⁻¹' E := by
      change ¬ SE.levelledDec lam (data.words p).sk (encode _) ≠ C.eval SE.schemeInterpretation μ 0
      rw [hword, decrypt_bundle ht h B hB hrange]
      dsimp only [B]
      rw [List.map_replicate, Sanity.Levelled.majorityBit_replicate _ (nu_pos lam), hL, Nat.zero_mul]
      exact not_not_intro hcorrect.2
    rw [ite_eq_right hclean, ENNReal.toReal_zero]
  · intro hL
    have hn : data.ek.L ≠ 0 := (h.depth.symm ▸ (show 0 < L from hL)).ne'
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hinit (u : Wire m C.size) (hu : SE.isNode C data.ek.L u 0 = true) :
        SE.GoodBundle data.ek.N (x 0) (SE.initialBundles p data.ek.N C cs u) (SE.wireValue C μ u) := by
      obtain ⟨c, hc, hgood⟩ := initial_correct ht h C μ cs henc u hu
      have hc' : SE.initialBundles p data.ek.N C cs u = [c] := hc
      rw [hc']
      simpa only [x, Nat.zero_mul] using SEClosed.goodBundle_singleton hgood
    let bound (k : ℕ) :=
      (2 : ℝ) ^ k * Real.exp (-(LevelledHE.nuL lam k : ℝ) / 50) + Real.exp (-(p.nu : ℝ) / 4)
    let F : Set (List (Wire m C.size → List SE.Pair)) :=
      {past | majorityBit (((past.headD fun _ => []) w).map (SE.bitX data.ek.N (x data.ek.L))) ≠
        C.eval SE.schemeInterpretation μ 0}
    have hbound : Pr[history, F] ≤ bound data.ek.L :=
      final_vote_le C lam data.ek cs μ x hk hd' hinit hstep
    change Pr[history, encode ⁻¹' E] ≤ bound L
    refine (show Pr[history, encode ⁻¹' E] ≤ Pr[history, F] from ?_).trans
      (hbound.trans (le_of_eq (congrArg bound h.depth)))
    apply PMF.toOuterMeasure_toReal_mono_on_support history
    intro past hp hbad
    let B := (past.headD (fun _ => [])) w
    have hB : B.length = p.nu := by
      have hl := length_of_mem_evalHistory C lam p data.ek cs data.ek.L hp w hw
      rw [ite_eq_right hn, SE.laneCount, ite_eq_left ⟨rfl, rfl⟩] at hl
      exact hl
    have hrange : ∀ b ∈ B, SE.PairInRange data.ek.N b := fun _ hb =>
      range_history C lam data.ek h.keyModulus (SESecurity.one_lt_of_isModulus h.modulus) cs
        data.ek.L hp w hw hb
    simp only [Set.mem_preimage, E, encode, Set.mem_ofPred_eq, ite_eq_right hn] at hbad
    rw [decrypt_bundle ht h B hB hrange] at hbad
    change majorityBit (B.map (SE.bitX data.ek.N (x data.ek.L))) ≠ _
    rw [congrArg x h.depth]
    exact hbad

end LevelledHE.Lib.SELevelled

end
