module

public import LevelledHE.Lib.GCycle.Advised
public import LevelledHE.Lib.GCycle.Codec
public import LevelledHE.Lib.GSetup.ReplayPorts
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import LevelledHE.Lib.GInfraAlt.SamplerCircuit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Probability Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Filter

/-- Every supported DDH word has the published width and a supported description prefix. -/
theorem ddh_support_word (F : ActionFamily) {b : ℕ} (success : F.SetupSucceeds b)
    {word : List Bool} (hw : word ∈ (ddhReal F b).support ∪ (ddhRandom F b).support) :
    word.length = ddhInputWidth F b ∧ F.ValidWord b (word.take (F.descriptionBits b)) := by
  have fromLoc {D : GroupAction b} {pp : List Bool} (hD : F.description b pp = some D)
      (hwidth : pp.length = F.descriptionBits b)
      {x y z w : D.Point} (h : word = encodeDDH D x y z w) :
      word.length = ddhInputWidth F b ∧ F.ValidWord b (word.take (F.descriptionBits b)) := by
    subst word
    have hpp := F.descriptionWord b pp D hD
    have hp := F.pointWidth b pp D hD
    constructor
    · simp [P2.encodeGADH, P2.GroupAction.pointWord, hpp, hwidth, ddhInputWidth, hp]
      omega
    · rw [← hwidth, show encodeDDH D x y z w = pp ++
          (D.pointWord x ++ D.pointWord y ++ D.pointWord z ++ D.pointWord w) by
        simp only [P2.encodeGADH, hpp, List.append_assoc], List.take_left]
      exact (F.descriptionSupport b pp).mpr ⟨D, hD⟩
  rcases hw with hw | hw
  · rw [ddhReal, PMF.mem_support_bind_iff] at hw
    obtain ⟨o, ho, hword⟩ := hw
    obtain ⟨pp, D, rfl, hD, hpp⟩ := conditionedSetup_support F success ho
    simp only [Option.bind_some, hD, P2.gadhReal, Bind.bind, Pure.pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hword
    obtain ⟨x, _, a, _, r, _, hword⟩ := hword
    exact fromLoc hD hpp hword
  · rw [ddhRandom, PMF.mem_support_bind_iff] at hw
    obtain ⟨o, ho, hword⟩ := hw
    obtain ⟨pp, D, rfl, hD, hpp⟩ := conditionedSetup_support F success ho
    simp only [Option.bind_some, hD, P2.gadhRandom, Bind.bind, Pure.pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hword
    obtain ⟨x, _, a, _, r, _, u, _, hword⟩ := hword
    exact fromLoc hD hpp hword

/-- The nonuniform configuration fixes description width, point width, seed width, actor
word, and the preprocessing bit. -/
abbrev ActCircuitConfig := ℕ × (ℕ × ℕ) × (List Bool × Bool)

def encActCircuitConfig : ActCircuitConfig ↪ List Bool :=
  encProd encUnary (encProd (encProd encUnary encUnary) (encProd encBits encBool))

def actCircuitWidth (cfg : ActCircuitConfig) : ℕ := cfg.1 + 4 * cfg.2.1.1

def actCircuitPrefixWidth (cfg : ActCircuitConfig) : ℕ := cfg.1 + 3 * cfg.2.1.1

def actCircuitReplay (eval : Lib.GSetup.CappedActReplayInput → List Bool)
    (p : ActCircuitConfig × List Bool) : List Bool :=
  let word := p.2.take (actCircuitWidth p.1)
  let cut := actCircuitPrefixWidth p.1
  let pt := p.1.2.1.1
  let zeros := List.replicate pt false
  let raw := eval (p.2.drop (actCircuitWidth p.1),
    (word.take p.1.1, p.1.2.2.1, word.drop cut), zeros)
  if p.1.2.2.2 then word.take cut ++ (if raw.length = pt then raw else zeros) else word

private theorem actCircuitWidth_pt :
    ComputableInPolyTime actCircuitWidth encActCircuitConfig encUnary := by
  exact unary_add' (fst _ _) (unary_mul' (.const 4) (snd _ _).fst'.fst')

private theorem actCircuitCoins_pt :
    ComputableInPolyTime (fun cfg : ActCircuitConfig => cfg.2.1.2)
      encActCircuitConfig encUnary :=
  (snd _ _).fst'.snd'

theorem actCircuitReplay_pt {eval : Lib.GSetup.CappedActReplayInput → List Bool}
    (heval : ComputableInPolyTime eval Lib.GSetup.encCappedActReplayInput encBits) :
    ComputableInPolyTime (actCircuitReplay eval) (encProd encActCircuitConfig encBits) encBits := by
  let enc := encProd encActCircuitConfig encBits
  let i : ActCircuitConfig × List Bool → ActCircuitConfig := Prod.fst
  have hi : ComputableInPolyTime i enc encActCircuitConfig := fst _ _
  have hw := actCircuitWidth_pt.comp hi
  have hpp := hi.fst'
  have hpt := hi.snd'.fst'.fst'
  have hcut : ComputableInPolyTime (fun p => actCircuitPrefixWidth (i p)) enc encUnary :=
    unary_add' hpp (unary_mul' (.const 3) hpt)
  have hinput : ComputableInPolyTime Prod.snd enc encBits := snd _ _
  have hword := bitsTakeWithInput hinput hw
  have hzeros := (bitsReplicate false).comp hpt
  have hpoint := bitsDropWithInput hword hcut
  have hfields := (bitsTakeWithInput hword hpp).prod (hi.snd'.snd'.fst'.prod hpoint)
  have hraw := heval.comp ((bitsDropWithInput hinput hw).prod
    (hfields.prod hzeros))
  have hmatch := ComputableInPolyTime.beq (length_bits.comp hraw) hpt
  exact (ComputableInPolyTime.ite hi.snd'.snd'.snd' ((bitsTakeWithInput hword hcut).bitsAppend
    (.ite hmatch hraw hzeros)) hword).of_enc_eq (fun p => by simp [actCircuitReplay, i])

theorem actCircuitReplay_length (eval : Lib.GSetup.CappedActReplayInput → List Bool)
    (cfg : ActCircuitConfig) (word : List Bool)
    (hw : actCircuitWidth cfg ≤ word.length) :
    (actCircuitReplay eval (cfg, word)).length = actCircuitWidth cfg := by
  unfold actCircuitReplay
  split
  · rw [List.length_append]
    have hc : actCircuitPrefixWidth cfg ≤ actCircuitWidth cfg := by
      unfold actCircuitPrefixWidth actCircuitWidth
      omega
    rw [List.length_take, List.length_take, Nat.min_eq_left hw, Nat.min_eq_left hc]
    split <;> simp_all [actCircuitWidth, actCircuitPrefixWidth] <;> omega
  · exact (List.length_take ..).trans (Nat.min_eq_left hw)

theorem actCircuitReplay_exists {eval : Lib.GSetup.CappedActReplayInput → List Bool}
    (heval : ComputableInPolyTime eval Lib.GSetup.encCappedActReplayInput encBits) :
    ∃ (circuits : (cfg : ActCircuitConfig) →
      BooleanSampler (actCircuitWidth cfg) cfg.2.1.2 (actCircuitWidth cfg)) (P : Polynomial ℕ),
      (∀ cfg, (circuits cfg).size ≤ P.eval (encActCircuitConfig cfg).length) ∧
      ∀ cfg word, word.length = actCircuitWidth cfg + cfg.2.1.2 →
        evalCircuitOutputs (circuits cfg).code word = actCircuitReplay eval (cfg, word) := by
  obtain ⟨C, P, _, hP, hsem⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    (unary_add' actCircuitWidth_pt actCircuitCoins_pt) actCircuitWidth_pt
    (actCircuitReplay_pt heval) (fun cfg word hw =>
      actCircuitReplay_length eval cfg word (by omega))
  exact ⟨C, P, hP, hsem⟩

def acyclicConfig (F : ActionFamily) (P : Polynomial ℕ) (b : ℕ) (bit : Bool) : ActCircuitConfig :=
  (F.descriptionBits b, (F.pointBits b, P.eval b), (writeBits b 1, bit))

theorem acyclicConfig_width (F : ActionFamily) (P : Polynomial ℕ) (b : ℕ) (bit : Bool) :
    actCircuitWidth (acyclicConfig F P b bit) = ddhInputWidth F b := rfl

theorem acyclicReplay_law (F : ActionFamily) (P : Polynomial ℕ)
    (evaluate : Lib.GSetup.CappedActReplayInput → List Bool)
    (heval : ∀ b pp actor point fallback, F.ValidWord b pp → actor.length = b →
      point.length = F.pointBits b → ∀ fuel, P.eval b ≤ fuel →
      (ProbComp.eval (F.act (pp, actor, point))).map
          (fun result => if result.length = point.length then result else fallback) =
        (BitString.uniformList fuel).map fun clock => evaluate (clock, (pp, actor, point), fallback))
    (b : ℕ) (bit : Bool) (word : List Bool)
    (hw : word.length = ddhInputWidth F b) (hvalid : F.ValidWord b (word.take (F.descriptionBits b))) :
    closedAcyclicPreprocess F b bit word =
      (BitString.uniformList (P.eval b)).map fun tape =>
        actCircuitReplay evaluate (acyclicConfig F P b bit, word ++ tape) := by
  let cut := F.descriptionBits b + 3 * F.pointBits b
  let fallback := List.replicate (F.pointBits b) false
  let fix (raw : List Bool) := if raw.length = F.pointBits b then raw else fallback
  have hprep (tape : List Bool) :
      actCircuitReplay evaluate (acyclicConfig F P b bit, word ++ tape) =
        if bit then word.take cut ++ fix
          (evaluate (tape, (word.take (F.descriptionBits b), writeBits b 1, word.drop cut), fallback))
        else word := by
    unfold actCircuitReplay
    rw [acyclicConfig_width, ← hw, List.take_left, List.drop_left]
    rfl
  cases bit with
  | false =>
    simp only [closedAcyclicPreprocess, Bool.false_eq_true, ite_false]
    conv_rhs => enter [1, tape]; rw [hprep]
    simp only [Bool.false_eq_true, ite_false]
    exact (PMF.map_const ..).symm
  | true =>
    simp only [closedAcyclicPreprocess, ite_true, ProbComp.eval_bind, ProbComp.eval_pure]
    let pp := word.take (F.descriptionBits b)
    let point := word.drop cut
    have hpoint : point.length = F.pointBits b := by
      simp only [point, List.length_drop, cut, hw, ddhInputWidth]
      omega
    have hactor : (writeBits b 1).length = b := by simp [writeBits]
    have hrep := heval b pp (writeBits b 1) point fallback hvalid hactor hpoint (P.eval b) le_rfl
    conv_rhs => enter [1, tape]; rw [hprep]
    simp only [ite_true]
    change (ProbComp.eval (F.act (pp, writeBits b 1, point))).map (fun raw => word.take cut ++ fix raw) = _
    have hrep' : (ProbComp.eval (F.act (pp, writeBits b 1, point))).map fix =
        (BitString.uniformList (P.eval b)).map
          (fun tape => evaluate (tape, (pp, writeBits b 1, point), fallback)) := by
      simpa only [hpoint, fix] using hrep
    have hf (raw : List Bool) : fix (fix raw) = fix raw := by
      by_cases hraw : raw.length = F.pointBits b
      · simp [fix, hraw]
      · simp [fix, hraw, fallback]
    calc
      _ = ((ProbComp.eval (F.act (pp, writeBits b 1, point))).map fix).map
          (fun raw => word.take cut ++ fix raw) := by
        rw [PMF.map_comp]
        congr 1
        funext raw
        simp only [Function.comp_apply, hf]
      _ = _ := by rw [hrep', PMF.map_comp]; rfl

private theorem acyclicConfig_length_le (F : ActionFamily) (P : Polynomial ℕ)
    (b : ℕ) (bit : Bool) :
    (encActCircuitConfig (acyclicConfig F P b bit)).length ≤
      16 * (F.descriptionBits b + F.pointBits b + P.eval b + b + 1) := by
  have hu (n : ℕ) : (encUnary n).length = n := List.length_replicate
  simp only [encActCircuitConfig, acyclicConfig, length_encProd, hu, encBits_apply,
    encBool_apply, List.length_cons, List.length_nil, List.length_ofFn, writeBits]
  omega

theorem acyclicPreprocess_circuits (F : ActionFamily) (A : P2.QuantumTest.Family)
    (hwidth : ∀ᶠ lam : ℕ in atTop, (A lam).inputQubits = ddhInputWidth F (G.params lam).b) :
    ∃ (P : Polynomial ℕ) (B : ℕ → Bool → P2.QuantumTest), ∀ᶠ lam : ℕ in atTop,
      let p := G.params lam
      let real := ddhReal F p.b
      let random := ddhRandom F p.b
      ∀ bit, (B lam bit).inputQubits = ddhInputWidth F p.b ∧
        (B lam bit).RunsOnce (A lam) ∧ (B lam bit).size ≤ (A lam).size + P.eval lam ∧
        ∀ word ∈ real.support ∪ random.support, (B lam bit).run word =
          (closedAcyclicPreprocess F p.b bit word).bind (A lam).run := by
  classical
  obtain ⟨fuel, evaluate, hcompute, hlaw⟩ := Lib.GSetup.actionFamily_cappedAct_replay F
  obtain ⟨C, gateBound, hCsize, hCsem⟩ := actCircuitReplay_exists hcompute
  let b (lam : ℕ) := (G.params lam).b
  let config (lam : ℕ) (bit : Bool) := acyclicConfig F fuel (b lam) bit
  let B (lam : ℕ) (bit : Bool) := if h : actCircuitWidth (config lam bit) ≤ (A lam).inputQubits
    then advisedSampler (A lam) (C (config lam bit)) h else A lam
  let encBound (lam : ℕ) := 16 *
    (F.descriptionBits (b lam) + F.pointBits (b lam) + fuel.eval (b lam) + b lam + 1)
  have hb : PolynomiallyBounded b := Lib.GSetup.params_b_polynomiallyBounded
  have hdesc := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have hpt := F.pointSize.comp hb
  have hcoin := (PolynomiallyBounded.polynomial_eval fuel).comp hb
  have hw := Lib.GSetup.ddhInputWidth_polynomiallyBounded F
  have henc : PolynomiallyBounded encBound :=
    (PolynomiallyBounded.const 16).mul ((((hdesc.add hpt).add hcoin).add hb).add (PolynomiallyBounded.const 1))
  let g (lam : ℕ) := gateBound.eval (encBound lam)
  have hg : PolynomiallyBounded g := (PolynomiallyBounded.polynomial_eval gateBound).comp henc
  let overhead (lam : ℕ) := ddhInputWidth F (b lam) + (fuel.eval (b lam) + g lam + 1) +
    (2 * fuel.eval (b lam) + 34 * (3 * g lam + ddhInputWidth F (b lam)))
  have hover : PolynomiallyBounded overhead := by
    change PolynomiallyBounded (fun lam => ddhInputWidth F (b lam) + (fuel.eval (b lam) + g lam + 1) +
      (2 * fuel.eval (b lam) + 34 * (3 * g lam + ddhInputWidth F (b lam))))
    exact (hw.add ((hcoin.add hg).add (PolynomiallyBounded.const 1))).add
      (((PolynomiallyBounded.const 2).mul hcoin).add ((PolynomiallyBounded.const 34).mul
        (((PolynomiallyBounded.const 3).mul hg).add hw)))
  obtain ⟨P, hP⟩ := hover.exists_polynomial_le
  refine ⟨P, B, ?_⟩
  filter_upwards [hwidth, Lib.GSetup.params_b_tendsto.eventually (Lib.GSetup.setupSucceeds_eventually F)] with lam hw hs
  dsimp only
  intro bit
  let cfg := config lam bit
  have hfit : actCircuitWidth cfg ≤ (A lam).inputQubits := by
    rw [hw]; exact le_rfl
  have hB : B lam bit = advisedSampler (A lam) (C cfg) hfit := by simp [B, cfg, hfit]
  refine ⟨by rw [hB, advisedSampler_inputQubits]; rfl,
    by simpa only [hB] using advisedSampler_runsOnce (A lam) (C cfg) hfit, ?_, ?_⟩
  · rw [hB]
    have hgate : (C cfg).size ≤ g lam :=
      (hCsize cfg).trans (gateBound.monotone_eval (acyclicConfig_length_le F fuel (b lam) bit))
    have hsize := advisedSampler_size (A lam) (C cfg) hfit
    have hp := (hP lam).2
    change (advisedSampler (A lam) (C cfg) hfit).size ≤ (A lam).size + P.eval lam
    unfold overhead g at hp
    change (C cfg).size ≤ gateBound.eval (encBound lam) at hgate
    unfold samplerScratch at hsize
    change (advisedSampler (A lam) (C cfg) hfit).size ≤ (A lam).size +
      (ddhInputWidth F (b lam) + (fuel.eval (b lam) + (C cfg).size + 1) +
        (2 * fuel.eval (b lam) + 34 * (3 * (C cfg).size + ddhInputWidth F (b lam)))) at hsize
    omega
  · intro word hword
    obtain ⟨hw, hv⟩ := ddh_support_word F hs hword
    rw [hB, advisedSampler_run, acyclicReplay_law F fuel evaluate hlaw _ _ _ hw hv]
    rw [BitString.uniformList, PMF.map_comp, PMF.bind_map]
    congr 1
    funext tape
    congr 1
    have hx : List.ofFn (samplerInputWord (actCircuitWidth cfg) word) = word := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, hw]; rfl
      · intro j hj hj'
        simp [samplerInputWord, List.getElem?_eq_getElem hj']
    have heq := hCsem cfg (word ++ List.ofFn tape) (by
      simp only [List.length_append, List.length_ofFn, hw]
      rfl)
    rw [← hx, ← List.ofFn_fin_append, evalCircuitOutputs_code] at heq
    rw [List.ofFn_fin_append, hx] at heq
    exact heq

end LevelledHE.Lib.GCycle

end
