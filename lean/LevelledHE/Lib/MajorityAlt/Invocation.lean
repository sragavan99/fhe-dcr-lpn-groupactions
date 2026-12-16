module

public import LevelledHE.Defs.Adversary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Probability.PMF.Bind

/-! Two exact-time calls to one probabilistic test, with private work tapes for each call. -/

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Probability Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Turing.MultiTapeMachine.Sequential

variable {k : ℕ} {Q : Type}

private abbrev firstCall (M : MultiTapePTM k Bool Q) : MultiTapePTM (k + 2 + (k + 2)) Bool Q :=
  M.inputFromTape.extendTapes (Fin.castAddEmb (k + 2))

private abbrev secondCall (M : MultiTapePTM k Bool Q) : MultiTapePTM (k + 2 + (k + 2)) Bool Q :=
  M.inputFromTape.extendTapes (Fin.natAddEmb (k + 2))

/-- Use two banks of work tapes so that neither call has to rewind or clear the other's tapes. -/
noncomputable abbrev twoCalls (M : MultiTapePTM k Bool Q) :
    MultiTapePTM (k + 2 + (k + 2)) Bool (Q ⊕ Q) :=
  (M.inputFromTape.extendTapes (Fin.castAddEmb (k + 2))).seq
    (M.inputFromTape.extendTapes (Fin.natAddEmb (k + 2)))

private def firstCfg {w₁ w₂ outer : List Bool} (pos : Fin (outer.length + 2))
    (c₁ : Config k Bool Q Empty w₁) (c₂ : Config k Bool Q Empty w₂) :
    Config (k + 2 + (k + 2)) Bool Q Empty outer :=
  let v₁ := InputFromTape.config true c₁ outer pos
  let v₂ := InputFromTape.config true c₂ outer pos
  v₁.embed (Fin.castAddEmb (k + 2))
    (Fin.append (fun _ => fun _ => none) v₂.tapes.workTapes)
    (Fin.append (fun _ => 0) v₂.tapes.workTapePos)

private def secondCfg {w₁ w₂ outer : List Bool} (pos : Fin (outer.length + 2))
    (c₁ : Config k Bool Q Empty w₁) (c₂ : Config k Bool Q Empty w₂) :
    Config (k + 2 + (k + 2)) Bool Q Empty outer :=
  let v₁ := InputFromTape.config true c₁ outer pos
  let v₂ := InputFromTape.config true c₂ outer pos
  v₂.embed (Fin.natAddEmb (k + 2))
    (Fin.append v₁.tapes.workTapes (fun _ => fun _ => none))
    (Fin.append v₁.tapes.workTapePos (fun _ => 0))

private theorem eval_firstCall (M : MultiTapePTM k Bool Q) {w₁ w₂ outer : List Bool}
    (pos : Fin (outer.length + 2)) (c₁ : Config k Bool Q Empty w₁) (c₂ : Config k Bool Q Empty w₂)
    (fuel : ℕ) :
    ((firstCall M).runClosedConfigFrom fuel (firstCfg pos c₁ c₂)).eval =
      (M.runClosedConfigFrom fuel c₁).eval.map (fun final => firstCfg pos final c₂) := by
  simp only [firstCall, firstCfg, MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed,
    MultiTapePTM.runConfigFrom_inputFromTape, ProbComp.eval_map, PMF.map_comp]
  rfl

private theorem eval_secondCall (M : MultiTapePTM k Bool Q) {w₁ w₂ outer : List Bool}
    (pos : Fin (outer.length + 2)) (c₁ : Config k Bool Q Empty w₁) (c₂ : Config k Bool Q Empty w₂)
    (fuel : ℕ) :
    ((secondCall M).runClosedConfigFrom fuel (secondCfg pos c₁ c₂)).eval =
      (M.runClosedConfigFrom fuel c₂).eval.map (fun final => secondCfg pos c₁ final) := by
  simp only [secondCall, secondCfg, MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed,
    MultiTapePTM.runConfigFrom_inputFromTape, ProbComp.eval_map, PMF.map_comp]
  rfl

private theorem next_call (M : MultiTapePTM k Bool Q) {w₁ w₂ outer : List Bool}
    (pos : Fin (outer.length + 2)) (c₁ : Config k Bool Q Empty w₁) :
    start (secondCall M) (firstCfg pos c₁ (M.initialConfig w₂)) =
      secondCfg pos c₁ ((M.initialConfig w₂).prependOutput c₁.tapes.output) := by
  apply Config.ext
  · simp only [start, firstCfg, secondCfg, Config.embed, embed_castAdd, embed_natAdd,
      Fin.append_left, Fin.append_right, InputFromTape.config, Cfg.withState,
      MultiTapePTM.inputFromTape, extendTapes_initial,
      inputFromTape_initial, initialConfig, Cfg.init, Config.prependOutput, Cfg.prependOutput,
      inCfg, List.append_nil]
  · funext op
    exact op.elim

/-- The start of the two tests with their respective words already on the virtual input tapes. -/
noncomputable def twoCallsStart (M : MultiTapePTM k Bool Q) (w₁ w₂ outer : List Bool)
    (pos : Fin (outer.length + 2)) (pre : List Bool) :
    Config (k + 2 + (k + 2)) Bool (Q ⊕ Q) Empty outer :=
  let v₁ := InputFromTape.config true ((M.initialConfig w₁).prependOutput pre) outer pos
  let v₂ := InputFromTape.config true (M.initialConfig w₂) outer pos
  let cfg := v₁.embed (Fin.castAddEmb (k + 2))
    (Fin.append (fun _ => fun _ => none) v₂.tapes.workTapes)
    (Fin.append (fun _ => 0) v₂.tapes.workTapePos)
  left (M.inputFromTape.extendTapes (Fin.natAddEmb (k + 2))) cfg

private theorem firstCall_law (M : MultiTapePTM k Bool Q) {w₁ w₂ outer : List Bool}
    (pos : Fin (outer.length + 2)) (pre : List Bool) (t₁ : ℕ) :
    ((firstCall M).runClosedConfigFrom t₁
        (firstCfg pos ((M.initialConfig w₁).prependOutput pre) (M.initialConfig w₂))).eval =
      (M.runClosedConfigFrom t₁ (M.initialConfig w₁)).eval.map
        (fun c₁ => firstCfg pos (c₁.prependOutput pre) (M.initialConfig w₂)) := by
  rw [eval_firstCall, MultiTapePTM.runClosedConfigFrom_prependOutput, ProbComp.eval_map, PMF.map_comp]
  rfl

private theorem secondCall_law (M : MultiTapePTM k Bool Q) {w₁ w₂ outer : List Bool}
    (pos : Fin (outer.length + 2)) (c₁ : Config k Bool Q Empty w₁) (t₂ : ℕ) :
    ((secondCall M).runClosedConfigFrom t₂
        (start (secondCall M) (firstCfg pos c₁ (M.initialConfig w₂)))).eval =
      (M.runClosedConfigFrom t₂ (M.initialConfig w₂)).eval.map
        (fun c₂ => secondCfg pos c₁ (c₂.prependOutput c₁.tapes.output)) := by
  rw [next_call, eval_secondCall, MultiTapePTM.runClosedConfigFrom_prependOutput, ProbComp.eval_map,
    PMF.map_comp]
  rfl

private theorem twoCalls_config_law (M : MultiTapePTM k Bool Q) (w₁ w₂ outer : List Bool)
    (pos : Fin (outer.length + 2)) (pre : List Bool) (t₁ t₂ : ℕ)
    (h₁ : ∀ c ∈ (M.runClosedConfigFrom t₁ (M.initialConfig w₁)).eval.support, c.tapes.state = none)
    (h₂ : ∀ c ∈ (M.runClosedConfigFrom t₂ (M.initialConfig w₂)).eval.support, c.tapes.state = none) :
    ((twoCalls M).runClosedConfigFrom (t₁ + t₂) (twoCallsStart M w₁ w₂ outer pos pre)).eval =
      ((M.runClosedConfigFrom t₁ (M.initialConfig w₁)).eval).bind (fun c₁ =>
        ((M.runClosedConfigFrom t₂ (M.initialConfig w₂)).eval).map (fun c₂ =>
          right (secondCfg pos (c₁.prependOutput pre)
            (c₂.prependOutput (pre ++ c₁.tapes.output))))) := by
  change ((twoCalls M).runClosedConfigFrom (t₁ + t₂)
    (left (secondCall M) (firstCfg pos ((M.initialConfig w₁).prependOutput pre)
      (M.initialConfig w₂)))).eval = _
  rw [show twoCalls M = (firstCall M).seq (secondCall M) from rfl,
    MultiTapePTM.eval_runClosedConfigFrom_seq _ _ _ _ _ ?_ ?_,
    firstCall_law, Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
  · apply Probability.PMF.bind_congr_on_support
    intro c₁ _
    rw [Function.comp_apply, secondCall_law, PMF.map_comp]
    rfl
  · intro c hc
    rw [firstCall_law, PMF.mem_support_map_iff] at hc
    obtain ⟨c₁, hc₁, rfl⟩ := hc
    exact h₁ c₁ hc₁
  · intro c hc f hf
    rw [firstCall_law, PMF.mem_support_map_iff] at hc
    obtain ⟨c₁, _, rfl⟩ := hc
    rw [secondCall_law, PMF.mem_support_map_iff] at hf
    obtain ⟨c₂, hc₂, rfl⟩ := hf
    exact h₂ c₂ hc₂

/-- Once their two input buffers are prepared, the calls halt in the sum of the individual
bounds. The output law consists of the prefix followed by the two independent results. -/
theorem twoCalls_halted_and_law (M : MultiTapePTM k Bool Q) (w₁ w₂ outer : List Bool)
    (pos : Fin (outer.length + 2)) (pre : List Bool) (t₁ t₂ : ℕ)
    (h₁ : ∀ c ∈ (M.runClosedConfigFrom t₁ (M.initialConfig w₁)).eval.support, c.tapes.state = none)
    (h₂ : ∀ c ∈ (M.runClosedConfigFrom t₂ (M.initialConfig w₂)).eval.support, c.tapes.state = none) :
    let law := ((twoCalls M).runClosedConfigFrom (t₁ + t₂) (twoCallsStart M w₁ w₂ outer pos pre)).eval
    (∀ final ∈ law.support, final.tapes.state = none) ∧
      law.map (fun final => final.tapes.output) = (M.runClosed t₁ w₁).eval.bind (fun a =>
        (M.runClosed t₂ w₂).eval.map (fun b => pre ++ a ++ b)) := by
  dsimp only
  rw [twoCalls_config_law M w₁ w₂ outer pos pre t₁ t₂ h₁ h₂]
  constructor
  · intro final hfinal
    rw [PMF.mem_support_bind_iff] at hfinal
    obtain ⟨c₁, _, h⟩ := hfinal
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨c₂, hc₂, rfl⟩ := h
    change (c₂.tapes.state.map Sum.inr) = none
    rw [h₂ c₂ hc₂]
    rfl
  · simp only [MultiTapePTM.runClosed_eq_map, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    rfl

/-- Compose two halting machines while charging only the supported intermediate output length
for rewinding its buffer. In particular, a long test with a one-bit answer has a constant handoff. -/
theorem bind_with_output_bound {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {t₁ : α → ℕ} {t₂ : β → ℕ} {t₂' width : α → ℕ}
    {first : α → ProbComp β} {second : β → ProbComp γ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn middle output t₂ second)
    (hwidth : ∀ a b, b ∈ (first a).eval.support → (middle b).length ≤ width a)
    (hclock : ∀ a b, b ∈ (first a).eval.support → t₂ b ≤ t₂' a) :
    ComputesInTimeOn input output (fun a => t₁ a + (width a + 4 + t₂' a))
      (fun a => first a >>= second) := by
  obtain ⟨k₁, Q₁, _, M₁, hM₁⟩ := hfirst
  obtain ⟨k₂, Q₂, _, M₂, hM₂⟩ := hsecond
  refine ⟨k₂ + k₁ + 2, _, inferInstance, M₂.comp M₁ true, fun a => ?_⟩
  let p := (M₁.runClosedConfigFrom (t₁ a) (M₁.initialConfig (input a))).eval
  let consumer := MultiTapePTM.Composition.continuation M₂ k₁ true
  have hword (c : Config k₁ Bool Q₁ Empty (input a)) (hc : c ∈ p.support) :
      ∃ b ∈ (first a).eval.support, middle b = c.tapes.output := by
    apply (PMF.mem_support_map_iff _ _ _).mp
    rw [(hM₁ a).1]
    exact MultiTapePTM.Composition.output_mem M₁ (t₁ a) (input a) c hc
  have hhalt (a' : β) (ha' : a' ∈ (first a).eval.support) :
      ∀ c ∈ (M₂.runClosedConfigFrom (t₂' a) (M₂.initialConfig (middle a'))).eval.support,
        c.tapes.state = none := by
    rw [M₂.eval_runClosedConfigFrom_eq_of_halted _ (hclock a a' ha') (hM₂ a').2]
    exact (hM₂ a').2
  have hfirst' : ∀ c ∈ ((MultiTapePTM.Composition.source M₁ k₂).runClosedConfigFrom
      (t₁ a) ((MultiTapePTM.Composition.source M₁ k₂).initialConfig (input a))).eval.support,
      c.tapes.state = none := by
    intro c hc
    rw [MultiTapePTM.Composition.runClosedConfigFrom_source, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact (hM₁ a).2 d hd
  have hsecond' : ∀ c ∈ ((MultiTapePTM.Composition.source M₁ k₂).runClosedConfigFrom
      (t₁ a) ((MultiTapePTM.Composition.source M₁ k₂).initialConfig (input a))).eval.support,
      ∀ f ∈ (consumer.runClosedConfigFrom (width a + 4 + t₂' a) (start consumer c)).eval.support,
        f.tapes.state = none := by
    intro c hc
    rw [MultiTapePTM.Composition.runClosedConfigFrom_source, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨b, hb, heq⟩ := hword d hd
    have hb' := hhalt b hb
    rw [heq] at hb'
    exact MultiTapePTM.Composition.continuation_halted M₂ true d (width a + 4) (t₂' a)
      (Nat.add_le_add_right (heq ▸ hwidth a b hb) 4) hb'
  have hseq := MultiTapePTM.eval_runClosedConfigFrom_seq (MultiTapePTM.Composition.source M₁ k₂)
    consumer ((MultiTapePTM.Composition.source M₁ k₂).initialConfig (input a))
    (t₁ a) (width a + 4 + t₂' a) hfirst' hsecond'
  constructor
  · rw [MultiTapePTM.runClosed_eq_map, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    change _ = PMF.map (fun f => f.tapes.output)
      ((M₂.comp M₁ true).runClosedConfigFrom _ ((M₂.comp M₁ true).initialConfig (input a))).eval
    rw [show (M₂.comp M₁ true).initialConfig (input a) =
      left consumer ((MultiTapePTM.Composition.source M₁ k₂).initialConfig (input a)) from rfl,
      show M₂.comp M₁ true = (MultiTapePTM.Composition.source M₁ k₂).seq consumer from rfl, hseq,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind,
      MultiTapePTM.Composition.runClosedConfigFrom_source, ProbComp.eval_map, PMF.bind_map]
    have hsource : (first a).eval.map middle = p.map (fun c => c.tapes.output) := by
      rw [(hM₁ a).1, MultiTapePTM.runClosed_eq_map, ProbComp.eval_map]
    have hrewrite : (first a).eval.bind (fun b => (second b).eval.map output) =
        ((first a).eval.map middle).bind (fun w => (M₂.runClosed (t₂' a) w).eval) := by
      rw [PMF.bind_map]
      apply Probability.PMF.bind_congr_on_support
      intro b hb
      rw [(hM₂ b).1, Function.comp_apply,
        M₂.eval_runClosed_eq_of_halted _ (hclock a b hb) (hM₂ b).2]
    rw [hrewrite, hsource, PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    obtain ⟨b, hb, heq⟩ := hword c hc
    have hb' := hhalt b hb
    rw [heq] at hb'
    simp only [Function.comp_apply, PMF.map_comp]
    rw [show consumer = MultiTapePTM.Composition.continuation M₂ k₁ true from rfl,
      MultiTapePTM.Composition.eval_runClosedConfigFrom_continuation M₂ true c (width a + 4) (t₂' a)
        (Nat.add_le_add_right (heq ▸ hwidth a b hb) 4) hb', PMF.map_comp,
      MultiTapePTM.runClosed_eq_map, ProbComp.eval_map]
    rfl
  · intro f hf
    change f ∈ (((MultiTapePTM.Composition.source M₁ k₂).seq consumer).runClosedConfigFrom
      (t₁ a + (width a + 4 + t₂' a))
      (left consumer ((MultiTapePTM.Composition.source M₁ k₂).initialConfig (input a)))).eval.support at hf
    rw [hseq, Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hf
    obtain ⟨c, hc, hf⟩ := hf
    rw [PMF.mem_support_map_iff] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    change f.tapes.state.map Sum.inr = none
    rw [hsecond' c hc f hf]
    rfl

end LevelledHE.Lib.MajorityAlt

end
