module

public import LevelledHE.Lib.AmpSize.Experiments
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix

/-! Binary experiment counts, including the exact law and the clock of repeated advised calls. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle

/-- A binary repetition count followed by the small experiment parameters and advised context. -/
abbrev encExperimentCountInput {α : Type} (enc : α ↪ List Bool) :
    (ℕ × (α × AdvContext)) ↪ List Bool :=
  encProd encNat (encProd enc encAdvContext)

/-- Run and count the selected experiment, retaining only the binary success count. -/
noncomputable def experimentCount {α : Type} (D : AdvisedTest) (draw : α → ProbComp PrefixWords)
    (a : ℕ × (α × AdvContext)) : ProbComp ℕ :=
  countSuccesses a.1 (drawAndCall D draw a.2)

theorem countSuccesses_support_le (reps : ℕ) (run : ProbComp Bool) {count : ℕ}
    (h : count ∈ (countSuccesses reps run).eval.support) : count ≤ reps := by
  rw [countSuccesses_eq_map_pi, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨bits, _, rfl⟩ := h
  simpa only [Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun j => bits j = true)

theorem eval_countSuccesses_congr (reps : ℕ) {p q : ProbComp Bool} (h : p.eval = q.eval) :
    (countSuccesses reps p).eval = (countSuccesses reps q).eval := by
  simp only [countSuccesses_eq_map_pi, ProbComp.eval_map]
  rw [ProbComp.eval_pi_congr (fun _ => h)]

/-- Clock a binary experiment count at one linear multiple of the cost of each experiment and its
encoded context. -/
theorem exists_tidy_experimentCount {α : Type} {enc : α ↪ List Bool}
    (D : AdvisedTest) {draw : α → ProbComp PrefixWords}
    (hdraw : IsPPTOn enc encPrefixWords draw) :
    ∃ (p : α → ℕ) (C : ℕ), PolyBounded (fun a => (enc a).length) p ∧
      ComputesTidilyInTimeOn (Operation := Empty) (encExperimentCountInput enc) encNat
        (fun a => C * ((a.1 + 1) * (p a.2.1 + (encNat a.1).length +
          (encAdvContext a.2.2).length +
          supportClock (draw a.2.1) (fun x => D.time (advisedPrefixInput (x, a.2.2))) + 1)))
        (fun a => ProbOracleComp.sample (experimentCount D draw a)) := by
  obtain ⟨t, p, c, hp, hRun, hclock⟩ := exists_tidy_drawAndCall D hdraw
  obtain ⟨cK, hK⟩ := exists_tidy_countSuccesses hRun
  let ei := encExperimentCountInput enc
  let ec := encProd enc encAdvContext
  let putZero (a : ℕ × (α × AdvContext)) : ℕ × (ℕ × (α × AdvContext)) := (a.1, 0, a.2)
  have hprep : ComputableInDegree putZero ei (repeatEncoding encNat ec) 1 1 :=
    (ComputableInDegree.fst encNat ec).prod
      ((ComputableInDegree.const 0).prod (ComputableInDegree.snd encNat ec))
  obtain ⟨cP, hP⟩ := exists_tidy_preprocess_inO (f := putZero) hK (ComputableInO.of_linear hprep)
  let p' (a : α) := p a + 2 * (enc a).length
  refine ⟨p', cP * (cK * (c + 5) + 3), hp.add (.mul (.const 2) .self), ?_⟩
  have hprog (a : ℕ × (α × AdvContext)) :
      ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (experimentCount D draw a) =
      OracleComp.iterate (putZero a).1
        (fun x => addSuccess x <$> ProbOracleComp.sample (drawAndCall D draw (putZero a).2.2))
        (putZero a).2.1 := by
    unfold experimentCount countSuccesses
    rw [sample_iterate]
    simp only [ProbOracleComp.sample_map, putZero]
  simp_rw [← hprog] at hP
  refine hP.mono fun a => ?_
  let K := a.1
  let B := (encNat K).length
  let V := (encAdvContext a.2.2).length
  let L := (enc a.2.1).length
  let T := supportClock (draw a.2.1) (fun x => D.time (advisedPrefixInput (x, a.2.2)))
  let W := p' a.2.1 + B + V + T + 1
  have ht : t a.2 ≤ p a.2.1 + c * (V + T + 1) := hclock a.2
  have hrun : t a.2 + 2 * B + 2 * B + (2 * L + 1 + V) + 3 ≤ (c + 5) * W := by
    rw [Nat.add_mul]
    have hWbase : V + T + 1 ≤ W := by dsimp only [W, p']; omega
    have hc := Nat.mul_le_mul_left c hWbase
    have hrest : p a.2.1 + 2 * B + 2 * B + (2 * L + 1 + V) + 3 ≤ 5 * W := by
      dsimp only [W, p']
      omega
    omega
  have hlen : (ei a).length + 1 ≤ 3 * W := by
    change ((encProd encNat ec) a).length + 1 ≤ _
    rw [Cslib.Encoding.length_encProd]
    have hctx : (ec a.2).length = 2 * L + 1 + V := Cslib.Encoding.length_encProd _ _ _
    rw [hctx]
    change 2 * B + 1 + (2 * L + 1 + V) + 1 ≤ _
    dsimp only [W, p']
    omega
  have hW : W ≤ (K + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [putZero, Nat.zero_add]
  rw [Cslib.Encoding.length_encProd (enc₁ := enc)]
  change (ei a).length + cK * ((K + 1) * (t a.2 + 2 * B + 2 * B + (2 * L + 1 + V) + 3)) + 1 ≤ _
  rw [Nat.add_mul]
  have hbig := Nat.mul_le_mul_left cK (Nat.mul_le_mul_left (K + 1) hrun)
  have hsmall := Nat.mul_le_mul_left 3 hW
  calc
    _ = ((ei a).length + 1) + cK * ((K + 1) *
        (t a.2 + 2 * B + 2 * B + (2 * L + 1 + V) + 3)) := by ring
    _ ≤ 3 * W + cK * ((K + 1) * ((c + 5) * W)) := Nat.add_le_add hlen hbig
    _ ≤ 3 * ((K + 1) * W) + cK * ((K + 1) * ((c + 5) * W)) :=
      Nat.add_le_add_right hsmall _
    _ = _ := by
      change _ = (cK * (c + 5) + 3) * ((K + 1) * W)
      ring

/-- Preprocess the small left component of a framed input while retaining its right component.
The machine charges the right component only for its copy. -/
theorem exists_inO_map_left {α β σ : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {ec : σ ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f ei eo) :
    ∃ q, PolyBounded (fun a => (ei a).length) q ∧
      ComputableInO (fun a : α × σ => (f a.1, a.2)) (encProd ei ec) (encProd eo ec)
        (fun a => q a.1 + (ec a.2).length) (fun a => q a.1 + (ec a.2).length) := by
  obtain ⟨t, s, ht, hs, h⟩ := hf.exists_computableInO
  let q (a : α) := t a + s a + 3 * (ei a).length + 1
  refine ⟨q, .add (.add (.add ht hs) (.mul (.const _) .self)) (.const 1), ?_⟩
  apply ((h.comp (ComputableInO.fstAfterFrame ei ec)).prod (ComputableInO.snd ei ec)).mono_le
  · intro a
    rw [Cslib.Encoding.length_encProd]
    dsimp only [q]
    omega
  · intro a
    rw [Cslib.Encoding.length_encProd]
    dsimp only [q]
    omega

end LevelledHE.Lib.AmpSize

end
