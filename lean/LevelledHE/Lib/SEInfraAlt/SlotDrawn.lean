module

public import LevelledHE.Lib.SEInfraAlt.SlotTiming
public import LevelledHE.Lib.SEInfraAlt.DecTapeMachine
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

private abbrev CoinLists := List ℕ × List ℕ
private abbrev encCoinLists : CoinLists ↪ List Bool := encProd SE.encSECoins SE.encSECoins

private noncomputable def slotTapes (a : SE.SlotInput) : ProbComp CoinLists :=
  let one := (seDecTape a.lam).run
  match a.gate with
  | .nand _ _ => do
    let c₁ ← one
    let c₂ ← one
    pure (c₁, c₂)
  | .id _ => (fun c => (c, [])) <$> one
  | .const _ => pure ([], [])

private def isSlotNand : SE.SlotGate → Bool
  | .nand _ _ => true
  | _ => false

private def isSlotId : SE.SlotGate → Bool
  | .id _ => true
  | _ => false

private theorem isSlotNand_polyTime : ComputableInPolyTime isSlotNand SE.encSESlotGate encBool := by
  have h := SE.encSESlotGate_elim_polyTime (encP := encUnit) (encE := encBool)
    (const true) (const false) (const false)
  exact (h.comp ((const ()).prod id')).of_enc_eq fun g => by cases g <;> rfl

private theorem isSlotId_polyTime : ComputableInPolyTime isSlotId SE.encSESlotGate encBool := by
  have h := SE.encSESlotGate_elim_polyTime (encP := encUnit) (encE := encBool)
    (const false) (const true) (const false)
  exact (h.comp ((const ()).prod id')).of_enc_eq fun g => by cases g <;> rfl

private theorem isPPTOn_slotTapes : IsPPTOn SE.encSESlotInput encCoinLists slotTapes := by
  let e := SE.encSESlotInput
  have hlam := SE.encSESlotInput_lam_polyTime id'
  have hgate := SE.encSESlotInput_gate_polyTime id'
  have hd := isPPTOn_seDecTape.preprocess hlam
  have hp := id' (encIn := encProd e SE.encSECoins)
  have hswap := (snd SE.encSECoins SE.encSECoins).prod (fst SE.encSECoins SE.encSECoins)
  have hi := (hd.pair (const (encOut := SE.encSECoins) [])).map hswap
  have hnext : IsPPTOn (encProd e SE.encSECoins) encCoinLists
      (fun p => (fun c₂ => (p.2, c₂)) <$> (seDecTape p.1.lam).run) :=
    (hd.preprocess hp.fst').pair hp.snd'
  have hn := hd.bind_with
    (second := fun (a : SE.SlotInput) c₁ => (fun c₂ => (c₁, c₂)) <$> (seDecTape a.lam).run)
    hnext
  have hc := (const (encIn := e) (encOut := encCoinLists) ([], [])).isPPTOn
  refine (IsPPTOn.cond (isSlotNand_polyTime.comp hgate) hn
    (IsPPTOn.cond (isSlotId_polyTime.comp hgate) hi hc)).congr fun a => ?_
  cases hg : a.gate <;>
    simp only [slotTapes, hg, isSlotNand, isSlotId, Bool.false_eq_true, ite_true, ite_false,
      bind_pure_comp, Functor.map_map, Function.comp_apply]

private noncomputable def slotWithCoins (a : SE.SlotInput) : ProbComp SESlotGiven :=
  (fun c => (a, c)) <$> slotTapes a

private theorem isPPTOn_slotWithCoins :
    IsPPTOn SE.encSESlotInput encSESlotGiven slotWithCoins :=
  isPPTOn_slotTapes.map_with (f := fun a c => (a, c)) (id' (encIn := encSESlotGiven))

private theorem slotWithCoins_supported {a : SE.SlotInput} (ha : SE.SlotDrawnSupported a)
    {b : SESlotGiven} (hb : b ∈ (ProbComp.eval (slotWithCoins a)).support) :
    SE.SlotSupported b ∧ b.1 = a := by
  rw [slotWithCoins, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨⟨c₁, c₂⟩, hc, rfl⟩ := hb
  refine ⟨⟨ha, ?_⟩, rfl⟩
  cases h : a.gate with
  | nand d₁ d₂ =>
    simp only [slotTapes, h, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hc
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := hc
    exact ⟨seDecTape_supported hx, seDecTape_supported hy⟩
  | id d =>
    simp only [slotTapes, h, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq] at hc
    obtain ⟨x, hx, rfl, hnil⟩ := hc
    exact ⟨seDecTape_supported hx, hnil.symm⟩
  | const d =>
    simpa only [slotTapes, h, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] using hc

private theorem decCoinsOf_nil (π : SE.TransitionParams) :
    SE.decCoinsOf π [] = SE.zeroDecCoins π := by
  funext P r i
  apply Fin.ext
  simp [SE.decCoinsOf, SE.zeroDecCoins]

private theorem slotDrawn_eq (a : SE.SlotInput) :
    SE.slotDrawn a = (SE.slotComputation <$> slotWithCoins a) := by
  let π := (SE.params a.lam).toTransitionParams
  have hzero : (![SE.zeroDecCoins π, SE.zeroDecCoins π] : SE.SlotCoins π) =
      fun _ => SE.zeroDecCoins π := by
    funext i
    fin_cases i <;> rfl
  dsimp only [π] at hzero
  cases h : a.gate <;>
    simp only [SE.slotDrawn, h, SE.drawSlotCoins, seDrawDecCoins_eq, slotWithCoins, slotTapes,
      SE.slotComputation, seDrawRun_bind, seDrawRun_pure, Functor.map_map,
      map_bind, map_pure, bind_map_left, decCoinsOf_nil]
  · rw [map_eq_bind_pure_comp]
    rfl
  · rw [hzero]

/-- NAND draws both tapes independently. Identity draws only its first tape, and constants
draw neither. The joint result is computed with the supplied-coin kernel. -/
theorem slotDrawn_timed :
    ∃ p : Polynomial ℕ, TimedOn SE.encSESlotInput SE.encSESlotOutput SE.slotDrawn
      (fun _ : Unit => {a | SE.SlotDrawnSupported a}) (fun _ a => p.eval a.lam) := by
  obtain ⟨p, hp⟩ := exists_seSlotDrawn_length_le
  obtain ⟨q, hq⟩ := Efficiency.timedOn_of_isPPTOn (ι := Unit)
    (U := fun _ => {a | SE.SlotDrawnSupported a}) (size := fun _ (a : SE.SlotInput) => a.lam)
    isPPTOn_slotWithCoins ⟨p, fun _ _ ha => hp _ ha⟩
  obtain ⟨r, hr⟩ := slotComputation_timed
  have h := Efficiency.timedOn_bind_det (r := fun _ a => r.eval a.lam) hq hr (by
    intro _ a ha b hb
    obtain ⟨hs, hb⟩ := slotWithCoins_supported ha hb
    exact ⟨hs, by rw [hb]⟩)
  refine ⟨2 * q + r + 4, ?_⟩
  simp only [eval_add, eval_mul, eval_ofNat]
  exact Efficiency.timedOn_congr h fun a => by
    rw [slotDrawn_eq, map_eq_bind_pure_comp]
    rfl

/-- The draw and given-coin kernel compose as a tidy phase. This follows
`EfficiencyAlt.drawn_slot_tidy_of_given` with the SE slot encodings. -/
theorem slotDrawn_tidy :
    ∃ p : Polynomial ℕ,
      EfficiencyAlt.TidyTimedOn SE.encSESlotInput SE.encSESlotOutput SE.slotDrawn
        (fun _ : Unit => {a | SE.SlotDrawnSupported a})
        (fun _ a => p.eval (SE.encSESlotInput a).length) := by
  obtain ⟨_, hdraw⟩ := EfficiencyAlt.TidyTimedOn.of_isPPTOn
    (U := fun _ : Unit => {a | SE.SlotDrawnSupported a})
    (size := fun _ a => (SE.encSESlotInput a).length)
    isPPTOn_slotWithCoins ⟨X, fun _ _ _ => by simp⟩
  obtain ⟨q, hgiven⟩ := slotComputation_timed
  obtain ⟨c, t, ht, hclock⟩ := EfficiencyAlt.TidyTimedOn.of_det hgiven
  have hdet : EfficiencyAlt.TidyTimedOn encSESlotGiven SE.encSESlotOutput
      (fun a => pure (SE.slotComputation a)) (fun _ : Unit => {a | SE.SlotSupported a})
      (fun _ a => (C c * (q + 1)).eval (encSESlotGiven a).length) := by
    refine ⟨t, ht, fun i a ha => (hclock i a ha).trans ?_⟩
    have hlen : a.1.lam ≤ (encSESlotGiven a).length := by
      simp only [encSESlotGiven, SE.encSESlotInput_apply, SE.encSESlotInputFields,
        length_encProd, encUnary_apply, List.length_replicate]
      omega
    simp only [eval_mul, eval_C, eval_add, eval_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Polynomial.eval_mono q hlen) _)
  obtain ⟨p, h⟩ := hdraw.bind_polynomial hdet (fun _ _ ha _ hb =>
    (slotWithCoins_supported ha hb).1)
  exact ⟨p, h.congr fun a => by
    rw [slotDrawn_eq, map_eq_bind_pure_comp]
    rfl⟩

end LevelledHE.Lib.SEInfraAlt

end
