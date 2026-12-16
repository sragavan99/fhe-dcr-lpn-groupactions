module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-! Capped matrix and mask draws for one prime of a transition key. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open Efficiency (isPPTOn_drawField drawRun_bind drawRun_pure drawRun_mapM)

abbrev TransitionRowInput := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The prime length, modulus, mask width, noise width, weight cap and exponent. -/
abbrev encTransitionRowInput : TransitionRowInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat encNat))))

abbrev TransitionRow := List (List ℕ) × List ℕ × List ℕ

/-- A matrix, a capped mask and a masked exponent at one prime. -/
abbrev encTransitionRow : TransitionRow ↪ List Bool :=
  encProd (encList (encList encNat)) (encProd (encList encNat) (encList encNat))

theorem polyTime_capMask :
    ComputableInPolyTime (fun p : ℕ × List ℕ => capMask p.1 p.2)
      (encProd encNat (encList encNat)) (encList encNat) := by
  have hf := ComputableInPolyTime.snd encNat (encList encNat)
  have hc := ComputableInPolyTime.countPWithInput (test := fun _ (a : ℕ) => decide (a ≠ 0))
    hf (by polytime)
  have hc' : ComputableInPolyTime (fun p : ℕ × List ℕ => (p.2.filter fun a => a ≠ 0).length)
      (encProd encNat (encList encNat)) encNat := by
    simp only [← List.countP_eq_length_filter]
    exact (by polytime : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat).comp hc
  have hz := ComputableInPolyTime.replicate ((ComputableInPolyTime.length_list encNat).comp hf)
    (ComputableInPolyTime.const (encOut := encNat) 0)
  simpa only [capMask, decide_eq_true_eq, Function.comp_def] using
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) hc').ite hz hf

private theorem polyTime_dotList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => (p.1.zipWith (· * ·) p.2).sum)
      (encProd (encList encNat) (encList encNat)) encNat := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2) (encProd encNat encNat) encNat :=
    by polytime
  refine (ComputableInPolyTime.binary_sum.comp
    ((ComputableInPolyTime.map hm).comp (ComputableInPolyTime.zip encNat encNat))).of_enc_eq
    fun p => congrArg encNat (congrArg List.sum ?_)
  exact (List.map_zip_eq_zipWith (f := fun q : ℕ × ℕ => q.1 * q.2)).symm

private abbrev MaskedExpInput := ℕ × ℕ × List (List ℕ) × List ℕ × ℕ
private abbrev encMaskedExpInput : MaskedExpInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd (encList (encList encNat)) (encProd (encList encNat) encNat)))

set_option maxHeartbeats 400000 in
private theorem polyTime_maskedExponent :
    ComputableInPolyTime (fun p : MaskedExpInput =>
      maskedExponent p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.testBit)
      encMaskedExpInput (encList encNat) := by
  let ei := encProd encMaskedExpInput encNat
  have hrow : ComputableInPolyTime (fun p : MaskedExpInput × ℕ => p.1.2.2.1.getD p.2 []) ei
      (encList encNat) := by
    simp only [List.getD_eq_getElem?_getD]
    polytime [ei, encMaskedExpInput]
  have hdot := polyTime_dotList.comp
    (hrow.prod (by polytime [ei, encMaskedExpInput] : ComputableInPolyTime
      (fun p : MaskedExpInput × ℕ => p.1.2.2.2.1) ei (encList encNat)))
  have hbit : ComputableInPolyTime (fun p : MaskedExpInput × ℕ => p.1.2.2.2.2.testBit p.2)
      ei encBool := ComputableInPolyTime.binary_testBit_binary
        (by polytime [ei, encMaskedExpInput]) (by polytime [ei])
  have hbitNat : ComputableInPolyTime
      (fun p : MaskedExpInput × ℕ => if p.1.2.2.2.2.testBit p.2 then 1 else 0) ei encNat :=
    ComputableInPolyTime.ite hbit (.const 1) (.const 0)
  have hval := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hdot hbitNat)
    (by polytime [ei, encMaskedExpInput] : ComputableInPolyTime
      (fun p : MaskedExpInput × ℕ => p.1.2.1) ei encNat)
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range_binary.comp (by polytime [encMaskedExpInput] :
      ComputableInPolyTime (fun p : MaskedExpInput => 4 * p.1) encMaskedExpInput encUnary)) hval

private theorem isPPTOn_range_mapM_const {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {n : α → ℕ} {sample : α → ProbComp β}
    (hn : ComputableInPolyTime n ei encUnary) (hs : IsPPTOn ei eo sample) :
    IsPPTOn ei (encList eo) (fun p => (List.range (n p)).mapM fun _ => sample p) :=
  IsPPTOn.mapMWith (hs.preprocess (ComputableInPolyTime.fst ei encNat))
    (ComputableInPolyTime.range_binary.comp hn)

/-- The draws in one prime block of `drawMasked`, with the exponent given as a binary number. -/
noncomputable def drawTransitionRow (p : TransitionRowInput) : DrawComp TransitionRow := do
  let (t, r, d, k, w, e) := p
  let A ← (List.range (4 * t)).mapM fun _ => (List.range d).mapM fun _ => drawField t r
  let f ← (List.range d).mapM fun _ => drawNoise t r k
  let f := capMask w f
  pure (A, f, maskedExponent t r A f e.testBit)

set_option maxHeartbeats 600000 in
theorem isPPTOn_drawTransitionRow
    (hNoise : IsPPTOn (encProd encUnary (encProd encNat encUnary)) encNat
      (fun p : ℕ × ℕ × ℕ => (drawNoise p.1 p.2.1 p.2.2).run)) :
    IsPPTOn encTransitionRowInput encTransitionRow (fun p => (drawTransitionRow p).run) := by
  let eA := encList (encList encNat)
  let ef := encList encNat
  let ei := encProd encTransitionRowInput eA
  let efinal := encProd ei ef
  have hd : ComputableInPolyTime (fun p : TransitionRowInput => p.2.2.1)
      encTransitionRowInput encUnary := by polytime [encTransitionRowInput]
  have ht : ComputableInPolyTime (fun p : TransitionRowInput => 4 * p.1)
      encTransitionRowInput encUnary := by polytime [encTransitionRowInput]
  have hfield := isPPTOn_drawField.preprocess (by polytime [encTransitionRowInput] :
    ComputableInPolyTime (fun p : TransitionRowInput => (p.1, p.2.1))
      encTransitionRowInput (encProd encUnary encNat))
  have hA := isPPTOn_range_mapM_const ht (isPPTOn_range_mapM_const hd hfield)
  have hn := hNoise.preprocess (by polytime [encTransitionRowInput] : ComputableInPolyTime
    (fun p : TransitionRowInput => (p.1, p.2.1, p.2.2.2.1)) encTransitionRowInput
    (encProd encUnary (encProd encNat encUnary)))
  have hf := (isPPTOn_range_mapM_const hd hn).preprocess
    (ComputableInPolyTime.fst encTransitionRowInput eA)
  have hcap := polyTime_capMask.comp (by polytime [efinal, ei, eA, ef, encTransitionRowInput] :
    ComputableInPolyTime (fun q : (TransitionRowInput × List (List ℕ)) × List ℕ =>
      (q.1.1.2.2.2.2.1, q.2)) efinal (encProd encNat ef))
  have h4 : ComputableInPolyTime (fun q : (TransitionRowInput × List (List ℕ)) × List ℕ =>
      (q.1.1.1, q.1.1.2.1, q.1.2, capMask q.1.1.2.2.2.2.1 q.2, q.1.1.2.2.2.2.2))
      efinal encMaskedExpInput := by
    dsimp only [encMaskedExpInput]
    polytime [efinal, ei, eA, ef, encTransitionRowInput]
  have hy := polyTime_maskedExponent.comp h4
  have hcomplete : ComputableInPolyTime (fun q : (TransitionRowInput × List (List ℕ)) × List ℕ =>
      (q.1.2, capMask q.1.1.2.2.2.2.1 q.2,
        maskedExponent q.1.1.1 q.1.1.2.1 q.1.2
          (capMask q.1.1.2.2.2.2.1 q.2) q.1.1.2.2.2.2.2.testBit)) efinal encTransitionRow :=
    (by polytime [efinal, ei] : ComputableInPolyTime
      (fun q : (TransitionRowInput × List (List ℕ)) × List ℕ => q.1.2) efinal eA).prod
      (hcap.prod hy)
  let finish (p : TransitionRowInput × List (List ℕ)) (f : List ℕ) : TransitionRow :=
    let f' := capMask p.1.2.2.2.2.1 f
    (p.2, f', maskedExponent p.1.1 p.1.2.1 p.2 f' p.1.2.2.2.2.2.testBit)
  have hfinish := hf.map_with (f := finish) hcomplete
  have hfull := hA.bind_with
    (second := fun p A => finish (p, A) <$> (List.range p.2.2.1).mapM fun _ =>
      (drawNoise p.1 p.2.1 p.2.2.2.1).run) hfinish
  refine hfull.congr fun p => ?_
  rcases p with ⟨t, r, d, k, w, e⟩
  simp only [drawTransitionRow, drawRun_bind, drawRun_pure, drawRun_mapM, map_eq_bind_pure_comp,
    Function.comp_def, finish]

end LevelledHE.Lib.EfficiencyAlt

end
