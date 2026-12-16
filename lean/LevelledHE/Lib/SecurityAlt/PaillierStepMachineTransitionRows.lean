module

public import LevelledHE.Lib.EfficiencyAlt.KeyGenTransitionRows
public import LevelledHE.Lib.Security.Slots
import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-! Capped draws for an advised row of the Paillier transition simulator. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineTransitionRows.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.Efficiency (drawRun_bind drawRun_pure drawRun_mapM)
open LevelledHE.Lib.EfficiencyAlt LevelledHE.Lib.Security

/-- Modulus, mask width, noise width, weight cap and branch for one prime of a transition. -/
structure PaillierTransitionRowPlan where
  r : ℕ
  d : ℕ
  k : ℕ
  cap : ℕ
  kept : Bool
  deriving Inhabited

enc_structure encPaillierTransitionRowPlan : PaillierTransitionRowPlan where
  r : encNat,
  d : encUnary,
  k : encUnary,
  cap : encNat,
  kept : encBool

abbrev PaillierTransitionRowInput := (ℕ × ℕ) × PaillierTransitionRowPlan

/-- The sender supplies the unary prime width and binary exponent with the row plan. -/
abbrev encPaillierTransitionRowInput : PaillierTransitionRowInput ↪ List Bool :=
  encProd (encProd encUnary encNat) encPaillierTransitionRowPlan

noncomputable def drawPaillierUniformRow (t r d : ℕ) : DrawComp TransitionRow := do
  let A ← (List.range (4 * t)).mapM fun _ => (List.range d).mapM fun _ => drawField t r
  let u ← (List.range (4 * t)).mapM fun _ => drawField t r
  pure (A, List.replicate d 0, u)

/-- Draw the retained row with its mask or replace its public vector by an independent field draw. -/
noncomputable def drawPaillierTransitionRow (t e : ℕ) (p : PaillierTransitionRowPlan) :
    DrawComp TransitionRow :=
  if p.kept then drawTransitionRow (t, p.r, p.d, p.k, p.cap, e)
  else drawPaillierUniformRow t p.r p.d

private theorem isPPTOn_repeatDraw {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {k : α → ℕ} {draw : α → ProbComp β} (hk : ComputableInPolyTime k ei encUnary)
    (hd : IsPPTOn ei eo draw) :
    IsPPTOn ei (encList eo) (fun p => (List.range (k p)).mapM fun _ => draw p) :=
  IsPPTOn.mapMWith (hd.preprocess (fst ei encNat)) (range_binary.comp hk)

private theorem isPPTOn_drawPaillierUniformRow :
    IsPPTOn (encProd encUnary (encProd encNat encUnary)) encTransitionRow
      (fun p : ℕ × ℕ × ℕ => (drawPaillierUniformRow p.1 p.2.1 p.2.2).run) := by
  let ei := encProd encUnary (encProd encNat encUnary)
  let eA := encList (encList encNat)
  let eu := encList encNat
  let ht := fst encUnary (encProd encNat encUnary)
  let hr := (snd encUnary (encProd encNat encUnary)).fst'
  let hd := (snd encUnary (encProd encNat encUnary)).snd'
  have hrows := unary_mul' (.const 4) ht
  have hfield := Efficiency.isPPTOn_drawField.preprocess (ht.prod hr)
  have hA := isPPTOn_repeatDraw hrows (isPPTOn_repeatDraw hd hfield)
  have hu := isPPTOn_repeatDraw hrows hfield
  let prepare := fst (encProd ei eA) eu
  have hzero := replicate ((hd.comp (fst ei eA)).comp prepare) (const (encOut := encNat) 0)
  have hfinish : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × List (List ℕ)) × List ℕ =>
      (q.1.2, List.replicate q.1.1.2.2 0, q.2)) (encProd (encProd ei eA) eu) encTransitionRow :=
    prepare.snd'.prod (hzero.prod (snd _ _))
  have hnext := (hu.preprocess (fst ei eA)).map_with
    (f := fun p u => (p.2, List.replicate p.1.2.2 0, u)) hfinish
  refine (hA.bind_with (second := fun p A =>
    (fun u => (A, List.replicate p.2.2 0, u)) <$>
      (List.range (4 * p.1)).mapM (fun _ => (drawField p.1 p.2.1).run)) hnext).congr fun p => ?_
  simp only [drawPaillierUniformRow, drawRun_bind, drawRun_mapM, drawRun_pure,
    map_eq_bind_pure_comp, Function.comp_def]

theorem isPPTOn_drawPaillierTransitionRow :
    IsPPTOn encPaillierTransitionRowInput encTransitionRow
      (fun p => (drawPaillierTransitionRow p.1.1 p.1.2 p.2).run) := by
  let he := encProd encUnary encNat
  have hleft := fst he encPaillierTransitionRowPlan
  have hright := snd he encPaillierTransitionRowPlan
  have hr := encPaillierTransitionRowPlan_r_polyTime hright
  have hd := encPaillierTransitionRowPlan_d_polyTime hright
  have hk := encPaillierTransitionRowPlan_k_polyTime hright
  have hcap := encPaillierTransitionRowPlan_cap_polyTime hright
  have hkept := encPaillierTransitionRowPlan_kept_polyTime hright
  have hreal := (isPPTOn_drawTransitionRow Efficiency.isPPTOn_drawNoise).preprocess
    (hleft.fst'.prod (hr.prod (hd.prod (hk.prod (hcap.prod hleft.snd')))))
  have hunif := isPPTOn_drawPaillierUniformRow.preprocess (hleft.fst'.prod (hr.prod hd))
  refine (IsPPTOn.cond hkept hreal hunif).congr fun p => ?_
  cases h : p.2.kept <;> simp only [drawPaillierTransitionRow, h, Bool.false_eq_true, ↓reduceIte]

/-- The calculated branch at the given prime and chain slot. -/
noncomputable def paillierTransitionRowPlan (P : SchemeParams) (i h : ℕ) (s : PaillierSlot)
    (r : ℕ × ℕ) : PaillierTransitionRowPlan :=
  ⟨r.1, P.d r.1, tauExp P r.1, P.w r.1, decide (maskSlot P i h r.2 < s.index P)⟩

theorem drawPaillierTransitionRow_eq (P : SchemeParams) (i h : ℕ) (s : PaillierSlot)
    (e : ℕ) (r : ℕ × ℕ) :
    drawPaillierTransitionRow P.t e (paillierTransitionRowPlan P i h s r) =
      drawHybridMask P r.1 e.testBit (decide (maskSlot P i h r.2 < s.index P)) := by
  simp only [drawPaillierTransitionRow, paillierTransitionRowPlan]
  by_cases hcut : maskSlot P i h r.2 < s.index P <;>
    simp only [hcut, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      drawTransitionRow, drawHybridMask, drawPaillierUniformRow]

end LevelledHE.Lib.SecurityAlt

end
