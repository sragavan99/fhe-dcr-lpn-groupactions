module

public import LevelledHE.Lib.SecurityFill.MaskStep
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachine
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.Security Lib.SecurityAlt Lib.Efficiency Lib.EfficiencyAlt ComputableInPolyTime
open Lib.SecureAlt (listMapM_congr)

abbrev MaskPlan := PaillierMachineShape × PaillierMachinePlans
abbrev encMaskPlan : MaskPlan ↪ List Bool :=
  encProd encPaillierMachineShape encPaillierMachinePlans

/-- The selected mask cut keeps earlier values and puts a uniform vector in the selected row.
The mask output erases this row, so its draws do not affect the simulation. -/
noncomputable def maskTransitionPlan (P : SchemeParams) (i h : ℕ) (s : MaskSlot) :
    PaillierTransitionPlan :=
  ⟨(rList P.toTransitionParams).zipIdx.map fun r =>
     ⟨r.1, P.d r.1, tauExp P r.1, P.w r.1, decide (maskSlot P i h r.2 < s.index P)⟩,
   (monomialSets P.toTransitionParams).zipIdx.map fun p =>
     ⟨p.1.toList.map Subtype.val, false, decide (monomialSlot P i h p.2 < s.index P)⟩⟩

/-- The modulus sentinel lies outside the traversal, so all factors are sampled. -/
noncomputable def maskMachinePlan (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot) : MaskPlan :=
  (⟨P.t, v, L, P.Gamma, P.toTransitionParams.Q, b, (false, L + 1, 0), (false, true),
    (List.range L).map fun i => (List.range (4 * P.t)).map fun j =>
      (false, decide (keyBitSlot P i j < s.index P))⟩,
    (List.range L).map fun i => (List.range P.Gamma).map fun h => maskTransitionPlan P i h s)

abbrev MaskMachineInput := MaskCoordinates × MaskPlan
abbrev encMaskMachineInput : MaskMachineInput ↪ List Bool := encProd encMaskCoordinates encMaskPlan
abbrev encMaskMachineOutput : (List Bool × List ℕ) ↪ List Bool := encProd encBits (encList encNat)

def maskCoordinates (s : MaskSlot) : MaskCoordinates := (s.layer, s.transition, s.primeIndex)

def maskPlannedState (a : MaskPlan) (factors : KeyGenFactorTables) : PaillierPlannedState :=
  (⟨a.1, 0, factors⟩, a.2)

def machineMaskExponent (coords : MaskCoordinates) (a : PaillierPlannedState) : ℕ :=
  exponentFromFactors a.1.shape.Q (factorsAtCode a.1.factors (true, coords.1, coords.2.1))

def machineMaskShift (coords : MaskCoordinates) (a : PaillierPlannedState) : List ℕ :=
  maskShift a.1.shape.t (machineMaskExponent coords a).testBit

private theorem polyTime_machineMaskShift :
    ComputableInPolyTime (fun p : MaskCoordinates × PaillierPlannedState => machineMaskShift p.1 p.2)
      (encProd encMaskCoordinates encPaillierPlannedState) (encList encNat) := by
  let ei := encProd encMaskCoordinates encPaillierPlannedState
  have hcoord := fst encMaskCoordinates encPaillierPlannedState
  have hstate := (snd encMaskCoordinates encPaillierPlannedState).fst'
  have hs := encPaillierMachineState_shape_polyTime hstate
  have ht := encPaillierMachineShape_t_polyTime hs
  have hQ := encPaillierMachineShape_Q_polyTime hs
  have hfac := encPaillierMachineState_factors_polyTime hstate
  have hcode : ComputableInPolyTime (fun p : MaskCoordinates × PaillierPlannedState => (true, p.1.1, p.1.2.1))
      ei encPaillierPlaceCode := (const true).prod (hcoord.fst'.prod hcoord.snd'.fst')
  have he := polyTime_exponentFromFactors.comp (hQ.prod (polyTime_factorsAtCode.comp (hfac.prod hcode)))
  have hb := binary_testBit_binary (he.comp (fst ei encNat)) (snd ei encNat)
  have hval := hb.ite (const (encOut := encNat) 1) (const 0)
  have h : ComputableInPolyTime (fun p : MaskCoordinates × PaillierPlannedState =>
      (List.range (4 * p.2.1.shape.t)).map fun i => if (machineMaskExponent p.1 p.2).testBit i then 1 else 0)
      ei (encList encNat) := by
    apply mapWithInput (range_binary.comp (unary_mul' (const 4) ht))
    exact hval
  refine h.of_enc_eq fun p => congrArg (encList encNat) ?_
  simp only [maskShift, machineMaskShift, machineMaskExponent]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

def machineMaskPack (coords : MaskCoordinates) (v : View) (shift : List ℕ) : List Bool × List ℕ :=
  (encChainView (v.setChainMask coords.1 coords.2.1 coords.2.2 [] []), shift)

private theorem polyTime_machineMaskPack :
    ComputableInPolyTime (fun a : MaskCoordinates × View × List ℕ =>
      machineMaskPack a.1 a.2.1 a.2.2)
      (encProd encMaskCoordinates (encProd encPaillierAux (encList encNat))) encMaskMachineOutput := by
  let ev := encProd encPaillierAux (encList encNat)
  have hl := fst encMaskCoordinates ev
  have hr := snd encMaskCoordinates ev
  exact (encChainView_polyTime.comp (patchMask_polyTime.comp
    (hl.prod (hr.fst'.prod (const ([], [])))))).prod hr.snd'

def exhaustedMaskOutput (t : ℕ) : List Bool × List ℕ :=
  (encChainView (exhaustedPaillierView t), List.replicate (4 * t) 0)

private theorem polyTime_exhaustedMaskOutput :
    ComputableInPolyTime exhaustedMaskOutput encUnary encMaskMachineOutput := by
  have hsize := unary_mul' (const 4) (id' (encIn := encUnary))
  have hv := encPaillierAux_mk_polyTime (const (.modulus 0)) (const .zero)
    (polyTime_writeBits hsize (const 0))
  have h := (encChainView_polyTime.comp hv).prod (replicate hsize (const (encOut := encNat) 0))
  refine h.of_enc_eq fun t => ?_
  simp only [exhaustedMaskOutput, exhaustedPaillierView, Function.comp_def, writeBits,
    Nat.zero_testBit, List.ofFn_const]

private abbrev MaskState := MaskCoordinates × PaillierPlannedState
private abbrev encMaskState : MaskState ↪ List Bool := encProd encMaskCoordinates encPaillierPlannedState

/-- Keep the locally computed shift with the view produced using that same factor table. -/
noncomputable def drawMaskMachineBody (coords : MaskCoordinates) (a : PaillierPlannedState) :
    DrawComp (List Bool × List ℕ) :=
  (fun v => machineMaskPack coords v (machineMaskShift coords a)) <$> drawMachineView a

private theorem isPPTOn_drawMaskMachineBody :
    IsPPTOn encMaskState encMaskMachineOutput
      (fun p : MaskState => (drawMaskMachineBody p.1 p.2).run) := by
  have ha := fst encMaskState encPaillierAux
  have hv := snd encMaskState encPaillierAux
  have hShift := polyTime_machineMaskShift.comp ha
  have hPack := polyTime_machineMaskPack.comp (ha.fst'.prod (hv.prod hShift))
  have hDraw : IsPPTOn encMaskState encPaillierAux (fun p : MaskState => (drawMachineView p.2).run) :=
    isPPTOn_drawMachineView.preprocess (snd encMaskCoordinates encPaillierPlannedState)
  exact (hDraw.map_with hPack).congr fun p => by rw [drawMaskMachineBody, drawRun_map]

private abbrev MaskRaw := MaskMachineInput × KeyGenOptionalFactors
private abbrev encMaskRaw : MaskRaw ↪ List Bool := encProd encMaskMachineInput encKeyGenOptionalFactors

private theorem polyTime_maskPlanState :
    ComputableInPolyTime (fun p : MaskRaw × KeyGenFactorTables =>
      (p.1.1.1, maskPlannedState p.1.1.2 p.2)) (encProd encMaskRaw encKeyGenFactorTables)
      encMaskState := by
  have h := (fst encMaskRaw encKeyGenFactorTables).fst'
  exact h.fst'.prod ((encPaillierMachineState_mk_polyTime h.snd'.fst' (const 0)
    (snd encMaskRaw encKeyGenFactorTables)).prod h.snd'.snd')

/-- Run the capped factor traversal and use its factors for both parts of the result. -/
noncomputable def drawMaskMachine (a : MaskMachineInput) : DrawComp (List Bool × List ℕ) := do
  let raw ← drawPaillierMachineTable a.2.1
  (collectModulusTable raw).elim (pure (exhaustedMaskOutput a.2.1.t)) fun factors =>
    drawMaskMachineBody a.1 (maskPlannedState a.2 factors)

set_option maxHeartbeats 3000000 in
theorem isPPTOn_drawMaskMachine :
    IsPPTOn encMaskMachineInput encMaskMachineOutput
      (fun a : MaskMachineInput => (drawMaskMachine a).run) := by
  let f := snd encMaskCoordinates encMaskPlan
  let hInput := fst encMaskMachineInput encKeyGenOptionalFactors
  have ht := encPaillierMachineShape_t_polyTime f.fst'
  have hCollect := polyTime_keyGenFactorTables.comp (snd encMaskMachineInput encKeyGenOptionalFactors)
  have hNone := (polyTime_exhaustedMaskOutput.comp (ht.comp hInput)).isPPTOn
  have hBody := isPPTOn_drawMaskMachineBody.preprocess polyTime_maskPlanState
  have hTail := IsPPTOn.optionElim
    (onSome := fun (p : MaskRaw) factors => (drawMaskMachineBody p.1.1 (maskPlannedState p.1.2 factors)).run)
    hCollect hNone hBody
  have hTable : IsPPTOn encMaskMachineInput encKeyGenOptionalFactors
      (fun p : MaskMachineInput => (drawPaillierMachineTable p.2.1).run) :=
    isPPTOn_drawPaillierMachineTable.preprocess f.fst'
  refine (hTable.bind_with (second := fun p raw => (collectModulusTable raw).elim
    (pure (exhaustedMaskOutput p.2.1.t)) fun factors =>
      (drawMaskMachineBody p.1 (maskPlannedState p.2 factors)).run) hTail).congr fun p => ?_
  simp only [drawMaskMachine, drawRun_bind, ProbComp.eval_bind]
  congr 1
  funext raw
  cases collectModulusTable raw <;> simp only [Option.elim_none, Option.elim_some, drawRun_pure]

/-- A strict machine on every input, with an encoded plan on valid mask steps. -/
theorem exists_chainMaskMachine :
    ∃ sim : ChainInput → ProbComp (List Bool × List ℕ),
      IsPPTOn encAdvisedInput encMaskMachineOutput sim ∧
      ∀ lam coords plan,
        (sim ((lam, encMaskTestAdvice (coords, encMaskPlan plan)), [])).eval =
          (drawMaskMachine (coords, plan)).run.eval := by
  let dec := Decoder.pair Decoder.bits Decoder.nat.list
  obtain ⟨run, hrun, hAgreement⟩ :=
    isPPTOn_drawMaskMachine.exists_extension dec.computableInPolyTime dec.decode_enc
  let pick := (fst (encProd encUnary encBits) encBits).snd'
  refine ⟨fun a => run a.1.2, hrun.preprocess pick, ?_⟩
  intro lam coords plan
  exact hAgreement (coords, plan)

end LevelledHE.Lib.SecurityFill

end
