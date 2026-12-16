module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineBase
public import LevelledHE.Lib.Security.PaillierStepCapped
import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.PolyTime

/-! Supported factor tables and their strict machine certificates. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineTables.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM LevelledHE.Lib.Security
open Efficiency EfficiencyAlt
open ComputableInPolyTime

/-- One modulus draw, with a fixed successful placeholder at the selected place. -/
noncomputable def drawMachineModulus (a : PaillierMachineShape) (place : PaillierPlaceCode) :
    DrawComp (Option KeyGenFactors) :=
  if place = a.place then pure (some (0, 0)) else drawModulus a.t a.v

theorem isPPTOn_drawMachineModulus :
    IsPPTOn (encProd encPaillierMachineShape encPaillierPlaceCode) (encSilentOption encKeyGenFactors)
      (fun a : PaillierMachineShape × PaillierPlaceCode => (drawMachineModulus a.1 a.2).run) := by
  let ei := encProd encPaillierMachineShape encPaillierPlaceCode
  have hPlace : ComputableInPolyTime (fun a : PaillierMachineShape × PaillierPlaceCode => a.1.place)
      ei encPaillierPlaceCode := by polytime [ei]
  have hEq := ComputableInPolyTime.decide_eq' (snd encPaillierMachineShape encPaillierPlaceCode) hPlace
  have hTV : ComputableInPolyTime (fun a : PaillierMachineShape × PaillierPlaceCode => (a.1.t, a.1.v))
      ei (encProd encUnary encUnary) := by polytime [ei]
  have hp := isPPTOn_drawModulus.preprocess hTV
  refine (IsPPTOn.ite hEq (ComputableInPolyTime.const
    (encIn := ei) (encOut := encSilentOption encKeyGenFactors) (some (0, 0))).isPPTOn hp).congr fun p => ?_
  by_cases h : p.2 = p.1.place <;>
    simp only [drawMachineModulus, h, ite_true, ite_false, drawRun_pure]

/-- Modulus traversal using the two physical places named by the supplied advice. -/
noncomputable def drawPaillierMachineTable (a : PaillierMachineShape) :
    DrawComp KeyGenOptionalFactors := do
  let b ← (List.range (a.layers + 1)).mapM fun i => drawMachineModulus a (false, i, 0)
  let inner ← (List.range a.layers).mapM fun i => (List.range a.gamma).mapM fun h =>
    drawMachineModulus a (true, i, h)
  pure (b, inner)

theorem drawPaillierMachineTable_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) :
    drawPaillierMachineTable (paillierMachineShape P v L b s) = drawTemplateTable P v L s := by
  simp only [drawPaillierMachineTable, drawTemplateTable, drawModulusTable, paillierMachineShape,
    drawMachineModulus]
  have h0 i :
      ((false, i, 0) : PaillierPlaceCode) = paillierPlaceCode (paillierModulusPlace P s) ↔
        ModulusPlace.boundary i = paillierModulusPlace P s := by
    change paillierPlaceCode (.boundary i) = _ ↔ _
    exact paillierPlaceCode_injective.eq_iff
  have h1 i h :
      ((true, i, h) : PaillierPlaceCode) = paillierPlaceCode (paillierModulusPlace P s) ↔
        ModulusPlace.inner i h = paillierModulusPlace P s := by
    change paillierPlaceCode (.inner i h) = _ ↔ _
    exact paillierPlaceCode_injective.eq_iff
  simp only [h0, h1]

abbrev encOptionalFactorRow : List (Option KeyGenFactors) ↪ List Bool :=
  encList (encSilentOption encKeyGenFactors)

theorem isPPTOn_drawPaillierMachineTable :
    IsPPTOn encPaillierMachineShape encKeyGenOptionalFactors (fun a => (drawPaillierMachineTable a).run) := by
  let e := encPaillierMachineShape
  let erow := encOptionalFactorRow
  let eLayer := encProd e encNat
  let eSlot := encProd eLayer encNat
  have hL : ComputableInPolyTime (fun a : PaillierMachineShape => a.layers) e encUnary := by polytime [e]
  have hΓ : ComputableInPolyTime (fun a : PaillierMachineShape => a.gamma) e encUnary := by polytime [e]
  have hB : ComputableInPolyTime (fun a : PaillierMachineShape × ℕ => (a.1, (false, a.2, 0)))
      eLayer (encProd e encPaillierPlaceCode) := by polytime [eLayer, encPaillierPlaceCode]
  have hInner : ComputableInPolyTime (fun a : (PaillierMachineShape × ℕ) × ℕ => (a.1.1, (true, a.1.2, a.2)))
      eSlot (encProd e encPaillierPlaceCode) := by polytime [eSlot, eLayer, encPaillierPlaceCode]
  have hb : IsPPTOn e erow (fun a =>
      (List.range (a.layers + 1)).mapM fun i => (drawMachineModulus a (false, i, 0)).run) :=
    IsPPTOn.mapMWith (isPPTOn_drawMachineModulus.preprocess hB)
      (range_binary.comp (unary_add' hL (.const 1)))
  have hr : IsPPTOn eLayer erow (fun p =>
      (List.range p.1.gamma).mapM fun h => (drawMachineModulus p.1 (true, p.2, h)).run) :=
    IsPPTOn.mapMWith (isPPTOn_drawMachineModulus.preprocess hInner) (range_binary.comp (hΓ.comp (fst e encNat)))
  have hi : IsPPTOn e (encList erow) (fun a =>
      (List.range a.layers).mapM fun i => (List.range a.gamma).mapM fun h => (drawMachineModulus a (true, i, h)).run) :=
    IsPPTOn.mapMWith hr (range_binary.comp hL)
  have hfinish : ComputableInPolyTime
      (fun q : (PaillierMachineShape × List (Option KeyGenFactors)) × List (List (Option KeyGenFactors)) =>
        (q.1.2, q.2)) (encProd (encProd e erow) (encList erow)) encKeyGenOptionalFactors :=
    (fst (encProd e erow) (encList erow)).snd'.prod (snd _ _)
  have hc : IsPPTOn (encProd e erow) encKeyGenOptionalFactors
      (fun p : PaillierMachineShape × List (Option KeyGenFactors) =>
        (fun inner => (p.2, inner)) <$> ((List.range p.1.layers).mapM fun i =>
          (List.range p.1.gamma).mapM fun h => (drawMachineModulus p.1 (true, i, h)).run)) :=
    (hi.preprocess (fst e erow)).map_with hfinish
  refine (hb.bind_with (second := fun a b =>
    (fun inner => (b, inner)) <$> ((List.range a.layers).mapM fun i =>
      (List.range a.gamma).mapM fun h => (drawMachineModulus a (true, i, h)).run)) hc).congr fun a => ?_
  simp only [drawPaillierMachineTable, drawRun_bind, drawRun_mapM, drawRun_pure,
    map_eq_bind_pure_comp, Function.comp_def]

/-- Successful factor table with the input modulus and its public shape. -/
structure PaillierMachineState where
  shape : PaillierMachineShape
  modulus : ℕ
  factors : KeyGenFactorTables
  deriving Inhabited

enc_structure encPaillierMachineState : PaillierMachineState where
  shape : encPaillierMachineShape,
  modulus : encNat,
  factors : encKeyGenFactorTables

def machineBoundaryModulus (a : PaillierMachineState) (i : ℕ) : ℕ :=
  machinePublicModulus a.modulus a.factors a.shape.place (false, i, 0)

def machineInnerModulus (a : PaillierMachineState) (i h : ℕ) : ℕ :=
  machinePublicModulus a.modulus a.factors a.shape.place (transitionPlaceCode a.shape.gamma i h)

abbrev PaillierMachineLayer := PaillierMachineState × ℕ
abbrev encPaillierMachineLayer : PaillierMachineLayer ↪ List Bool := encProd encPaillierMachineState encNat
abbrev PaillierMachineTransitionSite := PaillierMachineLayer × ℕ
abbrev encPaillierMachineTransitionSite : PaillierMachineTransitionSite ↪ List Bool :=
  encProd encPaillierMachineLayer encNat

theorem polyTime_machineBoundaryModulus :
    ComputableInPolyTime (fun a : PaillierMachineLayer => machineBoundaryModulus a.1 a.2)
      encPaillierMachineLayer encNat := by
  unfold machineBoundaryModulus
  have hArg : ComputableInPolyTime (fun a : PaillierMachineLayer =>
      (a.1.modulus, a.1.factors, a.1.shape.place, (false, a.2, 0))) encPaillierMachineLayer
      encPaillierPublicRead := by
    polytime [encPaillierMachineLayer, encPaillierPublicRead, encPaillierPlaceCode]
  exact polyTime_machinePublicModulus.comp hArg

theorem polyTime_machineInnerModulus :
    ComputableInPolyTime (fun a : PaillierMachineTransitionSite => machineInnerModulus a.1.1 a.1.2 a.2)
      encPaillierMachineTransitionSite encNat := by
  let ei := encPaillierMachineTransitionSite
  have hΓ : ComputableInPolyTime (fun a : PaillierMachineTransitionSite => a.1.1.shape.gamma) ei encNat :=
    by polytime [ei, encPaillierMachineTransitionSite, encPaillierMachineLayer]
  have hCode := polyTime_transitionPlaceCode.comp
    (hΓ.prod (by
      polytime [ei, encPaillierMachineTransitionSite, encPaillierMachineLayer] :
      ComputableInPolyTime (fun a : PaillierMachineTransitionSite => (a.1.2, a.2)) ei (encProd encNat encNat)))
  have hLeft : ComputableInPolyTime (fun a : PaillierMachineTransitionSite =>
      (a.1.1.modulus, a.1.1.factors, a.1.1.shape.place)) ei
      (encProd encNat (encProd encKeyGenFactorTables encPaillierPlaceCode)) := by
    polytime [ei, encPaillierMachineTransitionSite, encPaillierMachineLayer]
  have hArg : ComputableInPolyTime (fun a : PaillierMachineTransitionSite =>
      (a.1.1.modulus, a.1.1.factors, a.1.1.shape.place, transitionPlaceCode a.1.1.shape.gamma a.1.2 a.2))
      ei encPaillierPublicRead :=
    hLeft.fst'.prod (hLeft.snd'.fst'.prod (hLeft.snd'.snd'.prod hCode))
  exact polyTime_machinePublicModulus.comp hArg

theorem machineBoundaryModulus_eq
    (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) (i : ℕ) :
    machineBoundaryModulus ⟨paillierMachineShape P v L b s, N, table⟩ i =
      readModulusTable table.1 table.2 (paillierModulusPlace P s) N (.boundary i) :=
  machinePublicModulus_eq N table (paillierModulusPlace P s) (.boundary i)

theorem machineInnerModulus_eq
    (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) (i h : ℕ) :
    machineInnerModulus ⟨paillierMachineShape P v L b s, N, table⟩ i h =
      readModulusTable table.1 table.2 (paillierModulusPlace P s) N (transitionModulusPlace P i h) := by
  change machinePublicModulus N table (paillierPlaceCode (paillierModulusPlace P s))
    (transitionPlaceCode P.Gamma i h) = _
  rw [transitionPlaceCode_eq, machinePublicModulus_eq]

end LevelledHE.Lib.SecurityAlt

end
