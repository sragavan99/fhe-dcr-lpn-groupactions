module

public import LevelledHE.Lib.SEInfraAlt.EvalCircuitCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Range

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev ConeInput := ℕ × List SchemeGateCode
abbrev encConeInput : ConeInput ↪ List Bool := encProd encUnary (encList encSchemeGateCode)

abbrev defaultSchemeGate : SchemeGateCode := (.const false, [])

def coneStep (a : ConeInput) (xs : List ℕ) (i : ℕ) : List ℕ :=
  if xs.contains (a.1 + i) then (a.2.getD i defaultSchemeGate).2 ++ xs else xs

private theorem coneStep_polyTime :
    ComputableInPolyTime (fun p : (ConeInput × List ℕ) × ℕ => coneStep p.1.1 p.1.2 p.2)
      (encProd (encProd encConeInput (encList encNat)) encUnary) (encList encNat) := by
  have h := id' (encIn := encProd (encProd encConeInput (encList encNat)) encUnary)
  have hOld := h.fst'.snd'
  have hGate := listGetDWithInput h.fst'.fst'.snd' h.snd' defaultSchemeGate
  have hWire := unary_to_binary.comp (unary_add' h.fst'.fst'.fst' h.snd')
  exact ite (contains hOld hWire) (listAppend' hGate.snd' hOld) hOld

def schemeCone (a : ConeInput) (out : ℕ) : List ℕ :=
  (List.range a.2.length).reverse.foldl (coneStep a) [out]

theorem schemeCone_polyTime :
    ComputableInPolyTime (fun a : ConeInput × ℕ => schemeCone a.1 a.2)
      (encProd encConeInput encNat) (encList encNat) := by
  have h := id' (encIn := encProd encConeInput encNat)
  have hList := (listReverse encUnary).comp (range.comp (length_list' h.fst'.snd'))
  refine foldlWith_of_bounded_growth h.fst' hList (cons' h.snd' (const [])) coneStep_polyTime
    (growth := fun a => 2 * (encList encSchemeGateCode a.1.2).length + 1)
    (by growth_poly) ?_
  intro a xs i hi
  have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
  have hMem : a.1.2.getD i defaultSchemeGate ∈ a.1.2 := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  have hm := length_le_encList_of_mem encSchemeGateCode hMem
  have henc : ((encList encNat) ((a.1.2.getD i defaultSchemeGate).2)).length ≤
      (encList encSchemeGateCode a.1.2).length := by
    have h := hm
    simpa only [encSchemeGateCode, Circuit.encGate, length_encProd] using
      (show (encList encNat (a.1.2.getD i defaultSchemeGate).2).length ≤
        (encSchemeGateCode (a.1.2.getD i defaultSchemeGate)).length from by
        simp only [encSchemeGateCode, Circuit.encGate, length_encProd]
        omega).trans h
  change (encList encNat (coneStep a.1 xs i)).length ≤ _
  unfold coneStep
  split
  · simp only [encList_append, List.length_append]
    omega
  · omega

theorem schemeGateArgs_code {m : ℕ} (c : SE.SchemeCircuit m) (g : Fin c.size) :
    (c.code.1.getD g defaultSchemeGate).2 = (SE.gateOperands c g).map Wire.toNat := by
  have h := c.program.getD_code g defaultSchemeGate
  change c.code.1.getD g defaultSchemeGate = _ at h
  rw [h]
  simp [Line.code, SE.gateOperands, List.ofFn_eq_map]

private theorem coneFold_agrees {m : ℕ} (c : SE.SchemeCircuit m) (gs : List (Fin c.size))
    (xs : List ℕ) (ws : Finset (Wire m c.size))
    (h : ∀ w, w.toNat ∈ xs ↔ w ∈ ws) (w : Wire m c.size) :
    w.toNat ∈ (gs.map Fin.val).foldl (coneStep (m, c.code.1)) xs ↔
      w ∈ gs.foldl (fun bound g => if Wire.gate g ∈ bound then
        (SE.gateOperands c g).foldl (fun wires u => insert u wires) bound else bound) ws := by
  induction gs generalizing xs ws with
  | nil => exact h w
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    intro u
    have hg : xs.contains (m + g.val) = true ↔ Wire.gate g ∈ ws := by
      rw [List.contains_iff_mem]
      exact h (Wire.gate g)
    by_cases hb : Wire.gate g ∈ ws
    · rw [coneStep, ite_eq_left (hg.mpr hb), ite_eq_left hb, schemeGateArgs_code,
        List.mem_append, h]
      have hMem : u.toNat ∈ (SE.gateOperands c g).map Wire.toNat ↔
          u ∈ SE.gateOperands c g := List.mem_map_of_injective Wire.toNat_injective
      rw [hMem]
      generalize SE.gateOperands c g = operands
      clear h hb hg ih gs xs
      induction operands generalizing ws with
      | nil => simp
      | cons q qs ih =>
        simp only [List.foldl_cons, ← ih (insert q ws), List.mem_cons, Finset.mem_insert]
        tauto
    · rw [coneStep, ite_eq_right (fun hp => hb (hg.mp hp)), ite_eq_right hb]
      exact h u

/-- The numeric backward scan decides membership in the frozen output cone. -/
theorem schemeCone_mem {m : ℕ} (c : SE.SchemeCircuit m) (w : Wire m c.size) :
    w.toNat ∈ schemeCone (m, c.code.1) (SE.outWire c).toNat ↔ w ∈ SE.keptWires c := by
  unfold schemeCone SE.keptWires
  change w.toNat ∈ (List.range c.code.1.length).reverse.foldl _ _ ↔ _
  rw [Circuit.length_code_fst]
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse]
  exact coneFold_agrees c (List.finRange c.size).reverse [(SE.outWire c).toNat] {SE.outWire c} (fun u => by
    simp only [List.mem_singleton, Finset.mem_singleton]
    exact Wire.toNat_injective.eq_iff) w

def schemeTopConsumer (a : ConeInput) (kept depths : List ℕ) (w : ℕ) : ℕ :=
  let gs := (List.range a.2.length).filter fun g =>
    kept.contains (a.1 + g) && (a.2.getD g defaultSchemeGate).2.contains w
  (gs.map fun g => depths.getD (a.1 + g) 0).foldl max 0

abbrev TopConsumerInput := ConeInput × List ℕ × List ℕ × ℕ
abbrev encTopConsumerInput : TopConsumerInput ↪ List Bool :=
  encProd encConeInput (encProd (encList encNat) (encProd (encList encUnary) encNat))

theorem schemeTopConsumer_polyTime :
    ComputableInPolyTime (fun a : TopConsumerInput => schemeTopConsumer a.1 a.2.1 a.2.2.1 a.2.2.2)
      encTopConsumerInput encUnary := by
  have h := id' (encIn := encTopConsumerInput)
  have hGates := range.comp (length_list' h.fst'.snd')
  have p := fst encTopConsumerInput encUnary
  have i := snd encTopConsumerInput encUnary
  have hWire := unary_add' p.fst'.fst' i
  have hGate := listGetDWithInput p.fst'.snd' i defaultSchemeGate
  have hPred := bool_and' (contains p.snd'.fst' (unary_to_binary.comp hWire))
    (contains hGate.snd' p.snd'.snd'.snd')
  have hFiltered := filterWithInput (test := fun (a : TopConsumerInput) i =>
    a.2.1.contains (a.1.1 + i) && (a.1.2.getD i defaultSchemeGate).2.contains a.2.2.2) hGates hPred
  have hDepth := listGetDWithInput p.snd'.snd'.fst' hWire 0
  exact (unary_foldl_max 0).comp (mapWithInput (f := fun (a : TopConsumerInput) i =>
    a.2.2.1.getD (a.1.1 + i) 0) hFiltered hDepth)

theorem schemeTopConsumer_eq {m : ℕ} (c : SE.SchemeCircuit m) (w : Wire m c.size) :
    schemeTopConsumer (m, c.code.1) (schemeCone (m, c.code.1) (SE.outWire c).toNat)
      (schemeDepthCode m c.code.1) w.toNat = SE.topConsumer c w := by
  unfold schemeTopConsumer SE.topConsumer
  dsimp only
  rw [Circuit.length_code_fst, ← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  have hLive (g : Fin c.size) :
      (schemeCone (m, c.code.1) (SE.outWire c).toNat).contains (m + g.val) =
        decide (Wire.gate g ∈ SE.keptWires c) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, decide_eq_true_eq]
    exact schemeCone_mem c (Wire.gate g)
  have hArgs (g : Fin c.size) :
      (c.code.1.getD g defaultSchemeGate).2.contains w.toNat = decide (w ∈ SE.gateOperands c g) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, decide_eq_true_eq, schemeGateArgs_code]
    exact List.mem_map_of_injective Wire.toNat_injective
  have hAnd (g : Fin c.size) :
      (decide (Wire.gate g ∈ SE.keptWires c) && decide (w ∈ SE.gateOperands c g)) =
        decide (Wire.gate g ∈ SE.keptWires c ∧ w ∈ SE.gateOperands c g) := by
    simp
  simp only [Function.comp_def, hLive, hArgs, hAnd]
  rw [List.foldl_map]
  have hDepth (g : Fin c.size) : (schemeDepthCode m c.code.1).getD (m + g.val) 0 =
      SE.layerOf c (.gate g) := schemeDepthCode_getD c (.gate g)
  simp only [hDepth]
  generalize List.finRange c.size = gs
  have hFold (zs : List (Fin c.size)) (x : ℕ) :
      (zs.filter fun g => decide (.gate g ∈ SE.keptWires c ∧ w ∈ SE.gateOperands c g)).foldl
        (fun d g => max d (SE.layerOf c (.gate g))) x =
      zs.foldl (fun d g => if .gate g ∈ SE.keptWires c ∧ w ∈ SE.gateOperands c g
        then max d (SE.layerOf c (.gate g)) else d) x := by
    induction zs generalizing x with
    | nil => rfl
    | cons g rest ih =>
      by_cases hg : .gate g ∈ SE.keptWires c ∧ w ∈ SE.gateOperands c g
      · simpa only [List.filter_cons, ite_eq_left (decide_eq_true hg), ite_eq_left hg, List.foldl_cons] using
          ih (max x (SE.layerOf c (.gate g)))
      · simpa only [List.filter_cons, decide_eq_true_eq, hg, ite_false, List.foldl_cons] using ih x
  exact hFold gs 0

end LevelledHE.Lib.SEInfraAlt

end
