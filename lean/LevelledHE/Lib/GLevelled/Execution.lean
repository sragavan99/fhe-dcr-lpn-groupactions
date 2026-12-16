module

public import LevelledHE.Lib.GLevelled.Partition
public import LevelledHE.Lib.GLevelled.Circuit
public import LevelledHE.Defs.G.LevelledCorrectness
public import CslibFrontier.Foundations.Data.BitString.Binary

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Probability
open P2 (BooleanCircuit QWord)
open Lib.GRead

abbrev levelledStageQubits (p : Params) (C : BooleanCircuit) (L width : ℕ) : ℕ :=
  let nodes := levelledNodes C L
  nodes.length * p.nuIn nodes.length *
    evalLaneQubits p.grid width p.J p.v (levelledSelectionBits p nodes.length)

abbrev levelledDeliveryQubits (p : Params) (C : BooleanCircuit) (L : ℕ) : ℕ :=
  p.nu * Nat.log2 (p.nuIn (levelledNodes C L).length)

/-- The stage program in its own register, before embedding alongside output selections. -/
def levelledStageProgram (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool)) :
    P2.Program p.b width (levelledStageQubits p C L width) (List (LevelledStage p.grid)) :=
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let selection := levelledSelectionBits p nodes.length
  (List.finRange nodes.length).foldlM (fun prior u => do
    let out ← P2.Program.recordOutcomes ((List.finRange count).mapM fun j =>
      (levelledNodeLane p C order selection key nodes (nodes.get u) inputs prior).rewire
        (P2.blockWires (finProdFinEquiv (u, j))))
    pure (prior ++ [⟨out.1, out.2⟩])) []

/-- The ordered output bundle used by the delivery program, including the runner's defaults. -/
def levelledDeliveryBundle (p : Params) (C : BooleanCircuit) (L : ℕ)
    (stages : List (LevelledStage p.grid)) :
    Fin (p.nuIn (levelledNodes C L).length) → Lane p.grid :=
  fun i => ((stages[levelledOutputIndex C L]?.getD default).lanes[i.val]?).getD (zeroLane p.grid)

/-- Delivery uses the same output-bit blocks and list encoding as the public runner. -/
def levelledDeliveryProgram (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (stages : List (LevelledStage p.grid)) :
    P2.Program p.b width (levelledDeliveryQubits p C L) (List (Lane p.grid)) :=
  let count := p.nuIn (levelledNodes C L).length
  let indexBits := Nat.log2 count
  let bundle := List.ofFn (levelledDeliveryBundle p C L stages)
  (List.finRange p.nu).mapM fun i => do
    let coins ← P2.fairWord (P2.blockWires (size := indexBits) i)
    let fit : Nat.log2 bundle.length = indexBits := by simp only [bundle, indexBits, count, List.length_ofFn]
    pure (evalSelectLane p.grid bundle (fun j => coins (Fin.cast fit j)))

theorem levelledEvaluation_partition (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) :
    (levelledEvaluation p C order key inputs).program =
      ((levelledStageProgram p C order key inputs).rewire
        (Fin.castAddEmb (levelledDeliveryQubits p C L))).bind fun stages =>
          ((stages, ·) <$> (levelledDeliveryProgram p C L width stages).rewire
            (Fin.natAddEmb (levelledStageQubits p C L width))) := by
  simp only [levelledStageProgram, levelledDeliveryProgram, program_rewire_foldlM,
    program_rewire_mapM, Bind.bind, Pure.pure, program_rewire_bind, program_rewire_recordOutcomes,
    program_rewire_trans, fairWord_rewire]
  rfl

private theorem sumWires_disjoint (n m : ℕ) (i : Fin n) (j : Fin m) :
    Fin.castAddEmb m i ≠ Fin.natAddEmb n j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = n + j.val at he
  omega

private theorem sumWires_cover (n m : ℕ) (x : Fin (n + m)) :
    (∃ i, Fin.castAddEmb m i = x) ∨ ∃ j, Fin.natAddEmb n j = x := by
  cases x using Fin.addCases with
  | left i => exact Or.inl ⟨i, rfl⟩
  | right j => exact Or.inr ⟨j, rfl⟩

/-- The law of the stage records and bundles before drawing final lane indices. -/
noncomputable def levelledStageLaw {p : Params} {C : BooleanCircuit} {L : ℕ}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    PMF (List (LevelledStage p.grid)) :=
  freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (levelledStageProgram p C D.order
      (L := L) ⟨fun i => encodePointPair D (s.key.data.levels i),
       fun i j => encodePointPair D (s.key.data.pairs i j)⟩ s.inputWords)

theorem levelledEvaluation_outputLaw {p : Params} {C : BooleanCircuit} {L : ℕ}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp) s.procedure.program =
      (levelledStageLaw s schedule).bind
        (fun stages => (freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
          (levelledDeliveryProgram p C L D.pointBits stages)).map (stages, ·)) := by
  let raw : LevelledKeyData L p.dictionaryList.length (QWord D.pointBits) :=
    ⟨fun i => encodePointPair D (s.key.data.levels i),
     fun i j => encodePointPair D (s.key.data.pairs i j)⟩
  let n := levelledStageQubits p C L D.pointBits
  let m := levelledDeliveryQubits p C L
  change freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (levelledEvaluation p C D.order raw s.inputWords).program = _
  rw [levelledEvaluation_partition]
  simp only [← program_rewire_map]
  erw [freshProgramOutputs_disjoint _ _ (Fin.castAddEmb m) (Fin.natAddEmb n)]
  · simp only [freshProgramOutputs_map, levelledStageLaw, raw]
  · exact sumWires_disjoint n m
  · exact sumWires_cover n m

private theorem evalSelectLane_finFn (p : Grid) {count : ℕ} (bundle : Fin count → Lane p)
    (hcount : 2 ^ Nat.log2 count = count) (bits : QWord (Nat.log2 count)) :
    evalSelectLane p (List.ofFn bundle)
      (fun j => bits (Fin.cast (congrArg Nat.log2 List.length_ofFn) j)) =
      bundle ((BitString.equivFin _).trans (finCongr hcount) bits) := by
  let index := ((BitString.equivFin _).trans (finCongr hcount)) bits
  have hindex : index.val = P2.wordNat bits := BitString.val_equivFin_eq_ofBits bits
  have cast_wordNat {i j : ℕ} (h : i = j) (word : QWord j) :
      P2.wordNat (fun k => word (Fin.cast h k)) = P2.wordNat word := by
    subst j
    rfl
  have hf := cast_wordNat (congrArg Nat.log2 (List.length_ofFn (f := bundle))) bits
  change (List.ofFn bundle)[_]?.getD (zeroLane p) = bundle index
  rw [hf, ← hindex, List.getElem?_ofFn]
  simp only [index.isLt, dite_true, Option.getD_some]

/-- The public runner chooses each delivered lane by an independent uniform index. -/
theorem levelledDelivery_outputLaw (p : Params) (C : BooleanCircuit) (L : ℕ)
    (D : GroupAction p.b) (schedule : EvalSchedule) (stages : List (LevelledStage p.grid)) :
    let count := p.nuIn (levelledNodes C L).length
    let _ : NeZero count := ⟨(Nat.two_pow_pos _).ne'⟩
    freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
      (levelledDeliveryProgram p C L D.pointBits stages) =
      (PMF.pi fun _ : Fin p.nu =>
        (PMF.uniformOfFintype (Fin count)).map (levelledDeliveryBundle p C L stages)).map List.ofFn := by
  let count := p.nuIn (levelledNodes C L).length
  let _ : NeZero count := ⟨(Nat.two_pow_pos _).ne'⟩
  let bits := Nat.log2 count
  let bundle := levelledDeliveryBundle p C L stages
  let ideal := D.coherentGate
  let sched := schedule p.b D.pointBits D.pp
  have hcount : 2 ^ bits = count := by simp only [bits, count, Params.nuIn, Nat.log2_two_pow]
  let select := fun word : QWord bits => bundle ((BitString.equivFin _).trans (finCongr hcount) word)
  let fair := P2.fairWord (κ := p.b) (width := D.pointBits) (fun i : Fin bits => i)
  let one := select <$> fair
  change freshProgramOutputs ideal sched (levelledDeliveryProgram p C L D.pointBits stages) = _
  have hprogram : levelledDeliveryProgram p C L D.pointBits stages =
      (List.finRange p.nu).mapM (fun i => one.rewire (P2.blockWires i)) := by
    unfold levelledDeliveryProgram
    dsimp only
    apply congrArg (fun f => (List.finRange p.nu).mapM f)
    funext i
    simp only [one, fair, program_rewire_map, fairWord_rewire]
    change (P2.fairWord _).bind (fun coins => .done (evalSelectLane p.grid (List.ofFn bundle)
      (fun j => coins (Fin.cast (congrArg Nat.log2 List.length_ofFn) j)))) =
      (P2.fairWord _).bind (fun coins => .done (select coins))
    simp only [evalSelectLane_finFn p.grid bundle hcount, select]
    rfl
  rw [hprogram, freshProgramOutputs_blocks]
  have hone : freshProgramOutputs ideal sched one = (PMF.uniformOfFintype (Fin count)).map bundle := by
    change freshProgramOutputs ideal sched
      (select <$> P2.fairWord (Function.Embedding.refl (Fin bits))) = _
    rw [freshProgramOutputs_map, freshProgramOutputs_fairWord]
    rw [show select = bundle ∘ ((BitString.equivFin _).trans (finCongr hcount)) from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  simp only [hone, bundle, count]

private theorem levelledDeliveryBundle_taggedTrace (p : Params) (C : BooleanCircuit) (L width : ℕ)
    (hdepth : C.depth ≤ L) (stages : List (LevelledStage p.grid)) :
    LevelledLaneSetting.outputBundle (LevelledLaneSetting.taggedTrace p C L width stages) =
      levelledDeliveryBundle p C L stages := by
  have hout : levelledOutputIndex C L < (levelledNodes C L).length :=
    levelledNodeIndex_lt_length (levelledOutput_mem C L hdepth)
  funext j
  simp only [LevelledLaneSetting.outputBundle, dite_eq_left hout, LevelledLaneSetting.taggedTrace,
    levelledDeliveryBundle]

private theorem deliveredVector_roundTrip {α β : Type} {size : ℕ}
    (delivery : PMF (Fin size → α)) (default : α) (trace : β) :
    delivery.map (fun lanes => (trace, fun j : Fin size =>
      (List.ofFn lanes)[j.val]?.getD default)) = delivery.map (trace, ·) := by
  apply congrArg (fun f => delivery.map f)
  funext lanes
  congr 1
  funext j
  simp only [List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some]

/-- Delivery from the fresh output register factors through the tagged stage trace. -/
theorem levelledTraceAndDelivery_eq_bind {p : Params} {C : BooleanCircuit} {L : ℕ}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    s.traceAndDeliveryLaw schedule = (levelledStageLaw s schedule).bind (fun stages =>
      let trace := LevelledLaneSetting.taggedTrace p C L D.pointBits stages
      (LevelledLaneSetting.deliveryLaw trace).map (trace, ·)) := by
  let tag := LevelledLaneSetting.taggedTrace p C L D.pointBits
  unfold LevelledLaneSetting.traceAndDeliveryLaw LevelledLaneSetting.executionLaw
    Procedure.runWithSchedule Program.runJoint
  rw [PMF.map_comp]
  change (Program.runJointFrom D.coherentGate (schedule p.b D.pointBits D.pp)
    s.procedure.program s.procedure.initialState [] []).map
      ((fun (stages, delivered) => (tag stages, fun j : Fin p.nu =>
        delivered[j.val]?.getD (zeroLane p.grid))) ∘ (fun r => r.2.2.1)) = _
  rw [← PMF.map_comp]
  change (freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp) s.procedure.program).map
    (fun (stages, delivered) => (tag stages, fun j : Fin p.nu =>
      delivered[j.val]?.getD (zeroLane p.grid))) = _
  rw [levelledEvaluation_outputLaw, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext stages
  have hdelivery :
      freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
        (levelledDeliveryProgram p C L D.pointBits stages) =
        (LevelledLaneSetting.deliveryLaw (tag stages)).map List.ofFn := by
    rw [levelledDelivery_outputLaw]
    unfold LevelledLaneSetting.deliveryLaw
    dsimp only [tag]
    erw [levelledDeliveryBundle_taggedTrace p C L D.pointBits s.depthPermitted stages]
  rw [hdelivery, PMF.map_comp, PMF.map_comp]
  exact deliveredVector_roundTrip (LevelledLaneSetting.deliveryLaw (tag stages)) (zeroLane p.grid) (tag stages)

theorem levelledTrace_eq_stageLaw {p : Params} {C : BooleanCircuit} {L : ℕ}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    s.traceLaw schedule = (levelledStageLaw s schedule).map
      (LevelledLaneSetting.taggedTrace p C L D.pointBits) := by
  rw [LevelledLaneSetting.traceLaw, levelledTraceAndDelivery_eq_bind, PMF.map_bind]
  change (levelledStageLaw s schedule).bind (fun stages => PMF.map Prod.fst
    ((LevelledLaneSetting.deliveryLaw (LevelledLaneSetting.taggedTrace p C L D.pointBits stages)).map
      (LevelledLaneSetting.taggedTrace p C L D.pointBits stages, ·))) = _
  simp only [PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext stages
  exact PMF.map_const _ _


end LevelledHE.Lib.GLevelled
end
