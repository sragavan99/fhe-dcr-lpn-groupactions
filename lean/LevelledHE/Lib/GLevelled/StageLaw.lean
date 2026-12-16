module

public import LevelledHE.Lib.GLevelled.Execution
public import LevelledHE.Lib.GLevelled.WordLength

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit QWord)
open Lib.GRead

variable {p : Params} {C : BooleanCircuit} {L : ℕ} {D : GroupAction p.b}

abbrev slotQubits (p : Params) (C : BooleanCircuit) (L width : ℕ) : ℕ :=
  evalLaneQubits p.grid width p.J p.v (levelledSelectionBits p (levelledNodes C L).length)

abbrev nodeQubits (p : Params) (C : BooleanCircuit) (L width : ℕ) : ℕ :=
  p.nuIn (levelledNodes C L).length * slotQubits p C L width

private theorem blockWires_nested {nodes count slot : ℕ} (u : Fin nodes) (j : Fin count) :
    P2.blockWires (size := slot) (finProdFinEquiv (u, j)) =
      ((P2.blockWires j).trans (P2.blockWires (size := count * slot) u)).trans
        (finCongr (Nat.mul_assoc nodes count slot).symm).toEmbedding := by
  apply Function.Embedding.ext
  intro k
  apply Fin.ext
  change (finProdFinEquiv (finProdFinEquiv (u, j), k)).val =
    (finProdFinEquiv (u, finProdFinEquiv (j, k))).val
  simp only [finProdFinEquiv_apply_val]
  ring

def nodeBlock (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) (prior : List (LevelledStage p.grid))
    (u : Fin (levelledNodes C L).length) :
    P2.Program p.b width (nodeQubits p C L width) (LevelledStage p.grid) :=
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let one := levelledNodeLane p C order (levelledSelectionBits p nodes.length)
    key nodes (nodes.get u) inputs prior
  (fun out => ⟨out.1, out.2⟩) <$> P2.Program.recordOutcomes
    ((List.finRange count).mapM fun j => one.rewire (P2.blockWires j))

/-- The transition law for one stage, given the already produced records and lane bundles. -/
noncomputable def levelledStageStep (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length) :
    PMF (LevelledStage p.grid) :=
  freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (nodeBlock p C D.order (L := L)
      ⟨fun i => encodePointPair D (s.key.data.levels i),
       fun i j => encodePointPair D (s.key.data.pairs i j)⟩
      s.inputWords prior u)

/-- The standalone law of one lane in the stage with the same prior history. -/
noncomputable def levelledSingleLaneLaw (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length) :
    PMF (Lane p.grid) :=
  let nodes := levelledNodes C L
  freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (levelledNodeLane p C D.order (levelledSelectionBits p nodes.length)
      (L := L) ⟨fun i => encodePointPair D (s.key.data.levels i),
       fun i j => encodePointPair D (s.key.data.pairs i j)⟩
      nodes (nodes.get u) s.inputWords prior)

theorem levelledStageStep_laneLaw (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length) :
    (levelledStageStep s schedule prior u).map LevelledStage.lanes =
      (PMF.pi (fun _ : Fin (p.nuIn (levelledNodes C L).length) =>
        levelledSingleLaneLaw s schedule prior u)).map List.ofFn := by
  unfold levelledStageStep nodeBlock levelledSingleLaneLaw
  rw [freshProgramOutputs_map, PMF.map_comp]
  change (freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (P2.Program.recordOutcomes _)).map Prod.snd = _
  rw [← freshProgramOutputs_map, program_recordOutcomes_snd, freshProgramOutputs_blocks]

theorem levelledStageStep_length (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule)
    (prior : List (LevelledStage p.grid)) (u : Fin (levelledNodes C L).length)
    (stage : LevelledStage p.grid) (hs : stage ∈ (levelledStageStep s schedule prior u).support) :
    stage.lanes.length = p.nuIn (levelledNodes C L).length := by
  have hm : stage.lanes ∈ ((levelledStageStep s schedule prior u).map LevelledStage.lanes).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨stage, hs, rfl⟩
  rw [levelledStageStep_laneLaw] at hm
  obtain ⟨lanes, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  rw [← he, List.length_ofFn]

theorem levelledStageLaw_eq_fold (s : LevelledLaneSetting p L C D) (schedule : EvalSchedule) :
    levelledStageLaw s schedule = (List.finRange (levelledNodes C L).length).foldlM
      (fun prior u => (levelledStageStep s schedule prior u).map (fun stage => prior ++ [stage])) [] := by
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let selection := levelledSelectionBits p nodes.length
  let slot := slotQubits p C L D.pointBits
  let raw : LevelledKeyData L p.dictionaryList.length (QWord D.pointBits) :=
    ⟨fun i => encodePointPair D (s.key.data.levels i),
      fun i j => encodePointPair D (s.key.data.pairs i j)⟩
  let cast := (finCongr (Nat.mul_assoc nodes.length count slot).symm).toEmbedding
  let steps (prior : List (LevelledStage p.grid)) (u : Fin nodes.length) :
      P2.Program p.b D.pointBits (count * slot) (List (LevelledStage p.grid)) :=
    (fun stage => prior ++ [stage]) <$> nodeBlock p C D.order raw s.inputWords prior u
  have hp : levelledStageProgram p C D.order raw s.inputWords =
      ((List.finRange nodes.length).foldlM
        (fun prior u => (steps prior u).rewire (P2.blockWires u)) []).rewire cast := by
    unfold levelledStageProgram
    rw [program_rewire_foldlM]
    simp only [program_rewire_trans, steps, nodeBlock, program_rewire_map, program_rewire_recordOutcomes,
      program_rewire_mapM, cast, ← blockWires_nested, Functor.map_map]
    rfl
  unfold levelledStageLaw
  change freshProgramOutputs D.coherentGate (schedule p.b D.pointBits D.pp)
    (levelledStageProgram p C D.order raw s.inputWords) = _
  rw [hp, freshProgramOutputs_rewire, freshProgramOutputs_foldBlocks]
  simp only [steps, freshProgramOutputs_map, levelledStageStep, raw, nodes]

end LevelledHE.Lib.GLevelled
end
