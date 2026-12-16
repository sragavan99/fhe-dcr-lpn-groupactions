module

public import LevelledHE.Lib.GClosed.Stages
public import LevelledHE.Lib.GLevelled.Partition

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Lib.GRead Lib.GInfra Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit Density QWord)

def closedLocalBundle (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    P2.Program p.b width
      (closedLaneCapacity p gates.length * closedSlotWidth p width gates.length) (List (Lane p.grid)) :=
  let lane := closedGateLane p order width key input gates prior (gates.get u)
  (List.finRange (closedLaneCount p u)).mapM fun i =>
    lane.rewire (P2.blockWires (Fin.castLE (closedLaneCount_le p u) i))

def closedLocalStage (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    P2.Program p.b width
      (closedLaneCapacity p gates.length * closedSlotWidth p width gates.length) (ClosedStage p.grid) :=
  (fun out => ⟨out.1, out.2⟩) <$> (closedLocalBundle p order width key input gates prior u).recordOutcomes

def closedStageRegister (p : Params) (width stages : ℕ) (u : Fin stages) :
    Fin (closedLaneCapacity p stages * closedSlotWidth p width stages) ↪
      Fin (stages * (closedLaneCapacity p stages * closedSlotWidth p width stages)) :=
  P2.blockWires u

def closedStagesRegisterCast (p : Params) (width stages : ℕ) :
    Fin (stages * (closedLaneCapacity p stages * closedSlotWidth p width stages)) ↪
      Fin (stages * closedLaneCapacity p stages * closedSlotWidth p width stages) :=
  (finCongr (Nat.mul_assoc _ _ _).symm).toEmbedding

private theorem blockWires_nested {a b c : ℕ} (u : Fin a) (i : Fin b) :
    P2.blockWires (size := c) (finProdFinEquiv (u, i)) =
      (P2.blockWires i).trans ((P2.blockWires u).trans
        ((finCongr (Nat.mul_assoc a b c).symm).toEmbedding)) := by
  apply Function.Embedding.ext
  intro j
  apply Fin.ext
  simp only [P2.blockWires, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, finCongr_apply, Fin.val_cast]
  change (finProdFinEquiv (finProdFinEquiv (u, i), j)).val =
    (finProdFinEquiv (u, finProdFinEquiv (i, j))).val
  simp only [finProdFinEquiv_apply_val]
  ring

theorem closedStageSlot_eq (p : Params) {width stages : ℕ}
    (u : Fin stages) (i : Fin (closedLaneCount p u)) :
    closedStageSlot (width := width) p u i =
      (P2.blockWires (Fin.castLE (closedLaneCount_le p u) i)).trans
        ((closedStageRegister p width stages u).trans (closedStagesRegisterCast p width stages)) := by
  exact blockWires_nested u (Fin.castLE (closedLaneCount_le p u) i)

theorem closedBundleProgram_eq_rewire (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    closedBundleProgram p order width key input gates prior u =
      (closedLocalBundle p order width key input gates prior u).rewire
        ((closedStageRegister p width gates.length u).trans (closedStagesRegisterCast p width gates.length)) := by
  simp only [closedBundleProgram, closedLocalBundle, program_rewire_mapM, program_rewire_trans,
    ← closedStageSlot_eq]

theorem closedStageStep_eq_rewire (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    closedStageStep p order width key input gates prior u =
      ((fun stage => prior ++ [stage]) <$> closedLocalStage p order width key input gates prior u).rewire
        ((closedStageRegister p width gates.length u).trans (closedStagesRegisterCast p width gates.length)) := by
  simp only [closedStageStep, closedLocalStage, program_rewire_map, program_rewire_recordOutcomes,
    ← closedBundleProgram_eq_rewire, ← comp_map]
  rfl

noncomputable def closedStageKernel {p : Params} {width : ℕ} (ideal : Gate (p.b + width + width))
    (schedule : FixedSchedule p.b width) (order : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    PMF (ClosedStage p.grid) :=
  freshProgramOutputs ideal schedule (closedLocalStage p order width key input gates prior u)

theorem closedStages_eq_rewire (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
    let gates := closedGates C fun i => (input i.val).isFresh
    let step := fun prior (u : Fin gates.length) =>
      (fun stage => prior ++ [stage]) <$> closedLocalStage p order width key input gates prior u
    (closedStages p order width C key ciphertexts).program =
      ((List.finRange gates.length).foldlM
        (fun prior u => (step prior u).rewire (P2.blockWires u)) []).rewire
        (closedStagesRegisterCast p width gates.length) := by
  dsimp only
  rw [closedStages_as_fold, program_rewire_foldlM]
  apply congrArg (fun next => (List.finRange _).foldlM next [])
  funext prior u
  rw [program_rewire_trans]
  exact closedStageStep_eq_rewire _ _ _ _ _ _ _ _

theorem closedStages_output_law (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool))
    (ideal : Gate (p.b + width + width)) (schedule : FixedSchedule p.b width) :
    let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
    let gates := closedGates C fun i => (input i.val).isFresh
    freshProgramOutputs ideal schedule (closedStages p order width C key ciphertexts).program =
      (List.finRange gates.length).foldlM (fun prior u =>
        (closedStageKernel ideal schedule order key input gates prior u).map (fun stage => prior ++ [stage])) [] := by
  rw [closedStages_eq_rewire]
  erw [freshProgramOutputs_rewire, freshProgramOutputs_foldBlocks]
  simp only [closedStageKernel, freshProgramOutputs_map]

theorem closedStageKernel_lanes (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length)
    (ideal : Gate (p.b + width + width)) (schedule : FixedSchedule p.b width) :
    (closedStageKernel ideal schedule order key input gates prior u).map ClosedStage.lanes =
      (PMF.pi (fun _ : Fin (closedLaneCount p u) =>
        freshProgramOutputs ideal schedule (closedGateLane p order width key input gates prior (gates.get u)))).map
      List.ofFn := by
  rw [closedStageKernel, closedLocalStage, freshProgramOutputs_map, PMF.map_comp]
  change (freshProgramOutputs ideal schedule
    (closedLocalBundle p order width key input gates prior u).recordOutcomes).map Prod.snd = _
  rw [← freshProgramOutputs_map, program_recordOutcomes_snd]
  exact freshProgramOutputs_blocks_prefix ideal schedule (closedLaneCount_le p u)
    (fun _ => closedGateLane p order width key input gates prior (gates.get u))

end LevelledHE.Lib.GClosed
end
