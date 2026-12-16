module

public import LevelledHE.Lib.GLevelled.ActionCount
public import LevelledHE.Lib.GInfra.Composition

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit Density QWord)

variable {b width n : ℕ} {α I : Type}

private theorem runJointFrom_bindM {β : Type} (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (program : P2.Program b width n α)
    (next : α → P2.Program b width n β) (ρ : Density (QWord n)) (history record : List Bool) :
    Program.runJointFrom ideal schedule (program >>= next) ρ history record =
      (Program.runJointFrom ideal schedule program ρ history record).bind
        (fun (history', record', a, post) =>
          Program.runJointFrom ideal schedule (next a) post history' record') :=
  Lib.GInfra.runJointFrom_bind ideal schedule program next ρ history record

theorem runJointFrom_history_prefix (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (program : P2.Program b width n α)
    (ρ : Density (QWord n)) (history record : List Bool)
    (result : List Bool × List Bool × α × Density (QWord n))
    (hresult : result ∈ (Program.runJointFrom ideal schedule program ρ history record).support) :
    history.IsPrefix result.1 := by
  have h := Lib.GInfra.runJointFrom_prefix ideal schedule program ρ [] [] history record
  simp only [List.append_nil] at h
  rw [h] at hresult
  obtain ⟨⟨suffix, _, _, _⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresult
  exact ⟨suffix, rfl⟩

private theorem foldlM_stage_history (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) {grid : Grid}
    (slot : List (LevelledStage grid) → I → P2.Program b width n (List (Lane grid)))
    {cap : ℕ} (hslot : ∀ prior u, ActionCount cap (slot prior u))
    (nodes : List I) (prior : List (LevelledStage grid)) (ρ : Density (QWord n))
    (record : List Bool)
    (result : List Bool × List Bool × List (LevelledStage grid) × Density (QWord n))
    (hresult : result ∈ (Program.runJointFrom ideal schedule
      (nodes.foldlM (fun acc u => (slot acc u).recordOutcomes.bind
        (fun out => .done (acc ++ [⟨out.1, out.2⟩]))) prior)
      ρ (prior.flatMap LevelledStage.record) record).support) :
    result.1 = result.2.2.1.flatMap LevelledStage.record := by
  induction nodes generalizing prior ρ record result with
  | nil =>
    rw [List.foldlM_nil] at hresult
    have h : result = (prior.flatMap LevelledStage.record, record, prior, ρ) :=
      (PMF.mem_support_pure_iff _ _).mp hresult
    rw [h]
  | cons u nodes ih =>
    rw [List.foldlM_cons, runJointFrom_bindM] at hresult
    obtain ⟨⟨history', record', acc, ρ'⟩, hacc, hresult⟩ :=
      (PMF.mem_support_bind_iff _ _ _).mp hresult
    rw [show ((slot prior u).recordOutcomes.bind (fun out =>
        .done (prior ++ [⟨out.1, out.2⟩]))) =
        ((fun out => prior ++ [⟨out.1, out.2⟩]) <$> (slot prior u).recordOutcomes) from rfl,
      runJointFrom_map, runJointFrom_recordOutcomes _ _ _ (hslot prior u).1, PMF.map_comp] at hacc
    obtain ⟨⟨localHistory, localRecord, lanes, post⟩, _, h⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp hacc
    have hHistory : history' = acc.flatMap LevelledStage.record := by
      have hh := congrArg Prod.fst h
      have hacc := congrArg (fun t => t.2.2.1) h
      change prior.flatMap LevelledStage.record ++ localHistory = history' at hh
      change prior ++ [⟨localHistory, lanes⟩] = acc at hacc
      rw [← hacc, ← hh]
      simp only [List.flatMap_append, List.flatMap_singleton]
    change result ∈ (Program.runJointFrom ideal schedule _ ρ' history' record').support at hresult
    rw [hHistory] at hresult
    exact ih acc ρ' record' result hresult

private theorem stages_and_delivery_record (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) {grid : Grid}
    (slot : List (LevelledStage grid) → I → P2.Program b width n (List (Lane grid)))
    {cap : ℕ} (hslot : ∀ prior u, ActionCount cap (slot prior u))
    (nodes : List I) (deliver : List (LevelledStage grid) → P2.Program b width n (List (Lane grid)))
    (ρ : Density (QWord n))
    (result : List Bool × List Bool × (List (LevelledStage grid) × List (Lane grid)) × Density (QWord n))
    (hr : result ∈ (Program.runJointFrom ideal schedule
      (do
        let stages ← nodes.foldlM (fun acc u => (slot acc u).recordOutcomes.bind
          (fun out => .done (acc ++ [⟨out.1, out.2⟩]))) []
        let delivered ← deliver stages
        pure (stages, delivered)) ρ [] []).support) :
    (result.2.2.1.1.flatMap LevelledStage.record).IsPrefix result.1 := by
  rw [runJointFrom_bindM] at hr
  obtain ⟨⟨history', record', stages, ρ'⟩, hstages, hr⟩ :=
    (PMF.mem_support_bind_iff _ _ _).mp hr
  change result ∈ (Program.runJointFrom ideal schedule ((stages, ·) <$> deliver stages)
    ρ' history' record').support at hr
  rw [runJointFrom_map] at hr
  obtain ⟨⟨historyOut, recordOut, lanes, ρOut⟩, hOut, rfl⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp hr
  have h := foldlM_stage_history ideal schedule slot hslot nodes [] ρ [] _ hstages
  change history' = stages.flatMap LevelledStage.record at h
  rw [← h]
  exact runJointFrom_history_prefix ideal schedule (deliver stages) ρ' history' record'
    (historyOut, recordOut, lanes, ρOut) hOut

theorem levelledEvaluation_record (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) (ideal : Gate (p.b + width + width))
    (schedule : FixedSchedule p.b width)
    (result : List Bool × List Bool × (List (LevelledStage p.grid) × List (Lane p.grid)) ×
      Density (QWord (levelledEvaluation p C order key inputs).qubits))
    (hr : result ∈ (Program.runJointFrom ideal schedule
      (levelledEvaluation p C order key inputs).program
      (levelledEvaluation p C order key inputs).initialState [] []).support) :
    (result.2.2.1.1.flatMap LevelledStage.record).IsPrefix result.1 := by
  let nodes := levelledNodes C L
  let count := p.nuIn nodes.length
  let selection := levelledSelectionBits p nodes.length
  let slotWidth := evalLaneQubits p.grid width p.J p.v selection
  let stageQubits := nodes.length * count * slotWidth
  let indexBits := Nat.log2 count
  let outputQubits := p.nu * indexBits
  let qubits := stageQubits + outputQubits
  let slotFor (prior : List (LevelledStage p.grid)) (u : Fin nodes.length) (j : Fin count) :
      P2.Program p.b width qubits (Lane p.grid) :=
    let slot := finProdFinEquiv (u, j)
    (levelledNodeLane p C order selection key nodes (nodes.get u) inputs prior).rewire
      ((P2.blockWires slot).trans (Fin.castAddEmb outputQubits))
  let select (stages : List (LevelledStage p.grid)) (i : Fin p.nu) :
      P2.Program p.b width qubits (Lane p.grid) := do
    let output := (stages[levelledOutputIndex C L]?.getD default).lanes
    let bundle := List.ofFn fun i : Fin count => output[i.val]?.getD (zeroLane p.grid)
    let coins ← P2.fairWord ((P2.blockWires (size := indexBits) i).trans (Fin.natAddEmb stageQubits))
    let fit : Nat.log2 bundle.length = indexBits := by simp only [bundle, indexBits, List.length_ofFn]
    pure (evalSelectLane p.grid bundle (fun j => coins (Fin.cast fit j)))
  have hslotOne prior u j : ActionCount (phaseTrialCap p.J p.v) (slotFor prior u j) :=
    (levelledNodeLane_actionCount p C order selection key nodes (nodes.get u) inputs prior).rewire _
  let stage (prior : List (LevelledStage p.grid)) (u : Fin nodes.length) :
      P2.Program p.b width qubits (List (Lane p.grid)) :=
    (List.finRange count).mapM (slotFor prior u)
  have hslot (prior : List (LevelledStage p.grid)) (u : Fin nodes.length) :
      ActionCount ((List.finRange count).length * phaseTrialCap p.J p.v) (stage prior u) :=
    actionCount_mapM (List.finRange count) (slotFor prior u) (phaseTrialCap p.J p.v)
      (fun j _ => hslotOne prior u j)
  refine stages_and_delivery_record ideal schedule stage hslot (List.finRange nodes.length)
    (fun stages => (List.finRange p.nu).mapM (select stages))
    (levelledEvaluation p C order key inputs).initialState result ?_
  exact hr

end LevelledHE.Lib.GLevelled
end
