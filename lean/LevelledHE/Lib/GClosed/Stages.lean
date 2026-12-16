module

public import LevelledHE.Defs.G.ClosedEfficiency
public import LevelledHE.Lib.GClosed.Circuit
public import LevelledHE.Lib.GLevelled.WordLength

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled
open P2 (BooleanCircuit QWord)

theorem closedLaneCount_le (p : Params) {stages : ℕ} (u : Fin stages) :
    closedLaneCount p u ≤ closedLaneCapacity p stages := by
  unfold closedLaneCount closedLaneCapacity
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

theorem closedLaneCount_pos (p : Params) {stages : ℕ} (u : Fin stages) :
    0 < closedLaneCount p u := by
  unfold closedLaneCount
  split
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

theorem closedLaneCount_isPow (p : Params) {stages : ℕ} (u : Fin stages) :
    ∃ k : ℕ, closedLaneCount p u = 2 ^ k := by
  unfold closedLaneCount Params.nu Params.nuIn
  split <;> exact ⟨_, rfl⟩

abbrev closedSlotWidth (p : Params) (width stages : ℕ) : ℕ :=
  evalLaneQubits p.grid width p.J p.v (closedSelectionCapacity p stages)

def closedStageSlot (p : Params) {width stages : ℕ}
    (u : Fin stages) (i : Fin (closedLaneCount p u)) :
    Fin (closedSlotWidth p width stages) ↪
      Fin (stages * closedLaneCapacity p stages * closedSlotWidth p width stages) :=
  P2.blockWires (finProdFinEquiv (u, Fin.castLE (closedLaneCount_le p u) i))

def closedBundleProgram (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    P2.Program p.b width
      (gates.length * closedLaneCapacity p gates.length * closedSlotWidth p width gates.length)
      (List (Lane p.grid)) :=
  let lane := closedGateLane p order width key input gates prior (gates.get u)
  (List.finRange (closedLaneCount p u)).mapM fun i => lane.rewire (closedStageSlot p u i)

def closedStageStep (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    P2.Program p.b width
      (gates.length * closedLaneCapacity p gates.length * closedSlotWidth p width gates.length)
      (List (ClosedStage p.grid)) := do
  let (record, lanes) ← (closedBundleProgram p order width key input gates prior u).recordOutcomes
  pure (prior ++ [⟨record, lanes⟩])

theorem closedStages_as_fold (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
    let gates := closedGates C fun i => (input i.val).isFresh
    (closedStages p order width C key ciphertexts).program =
      (List.finRange gates.length).foldlM (closedStageStep p order width key input gates) [] := rfl

theorem closedStageFold_shape (p : Params) (order width : ℕ) (key : ClosedEvalKey p.dictionaryList.length width)
    (input : ℕ → ClosedCiphertext p.grid width) (gates : List ClosedGate)
    (indices : List (Fin gates.length)) (prior : List (ClosedStage p.grid)) :
    (indices.foldlM (closedStageStep p order width key input gates) prior).AllLeaves
      (fun out => out.map (fun stage => stage.lanes.length) =
        prior.map (fun stage => stage.lanes.length) ++ indices.map (closedLaneCount p)) := by
  induction indices generalizing prior with
  | nil =>
    rw [List.foldlM_nil, List.map_nil, List.append_nil]
    rfl
  | cons u indices ih =>
    rw [List.foldlM_cons]
    have hstage : (closedStageStep p order width key input gates prior u).AllLeaves
        (fun next => next.map (fun stage => stage.lanes.length) =
          prior.map (fun stage => stage.lanes.length) ++ [closedLaneCount p u]) := by
      unfold closedStageStep closedBundleProgram
      apply allLeaves_bind (allLeaves_recordOutcomes (allLeaves_mapM_length _ _))
      intro out h
      change out.2.length = (List.finRange (closedLaneCount p u)).length at h
      rw [List.length_finRange] at h
      change (prior ++ [ClosedStage.mk out.1 out.2]).map (fun stage => stage.lanes.length) = _
      rw [List.map_append, List.map_cons, List.map_nil, h]
    apply allLeaves_bind hstage
    intro next hnext
    apply allLeaves_imp (ih next)
    intro out h
    simpa only [hnext, List.map_cons, List.append_assoc, List.singleton_append] using h

theorem closedStages_shape (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    let gates := closedGates C fun i => (closedEvalInput p key (ciphertexts[i.val]?.getD [])).isFresh
    (closedStages p order width C key ciphertexts).program.AllLeaves
      (fun out => out.length = gates.length ∧
        ∀ u : Fin gates.length, (out[u.val]?.getD default).lanes.length = closedLaneCount p u) := by
  let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
  let gates := closedGates C fun i => (input i.val).isFresh
  change (closedStages p order width C key ciphertexts).program.AllLeaves _
  rw [closedStages_as_fold]
  apply allLeaves_imp (closedStageFold_shape p order width key input gates (List.finRange gates.length) [])
  intro out h
  have hlen : out.length = gates.length := by
    simpa only [List.map_nil, List.nil_append, List.length_map, List.length_finRange] using
      congrArg List.length h
  refine ⟨hlen, fun u => ?_⟩
  have hu : u.val < out.length := hlen.symm ▸ u.isLt
  have hgu : u.val < (List.finRange gates.length).length := by
    rw [List.length_finRange]
    exact u.isLt
  have hidx : (List.finRange gates.length)[u.val] = u :=
    Fin.ext (by simp only [List.getElem_finRange, Fin.val_cast])
  have hp := congrArg (fun xs : List ℕ => xs[u.val]?) h
  simpa only [List.map_nil, List.nil_append, List.getElem?_map, List.getElem?_eq_getElem hu,
    List.getElem?_eq_getElem hgu, hidx, Option.map_some, Option.getD_some, Option.some.injEq] using hp

end LevelledHE.Lib.GClosed
end
