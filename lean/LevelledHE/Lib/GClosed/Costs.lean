module

public import LevelledHE.Lib.GClosed.Stages
public import LevelledHE.Lib.GLevelled.ActionCount
public import CslibFrontier.Foundations.Data.Nat.Log2

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Lib.GRead
open P2 (BooleanCircuit)

theorem closedLaneCapacity_mono (p : Params) : Monotone (closedLaneCapacity p) := by
  intro a b hab
  unfold closedLaneCapacity Params.nuIn
  apply max_le_max le_rfl
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.clog_mono_right
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.clog_mono_right _ (Nat.add_le_add_right hab _)) _)

theorem closedSelectionCapacity_mono (p : Params) : Monotone (closedSelectionCapacity p) := by
  intro a b hab
  exact Nat.mul_le_mul_left _ (Nat.log2_mono_le (closedLaneCapacity_mono p hab))

theorem closedSlotWidth_mono (p : Params) (width : ℕ) : Monotone (closedSlotWidth p width) := by
  intro a b hab
  exact Nat.add_le_add_right (closedSelectionCapacity_mono p hab) _

theorem closedGateLane_actionCount (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (gate : ClosedGate) :
    ActionCount (phaseTrialCap p.J p.v) (closedGateLane p order width key input gates prior gate) := by
  cases gate with
  | initial i =>
    unfold closedGateLane
    dsimp only
    cases input i with
    | fresh pair =>
      exact evalInitialLane_actionCount p.grid order width p.J p.v _ pair
        (dictionaryCard_pos p.grid)
    | evaluated bundle =>
      exact ActionCount.done _ _
  | nand wire left right =>
    exact evalGateLane_actionCount p.grid order width p.J p.v _ key.pairs _
      (dictionaryList_length p.grid).le
  | identity wire old =>
    exact evalGateLane_actionCount p.grid order width p.J p.v _ key.pairs _
      (dictionaryList_length p.grid).le

theorem closedBundleProgram_actionCount (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
    ActionCount (closedLaneCount p u * phaseTrialCap p.J p.v)
      (closedBundleProgram p order width key input gates prior u) := by
  unfold closedBundleProgram
  simpa only [List.length_finRange] using actionCount_mapM (List.finRange (closedLaneCount p u))
    (fun i => (closedGateLane p order width key input gates prior (gates.get u)).rewire
      (closedStageSlot p u i)) _ (fun i _ => (closedGateLane_actionCount _ _ _ _ _ _ _ _).rewire _)

theorem closedStages_actionCount (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    let gates := closedGates C fun i => (closedEvalInput p key (ciphertexts[i.val]?.getD [])).isFresh
    ActionCount (gates.length * (closedLaneCapacity p gates.length * phaseTrialCap p.J p.v))
      (closedStages p order width C key ciphertexts).program := by
  let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
  let gates := closedGates C fun i => (input i.val).isFresh
  change ActionCount (gates.length * (closedLaneCapacity p gates.length * phaseTrialCap p.J p.v))
    ((closedStages p order width C key ciphertexts).program :
      P2.Program p.b width (gates.length * closedLaneCapacity p gates.length * closedSlotWidth p width gates.length)
        (List (ClosedStage p.grid)))
  rw [closedStages_as_fold]
  have hstep (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
      ActionCount (closedLaneCapacity p gates.length * phaseTrialCap p.J p.v)
        (closedStageStep p order width key input gates prior u) := by
    unfold closedStageStep
    have hcap := (closedBundleProgram_actionCount p order width key input gates prior u).mono
      (Nat.mul_le_mul_right _ (closedLaneCount_le p u))
    exact hcap.recordOutcomes.map fun out => prior ++ [⟨out.1, out.2⟩]
  have hfold := actionCount_foldlM (List.finRange gates.length)
    (closedStageStep p order width key input gates) _ (fun prior u _ => hstep prior u) []
  rw [List.length_finRange] at hfold
  exact hfold

theorem closedEval_bounds (F : ActionFamily) (p : Params) (evk : List Bool)
    (C : BooleanCircuit) (ciphertexts : List (List Bool)) :
    let proc := (closedEval F p evk (some C) ciphertexts).procedure
    proc.qubits ≤ closedEvalQubitBound p (F.pointBits p.b) C.size ∧
      proc.program.maxOperations true ≤ closedEvalActionBound p C.size := by
  let fits (proc : EvalProcedure (List Bool)) :=
    proc.procedure.qubits ≤ closedEvalQubitBound p (F.pointBits p.b) C.size ∧
      proc.procedure.program.maxOperations true ≤ closedEvalActionBound p C.size
  have fallback : fits (EvalProcedure.done (closedEvalFallback p)) := ⟨Nat.zero_le _, Nat.zero_le _⟩
  change fits (closedEval F p evk (some C) ciphertexts)
  unfold closedEval
  rcases hk : readClosedKey F p.b evk with _ | ⟨pp, desc, word⟩
  · exact fallback
  dsimp only
  by_cases hp : pp.length = F.descriptionBits p.b ∧ desc.pointBits = F.pointBits p.b ∧
      C.1 = ciphertexts.length
  · rw [ite_eq_left hp]
    cases hparse : decodeClosedEvalFields p.dictionaryList.length desc.pointBits word with
    | none => exact fallback
    | some key =>
      let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
      let gates := closedGates C fun i => (input i.val).isFresh
      have hg : gates.length ≤ C.size + 1 := closedGates_length_le C _
      have hc := closedLaneCapacity_mono p hg
      constructor
      · change gates.length * closedLaneCapacity p gates.length * closedSlotWidth p desc.pointBits gates.length ≤ _
        rw [hp.2.1]
        exact Nat.mul_le_mul (Nat.mul_le_mul hg hc) (closedSlotWidth_mono p _ hg)
      · change (closedDelivered p <$> (closedStages p desc.order desc.pointBits C key ciphertexts).program).maxOperations true ≤ _
        have h := ((closedStages_actionCount p desc.order desc.pointBits C key ciphertexts).map
          (closedDelivered p)).2
        apply h.trans
        have hJ : max 1 p.dictionaryList.length = p.J := by
          change max 1 p.grid.dictionaryList.length = p.grid.J
          rw [dictionaryList_length, max_eq_right (dictionaryCard_pos p.grid)]
        have htrial : phaseTrialCap p.J p.v = p.J * phaseTermCap p.J p.v := by
          unfold phaseTrialCap phaseTermCap
          ring
        unfold closedEvalActionBound
        rw [hJ, htrial, ← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hg hc))
  · rw [ite_eq_right hp]
    exact fallback

end LevelledHE.Lib.GClosed
end
