module

public import LevelledHE.Lib.GClosed.Costs
public import LevelledHE.Lib.GLevelled.OperationBudget
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.Log

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Lib.GLevelled Lib.GRead Lib.GReadAlt Lib.GSetupAlt
open Lib.GTransition (maxOperations_rewire)

private def closedSlotOperations (p : Params) (width stages : ℕ) : ℕ :=
  2 * closedSelectionCapacity p stages +
    (phaseOperations p.b width p.J p.v (p.J + 1) + laneOperations p.grid)

private theorem closedGateLane_operations (p : Params) (order width : ℕ)
    (key : ClosedEvalKey p.dictionaryList.length width) (input : ℕ → ClosedCiphertext p.grid width)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (gate : ClosedGate) :
    (closedGateLane p order width key input gates prior gate).maxOperations false ≤
      closedSlotOperations p width gates.length := by
  have hphase (m : ℕ) (hm : m ≤ p.J + 1) :
      phaseOperations p.b width p.J p.v m ≤ phaseOperations p.b width p.J p.v (p.J + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) 1
  have hgate (arg : EvalLaneInput p.grid) :
      (evalGateLaneProgramIn p.grid order width p.J p.v (closedSelectionCapacity p gates.length)
        key.pairs arg).maxOperations false ≤ closedSlotOperations p width gates.length := by
    apply (gateLane_operations _ _ _ _ _ _ _ _).trans
    rw [dictionaryList_length]
    exact Nat.add_le_add_left (Nat.add_le_add_right (hphase _ (Nat.le_succ _)) _) _
  cases gate with
  | initial i =>
    unfold closedGateLane
    dsimp only
    cases input i with
    | evaluated => exact Nat.zero_le _
    | fresh pair =>
      exact (initialLane_operations _ _ _ _ _ _ pair).trans <|
        (Nat.add_le_add_right (hphase _ (Nat.succ_pos _)) _).trans (Nat.le_add_left _ _)
  | nand => exact hgate _
  | identity => exact hgate _

private theorem closedStages_operations (p : Params) (order width : ℕ) (C : P2.BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    let gates := closedGates C fun i => (closedEvalInput p key (ciphertexts[i.val]?.getD [])).isFresh
    (closedStages p order width C key ciphertexts).program.maxOperations false ≤
      gates.length * (closedLaneCapacity p gates.length * closedSlotOperations p width gates.length) := by
  let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
  let gates := closedGates C fun i => (input i.val).isFresh
  let slotCap := closedSlotOperations p width gates.length
  change ((closedStages p order width C key ciphertexts).program :
    P2.Program p.b width (gates.length * closedLaneCapacity p gates.length *
      closedSlotWidth p width gates.length) (List (ClosedStage p.grid))).maxOperations false ≤
      gates.length * (closedLaneCapacity p gates.length * slotCap)
  rw [closedStages_as_fold]
  change ((List.finRange gates.length).foldlM
    (closedStageStep p order width key input gates) []).maxOperations false ≤ _
  have hStep (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :
      (closedStageStep p order width key input gates prior u).maxOperations false ≤
        closedLaneCapacity p gates.length * slotCap := by
    have h : (closedBundleProgram p order width key input gates prior u).maxOperations false ≤
        closedLaneCount p u * slotCap := by
      unfold closedBundleProgram
      simpa only [List.length_finRange] using
        mapM_operations (List.finRange (closedLaneCount p u))
          (fun i => (closedGateLane p order width key input gates prior (gates.get u)).rewire
            (closedStageSlot p u i)) slotCap fun i _ => by
          rw [maxOperations_rewire]
          exact closedGateLane_operations p order width key input gates prior (gates.get u)
    unfold closedStageStep
    change ((fun out : List Bool × List (Lane p.grid) =>
      prior ++ [ClosedStage.mk out.1 out.2]) <$>
        (closedBundleProgram p order width key input gates prior u).recordOutcomes).maxOperations false ≤ _
    rw [map_operations, record_operations]
    exact h.trans (Nat.mul_le_mul_right _ (closedLaneCount_le p u))
  simpa only [List.length_finRange] using foldlM_operations (List.finRange gates.length)
    (closedStageStep p order width key input gates) _ (fun prior u _ => hStep prior u) []

/-- The closed evaluator charges every gate, measurement, and action in each stage.
The bound includes oversized operands and branches that return the fallback. -/
theorem closedEval_operations_polynomial (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ x : QuantumEvalInput,
      let proc := ((closedScheme F).evaluateOn x).procedure
      Program.OnlyAction proc.program ∧
      proc.program.maxOperations false ≤ P.eval (encQuantumEvalInput x).length := by
  obtain ⟨B, hB⟩ := Lib.GSetup.params_b_polynomiallyBounded.exists_polynomial_le
  obtain ⟨J, hJ⟩ := paramsDictionaryLength_polynomiallyBounded.exists_polynomial_le
  obtain ⟨W, hW⟩ := (paramsPointWidth_polynomiallyBounded F).exists_polynomial_le
  let stagesBound (n : ℕ) := 2 * n + 1
  let lanesBound (n : ℕ) := 2 * (2 ^ 16 * ((n + 2)^2 + 1 + (stagesBound n + 2)) + 1)
  let termBound (n : ℕ) := phaseOperations (B.eval n) (W.eval n) (J.eval n) (n + 2) (J.eval n + 1)
  let primeBound (n : ℕ) := 32 * (15 + B.eval n)^2
  let coinBound (n : ℕ) := 2 * ((15 + B.eval n) * (primeBound n * ((B.eval n)^2 * primeBound n)) + 2) + 9
  let slotBound (n : ℕ) := 2 * (2 * 201 * lanesBound n) + (termBound n + coinBound n)
  let budget (n : ℕ) := stagesBound n * (lanesBound n * slotBound n)
  have hBudget : PolynomiallyBounded budget := by
    dsimp only [budget, slotBound, coinBound, primeBound, termBound, lanesBound, stagesBound,
      phaseOperations, phaseTermCap, phaseTrialOperations, phaseEstimateOperations, phaseTestOperations,
      trialRepetitions]
    fun_prop
  obtain ⟨P, hP⟩ := hBudget.exists_polynomial_le
  refine ⟨P, fun x => ?_⟩
  let n := (encQuantumEvalInput x).length
  let p := G.params x.lam
  let proc := (closedEval F p x.evalKey (P2.BooleanCircuit.decode x.circuit) x.ciphertexts).procedure
  change Program.OnlyAction proc.program ∧ proc.program.maxOperations false ≤ P.eval n
  dsimp only [proc]
  unfold closedEval
  rcases readClosedKey F p.b x.evalKey with _ | ⟨pp, desc, word⟩
  · exact ⟨trivial, Nat.zero_le _⟩
  cases hc : P2.BooleanCircuit.decode x.circuit with
  | none => exact ⟨trivial, Nat.zero_le _⟩
  | some C =>
    dsimp only
    by_cases hFormat : pp.length = F.descriptionBits p.b ∧ desc.pointBits = F.pointBits p.b ∧
        C.1 = x.ciphertexts.length
    · rw [ite_eq_left hFormat]
      cases decodeClosedEvalFields p.dictionaryList.length desc.pointBits word with
      | none => exact ⟨trivial, Nat.zero_le _⟩
      | some key =>
        let stages := closedStages p desc.order desc.pointBits C key x.ciphertexts
        let gates := closedGates C fun i =>
          (closedEvalInput p key (x.ciphertexts[i.val]?.getD [])).isFresh
        change Program.OnlyAction ((closedDelivered p) <$> stages.program) ∧
          ((closedDelivered p) <$> stages.program).maxOperations false ≤ P.eval n
        refine ⟨((closedStages_actionCount p desc.order desc.pointBits C key x.ciphertexts).map _).1, ?_⟩
        rw [map_operations]
        apply (closedStages_operations p desc.order desc.pointBits C key x.ciphertexts).trans
        refine Nat.le_trans ?_ (hP n).2
        obtain ⟨hLam, _, hCircuitLen⟩ := encoded_input_field_lengths x
        have hStages : gates.length ≤ stagesBound n := (closedGates_length_le _ _).trans
          (Nat.succ_le_succ ((decodedCircuit_size_le hc).trans (Nat.mul_le_mul_left 2 hCircuitLen)))
        have hV : p.v ≤ n + 2 := (clog_two_le (x.lam + 2)).trans (Nat.add_le_add_right hLam 2)
        have hClog : Nat.clog 2 (gates.length + 2) ≤ stagesBound n + 2 :=
          (clog_two_le (gates.length + 2)).trans (Nat.add_le_add_right hStages 2)
        have hLanes : closedLaneCapacity p gates.length ≤ lanesBound n := by
          have hLanesIn : p.nuIn gates.length ≤ lanesBound n := by
            unfold Params.nuIn lanesBound
            refine (Nat.two_pow_clog_two_le _).trans ?_
            gcongr
          have hLanesOut : p.nu ≤ p.nuIn gates.length := by
            unfold Params.nu Params.nuIn
            apply Nat.pow_le_pow_right (by decide)
            apply Nat.clog_mono_right
            exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          exact max_le (hLanesOut.trans hLanesIn) hLanesIn
        have hLog : Nat.log2 (closedLaneCapacity p gates.length) ≤ lanesBound n :=
          (Nat.log2_le_self _).trans hLanes
        have hb : p.b ≤ B.eval n := (hB x.lam).2.trans (Polynomial.eval_mono B hLam)
        have hj : p.J ≤ J.eval n := by
          change p.grid.J ≤ _
          rw [← dictionaryList_length]
          exact (hJ x.lam).2.trans (Polynomial.eval_mono J hLam)
        have hw : desc.pointBits ≤ W.eval n := by
          rw [hFormat.2.1]
          exact (hW x.lam).2.trans (Polynomial.eval_mono W hLam)
        have hTerm : phaseOperations p.b desc.pointBits p.J p.v (p.J + 1) ≤ termBound n := by
          unfold termBound phaseOperations phaseTermCap phaseTrialOperations phaseEstimateOperations
            phaseTestOperations trialRepetitions
          gcongr
        have hCoin : laneOperations p.grid ≤ coinBound n := by
          apply (laneOperations_bound p).trans
          unfold coinBound primeBound
          gcongr
        have hSel : closedSelectionCapacity p gates.length ≤ 2 * 201 * lanesBound n :=
          Nat.mul_le_mul_left _ hLog
        exact Nat.mul_le_mul hStages (Nat.mul_le_mul hLanes
          (Nat.add_le_add (Nat.mul_le_mul_left _ hSel) (Nat.add_le_add hTerm hCoin)))
    · rw [ite_eq_right hFormat]
      exact ⟨trivial, Nat.zero_le _⟩

end LevelledHE.Lib.GClosed
end
