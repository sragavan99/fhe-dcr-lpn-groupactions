module

public import LevelledHE.Lib.GClosed.Stages

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled
open P2 (BooleanCircuit)

theorem closedDelivered_eq_at (p : Params) {n : ℕ} (stages : List (ClosedStage p.grid))
    (hlen : stages.length = n) (u : Fin n) (hlast : u.val + 1 = n) :
    closedDelivered p stages = closedBundleWord (stages[u.val]?.getD default).lanes := by
  have hm : stages.length - 1 = u.val := by omega
  have hu : u.val < stages.length := hlen.symm ▸ u.isLt
  have he : stages.getLast? = some (stages[u.val]?.getD default) := by
    rw [List.getLast?_eq_getElem?, hm, List.getElem?_eq_getElem hu]
    rfl
  rw [closedDelivered, he]
  rfl

theorem closedStages_outputLength (p : Params) (order width : ℕ) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length width) (ciphertexts : List (List Bool)) :
    (closedDelivered p <$> (closedStages p order width C key ciphertexts).program).AllLeaves
      (fun output => output.length = closedEvalWidth p) := by
  let fresh := fun i : Fin C.1 => (closedEvalInput p key (ciphertexts[i.val]?.getD [])).isFresh
  let n := (closedGates C fresh).length
  have hn : 0 < n := closedGates_length_pos C fresh
  let u : Fin n := ⟨n - 1, by omega⟩
  have hl : u.val + 1 = n := by dsimp only [u]; omega
  apply allLeaves_map (closedDelivered p)
  refine allLeaves_imp (closedStages_shape p order width C key ciphertexts) ?_
  intro stages h
  have hc : (stages[u.val]?.getD default).lanes.length = p.nu := by
    have hwidth := h.2 u
    change (stages[u.val]?.getD default).lanes.length = closedLaneCount p u at hwidth
    rw [closedLaneCount, ite_eq_left hl] at hwidth
    exact hwidth
  change (closedDelivered p stages).length = closedEvalWidth p
  rw [closedDelivered_eq_at p stages h.1 u hl]
  simp only [closedBundleWord, List.length_cons, bundleWord_length, hc, closedEvalWidth, Nat.add_comm]

private theorem closedEval_cases (F : ActionFamily) (p : Params) (evk : List Bool)
    (circuit : Option BooleanCircuit) (ciphertexts : List (List Bool))
    (P : EvalProcedure (List Bool) → Prop)
    (fallback : P (EvalProcedure.done (closedEvalFallback p)))
    (ready : ∀ pp (desc : DescriptionHeader) (C : BooleanCircuit)
        (key : ClosedEvalKey p.dictionaryList.length desc.pointBits),
      let stages := closedStages p desc.order desc.pointBits C key ciphertexts
      P (EvalProcedure.ofRaw F p.b desc.pointBits pp
        ⟨stages.qubits, closedDelivered p <$> stages.program⟩)) :
    P (closedEval F p evk circuit ciphertexts) := by
  unfold closedEval
  rcases readClosedKey F p.b evk with _ | ⟨pp, desc, word⟩
  · exact fallback
  rcases circuit with _ | C
  · exact fallback
  dsimp only
  split
  · split
    · exact fallback
    · exact ready pp desc C _
  · exact fallback

private def closedHasWidth (p : Params) (proc : EvalProcedure (List Bool)) : Prop :=
  proc.procedure.program.AllLeaves (fun output => output.length = closedEvalWidth p)

private theorem zeroBundleWord_length (n : ℕ) :
    (true :: List.replicate n false).length = 1 + n := by
  rw [List.length_cons, List.length_replicate, Nat.add_comm]

private theorem closedHasWidth_fallback (p : Params) :
    closedHasWidth p (EvalProcedure.done (closedEvalFallback p)) :=
  zeroBundleWord_length (p.nu * laneWidth p.grid)

private theorem closedHasWidth_ready (F : ActionFamily) (p : Params) (ciphertexts : List (List Bool))
    (pp : List Bool) (desc : DescriptionHeader) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length desc.pointBits) :
    let stages := closedStages p desc.order desc.pointBits C key ciphertexts
    closedHasWidth p (EvalProcedure.ofRaw F p.b desc.pointBits pp
      ⟨stages.qubits, closedDelivered p <$> stages.program⟩) :=
  closedStages_outputLength p desc.order desc.pointBits C key ciphertexts

theorem closedEval_outputLength (F : ActionFamily) (p : Params) (evk : List Bool)
    (circuit : Option BooleanCircuit) (ciphertexts : List (List Bool)) :
    (closedEval F p evk circuit ciphertexts).procedure.program.AllLeaves
      (fun output => output.length = closedEvalWidth p) :=
  closedEval_cases F p evk circuit ciphertexts (closedHasWidth p)
    (closedHasWidth_fallback p) (closedHasWidth_ready F p ciphertexts)

end LevelledHE.Lib.GClosed
end
