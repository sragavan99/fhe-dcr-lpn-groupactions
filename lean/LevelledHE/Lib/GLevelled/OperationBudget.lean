module

public import LevelledHE.Lib.GReadAlt.LaneOperations
public import LevelledHE.Lib.GLevelled.ActionCount
public import LevelledHE.Lib.GLevelled.Circuit
public import LevelledHE.Lib.GLevelled.EvalBudget

public import LevelledHE.Lib.GSetupAlt.ReplayWidths
import LevelledHE.Lib.GRead.PrimeGrid
import CslibFrontier.Foundations.Data.Nat.Log
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Circuits Cslib.Encoding
open Turing.MultiTapeTM (encUnary encUnary_apply)
open P2 (QWord blockWires fairWord)
open Lib.GRead Lib.GReadAlt Lib.GSetupAlt
open Lib.GTransition (maxOperations_bind_le maxOperations_rewire)

variable {b width n : ℕ} {α β γ : Type}

theorem map_operations (f : α → β) (program : P2.Program b width n α) :
    (f <$> program).maxOperations false = program.maxOperations false := by
  change (program.bind fun a => .done (f a)).maxOperations false = _
  induction program with
  | done => rfl
  | gate _ _ _ ih => exact congrArg (1 + ·) ih
  | measure _ _ ih => simp only [P2.Program.bind, P2.Program.maxOperations, ih]
  | primitive _ _ _ ih => simp only [P2.Program.bind, P2.Program.maxOperations, ih]

theorem record_operations (program : P2.Program b width n α) :
    program.recordOutcomes.maxOperations false = program.maxOperations false := by
  induction program with
  | done => rfl
  | gate _ _ _ ih => exact congrArg (1 + ·) ih
  | measure _ _ ih => simp only [P2.Program.recordOutcomes, P2.Program.maxOperations, map_operations, ih]
  | primitive _ _ _ ih => simp only [P2.Program.recordOutcomes, P2.Program.maxOperations, map_operations, ih]

theorem bind_operations {p : P2.Program b width n α} {f : α → P2.Program b width n β}
    {a cap : ℕ} (hp : p.maxOperations false ≤ a) (hf : ∀ x, (f x).maxOperations false ≤ cap) :
    (p >>= f).maxOperations false ≤ a + cap :=
  (maxOperations_bind_le false p f cap hf).trans (Nat.add_le_add_right hp cap)

theorem mapM_operations (xs : List γ) (f : γ → P2.Program b width n α) (cap : ℕ)
    (hf : ∀ x ∈ xs, (f x).maxOperations false ≤ cap) :
    (xs.mapM f).maxOperations false ≤ xs.length * cap := by
  induction xs with
  | nil => simp only [List.mapM_nil, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons a xs ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply bind_operations (hf a (List.mem_cons_self ..))
    intro y
    change (List.cons y <$> xs.mapM f).maxOperations false ≤ _
    rw [map_operations]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem foldlM_operations (xs : List γ) (f : α → γ → P2.Program b width n α)
    (cap : ℕ) (hf : ∀ init x, x ∈ xs → (f init x).maxOperations false ≤ cap) (init : α) :
    (xs.foldlM f init).maxOperations false ≤ xs.length * cap := by
  induction xs generalizing init with
  | nil => simp only [List.foldlM_nil, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact bind_operations (hf init x (List.mem_cons_self ..))
      (ih fun s a ha => hf s a (List.mem_cons_of_mem _ ha))

/-- Maximum operations per slot, charging the selection, phase trials and lane completion. -/
def levelledSlotOperations (p : Params) (width count : ℕ) : ℕ :=
  2 * levelledSelectionBits p count +
    (phaseOperations p.b width p.J p.v (p.J + 1) + laneOperations p.grid)

private theorem levelledNodeLane_operations (p : Params) (C : P2.BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (nodes : List (LevelledNode C)) (node : LevelledNode C) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) :
    (levelledNodeLane p C order (levelledSelectionBits p nodes.length) key nodes node inputs
      prior).maxOperations false ≤ levelledSlotOperations p width nodes.length := by
  have hphase (m : ℕ) (hm : m ≤ p.J + 1) :
      phaseOperations p.b width p.J p.v m ≤ phaseOperations p.b width p.J p.v (p.J + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) 1
  unfold levelledNodeLane levelledSlotOperations
  by_cases h0 : node.1 = 0
  · erw [ite_eq_left h0]
    exact (initialLane_operations _ _ _ _ _ _ _).trans <|
      (Nat.add_le_add_right (hphase _ (Nat.succ_pos _)) _).trans (Nat.le_add_left _ _)
  · erw [ite_eq_right h0]
    by_cases hL : node.1 - 1 < L
    · erw [dite_eq_left hL]
      refine (gateLane_operations _ _ _ _ _ _ _ _).trans ?_
      rw [Lib.GRead.dictionaryList_length]
      exact Nat.add_le_add_left (Nat.add_le_add_right (hphase _ (Nat.le_succ _)) _) _
    · erw [dite_eq_right hL]
      exact Nat.zero_le _

private theorem stages_and_delivery_operations {I K M : Type} {grid : Grid}
    (nodes : List I) (lanes : List K) (selections : List M) (slotCap selectionCap : ℕ)
    (slotFor : List (LevelledStage grid) → I → K → P2.Program b width n (Lane grid))
    (select : List (LevelledStage grid) → M → P2.Program b width n (Lane grid))
    (hslot : ∀ prior u j, (slotFor prior u j).maxOperations false ≤ slotCap)
    (hselect : ∀ prior i, (select prior i).maxOperations false ≤ selectionCap) :
    (do
      let stages ← nodes.foldlM (fun prior u => do
        let out ← P2.Program.recordOutcomes (lanes.mapM (slotFor prior u))
        pure (prior ++ [⟨out.1, out.2⟩])) []
      let delivered ← selections.mapM (select stages)
      pure (stages, delivered) : P2.Program b width n _).maxOperations false ≤
        nodes.length * (lanes.length * slotCap) + selections.length * selectionCap := by
  apply bind_operations
  · apply foldlM_operations
    intro prior u _
    have h := mapM_operations lanes (slotFor prior u) slotCap (fun j _ => hslot prior u j)
    rw [← record_operations] at h
    have hbound := bind_operations h (f := fun out => pure (prior ++ [⟨out.1, out.2⟩]))
      (cap := 0) (fun _ => Nat.le_refl 0)
    exact hbound
  · intro stages
    have h := mapM_operations selections (select stages) selectionCap (fun i _ => hselect stages i)
    have hbound := bind_operations h (f := fun delivered => pure (stages, delivered))
      (cap := 0) (fun _ => Nat.le_refl 0)
    exact hbound

/-- A branchwise bound on all ordinary gates, measurements and action calls. -/
theorem levelledEvaluation_operations (p : Params) (C : P2.BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) :
    let nodes := (levelledNodes C L).length
    (levelledEvaluation p C order key inputs).program.maxOperations false ≤
      nodes * (p.nuIn nodes * levelledSlotOperations p width nodes) +
        p.nu * (2 * Nat.log2 (p.nuIn nodes)) := by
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
      ((blockWires slot).trans (Fin.castAddEmb outputQubits))
  let select (stages : List (LevelledStage p.grid)) (i : Fin p.nu) :
      P2.Program p.b width qubits (Lane p.grid) := do
    let output := (stages[levelledOutputIndex C L]?.getD default).lanes
    let bundle := List.ofFn fun i : Fin count => output[i.val]?.getD (zeroLane p.grid)
    let coins ← fairWord ((blockWires (size := indexBits) i).trans (Fin.natAddEmb stageQubits))
    let fit : Nat.log2 bundle.length = indexBits := by simp only [bundle, indexBits, List.length_ofFn]
    pure (evalSelectLane p.grid bundle (fun j => coins (Fin.cast fit j)))
  have hslot prior u j : (slotFor prior u j).maxOperations false ≤
      levelledSlotOperations p width nodes.length := by
    simp only [slotFor, maxOperations_rewire]
    exact levelledNodeLane_operations p C order key nodes (nodes.get u) inputs prior
  have hselect prior i : (select prior i).maxOperations false ≤ 2 * indexBits := by
    let output := (prior[levelledOutputIndex C L]?.getD default).lanes
    let bundle := List.ofFn fun i : Fin count => output[i.val]?.getD (zeroLane p.grid)
    let fit : Nat.log2 bundle.length = indexBits := by simp only [bundle, indexBits, List.length_ofFn]
    let wires : Fin indexBits ↪ Fin qubits :=
      (blockWires (size := indexBits) i).trans (Fin.natAddEmb stageQubits)
    change ((fun coins : QWord indexBits => evalSelectLane p.grid bundle
      (fun j => coins (Fin.cast fit j))) <$>
        fairWord (κ := p.b) (width := width) wires).maxOperations false ≤ _
    exact (map_operations _ _).le.trans (fairWord_operations wires)
  simpa only [levelledEvaluation, List.length_finRange, slotFor, select, qubits, stageQubits,
    outputQubits, indexBits, slotWidth, selection, count, nodes] using
    stages_and_delivery_operations (List.finRange nodes.length) (List.finRange count)
      (List.finRange p.nu) _ _ slotFor select hslot hselect

private theorem readFrame_payload_le {word left rest : List Bool}
    (h : P2.readFrame word = some (left, rest)) : rest.length ≤ word.length := by
  induction word using P2.readFrame.induct generalizing left rest with
  | case1 ws =>
    simp only [P2.readFrame, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Nat.le_succ _
  | case2 bit ws ih =>
    simp only [P2.readFrame, Option.map_eq_some_iff] at h
    obtain ⟨⟨frame, suffix⟩, hFrame, hParts⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hParts
    exact (ih hFrame).trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | case3 word hFalse hTrue =>
    cases word with
    | nil => simp [P2.readFrame] at h
    | cons bit tail =>
      cases bit
      · exact False.elim (hFalse tail rfl)
      · cases tail with
        | nil => simp [P2.readFrame] at h
        | cons next tail => exact False.elim (hTrue next tail rfl)

/-- A valid key has at least one positive-width pair of point words per level. -/
theorem readLevelledEvalKey_depth_le {b J : ℕ} {word : List Bool} {key : RawLevelledKey J}
    (h : readLevelledEvalKey b J word = some key) : key.depth ≤ word.length := by
  unfold readLevelledEvalKey at h
  cases hPub : P2.readFrame word with
  | none => simp only [hPub, bind, Option.bind, reduceCtorEq] at h
  | some pub =>
    obtain ⟨pp, rest⟩ := pub
    cases hDesc : P2.decodeActionDescription b pp with
    | none => simp only [hPub, hDesc, bind, Option.bind, reduceCtorEq] at h
    | some desc =>
      cases hDep : P2.readFrame rest with
      | none => simp only [hPub, hDesc, hDep, bind, Option.bind, reduceCtorEq] at h
      | some dep =>
        obtain ⟨depthWord, payload⟩ := dep
        simp only [hPub, hDesc, hDep, bind, Option.bind] at h
        split at h
        · rename_i hFormat
          cases h
          apply Nat.le_trans ?_ ((readFrame_payload_le hDep).trans (readFrame_payload_le hPub))
          rw [hFormat.2.2]
          calc
            natOfBits depthWord ≤ natOfBits depthWord + 1 + natOfBits depthWord * J := by omega
            _ ≤ 2 * desc.pointBits * _ :=
              Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hFormat.2.1)
        · contradiction

theorem encoded_input_field_lengths (x : QuantumEvalInput) :
    x.lam ≤ (encQuantumEvalInput x).length ∧
      x.evalKey.length ≤ (encQuantumEvalInput x).length ∧
      x.circuit.length ≤ (encQuantumEvalInput x).length := by
  change _ ∧ _ ≤ ((encProd encUnary (encProd encBits (encProd encBits (encList encBits))))
    (x.lam, x.evalKey, x.circuit, x.ciphertexts)).length ∧ _ ≤ _
  simp only [encQuantumEvalInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    length_encProd, encUnary_apply, List.length_replicate, encBits_apply, id_eq]
  omega

theorem decodedCircuit_size_le {word : List Bool} {C : P2.BooleanCircuit}
    (h : P2.BooleanCircuit.decode word = some C) : C.size ≤ 2 * word.length := by
  have hword : P2.BooleanCircuit.enc C = word := by
    unfold P2.BooleanCircuit.decode at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, _, hc⟩ := h
    split at hc
    · obtain rfl := Option.some.inj hc
      assumption
    · contradiction
  rw [← hword]
  have hInput := Circuit.le_length_encCircuit encNandOp C
  have hGates := Circuit.size_le_length_encCircuit encNandOp C
  change C.1 + C.2.size ≤ 2 * (Circuit.encCircuit encNandOp 1 C).length
  omega

theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

private theorem laneTablesQubits_le (b primeMax : ℕ) (primes : List ℕ)
    (hMax : ∀ q ∈ primes, q ≤ primeMax) :
    laneTablesQubits b primes ≤ primes.length * (primeMax * (b ^ 2 * primeMax)) := by
  induction primes with
  | nil => simp [laneTablesQubits]
  | cons q qs ih =>
    rw [laneTablesQubits, laneDrawQubits, List.length_cons, Nat.succ_mul,
      Nat.add_comm (qs.length * _) _]
    exact Nat.add_le_add (Nat.mul_le_mul (hMax q (List.mem_cons_self ..))
      (Nat.mul_le_mul_left _ ((clog_two_le q).trans (hMax q (List.mem_cons_self ..)))))
      (ih (fun r hr => hMax r (List.mem_cons_of_mem _ hr)))

theorem laneOperations_bound (p : Params) :
    laneOperations p.grid ≤
      2 * ((15 + p.b) * ((32 * (15 + p.b)^2) * (p.b^2 * (32 * (15 + p.b)^2))) + 2) + 9 := by
  have hb : 1 ≤ p.b := (show 1 ≤ 8 by decide).trans (Nat.le_add_left _ _)
  have rBound : p.r ≤ 15 + p.b := (grid_r_le p.grid).trans <| by
    have hj := clog_two_le (p.b + 1)
    change Nat.clog 2 (p.b + 1) ≤ _ at hj
    change 14 + Nat.clog 2 (p.b + 1) ≤ _
    omega
  let M := 32 * (15 + p.b)^2
  have hMax (q : ℕ) (hq : q ∈ p.primes) : q ≤ M := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hp := grid_prime_le_lastPrime p.grid hb ⟨i, hi⟩
    exact hp.trans ((grid_lastPrime_le p.grid hb).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rBound _))
  have ht := laneTablesQubits_le p.b M p.primes hMax
  unfold laneOperations laneCoinQubits
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (ht.trans (Nat.mul_le_mul_right _ rBound)) _)) _

/-- All operations in the raw evaluator are polynomial in the whole encoded input,
including failed parsing and branches with malformed operand words. -/
theorem levelledEval_operations_polynomial (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ x : QuantumEvalInput,
      let proc := ((levelledScheme F).evaluateOn x).procedure
      Program.OnlyAction proc.program ∧
      proc.program.maxOperations false ≤ P.eval (encQuantumEvalInput x).length := by
  obtain ⟨B, hB⟩ := Lib.GSetup.params_b_polynomiallyBounded.exists_polynomial_le
  obtain ⟨J, hJ⟩ := paramsDictionaryLength_polynomiallyBounded.exists_polynomial_le
  obtain ⟨W, hW⟩ := (paramsPointWidth_polynomiallyBounded F).exists_polynomial_le
  let nodesBound (n : ℕ) := (n + 1) * (2 * n)
  let lanesBound (n : ℕ) := 2 * (2 ^ 16 * ((n + 2)^2 + 1 + (nodesBound n + 2)) + 1)
  let outputBound (n : ℕ) := 2 * (2 ^ 16 * ((n + 2)^2 + 1) + 1)
  let termBound (n : ℕ) := phaseOperations (B.eval n) (W.eval n) (J.eval n) (n + 2) (J.eval n + 1)
  let primeBound (n : ℕ) := 32 * (15 + B.eval n)^2
  let coinBound (n : ℕ) := 2 * ((15 + B.eval n) * (primeBound n * ((B.eval n)^2 * primeBound n)) + 2) + 9
  let slotBound (n : ℕ) := 2 * (2 * 201 * lanesBound n) + (termBound n + coinBound n)
  let budget (n : ℕ) := nodesBound n * (lanesBound n * slotBound n) + outputBound n * (2 * lanesBound n)
  have hBudget : PolynomiallyBounded budget := by
    dsimp only [budget, slotBound, coinBound, primeBound, termBound, outputBound, lanesBound, nodesBound,
      phaseOperations, phaseTermCap, phaseTrialOperations, phaseEstimateOperations, phaseTestOperations,
      trialRepetitions]
    fun_prop
  obtain ⟨P, hP⟩ := hBudget.exists_polynomial_le
  refine ⟨P, fun x => ?_⟩
  let n := (encQuantumEvalInput x).length
  let p := G.params x.lam
  change Program.OnlyAction (levelledEval F p x.evalKey (P2.BooleanCircuit.decode x.circuit) x.ciphertexts
    ).procedure.program ∧
      (levelledEval F p x.evalKey (P2.BooleanCircuit.decode x.circuit) x.ciphertexts
      ).procedure.program.maxOperations false ≤ P.eval n
  unfold levelledEval
  cases hKey : readLevelledEvalKey p.b p.dictionaryList.length x.evalKey with
  | none => exact ⟨trivial, Nat.zero_le _⟩
  | some key =>
    cases hCircuit : P2.BooleanCircuit.decode x.circuit with
    | none => exact ⟨trivial, Nat.zero_le _⟩
    | some C =>
      dsimp only
      by_cases hFormat : key.pp.length = F.descriptionBits p.b ∧
          key.description.pointBits = F.pointBits p.b ∧
          C.depth ≤ key.depth ∧ C.1 = x.ciphertexts.length
      · rw [ite_eq_left hFormat]
        let eval := levelledEvaluation p C key.description.order key.data x.ciphertexts
        change Program.OnlyAction ((bundleWord ∘ Prod.snd) <$> eval.program) ∧
          ((bundleWord ∘ Prod.snd) <$> eval.program).maxOperations false ≤ _
        refine ⟨((levelledEvaluation_actionCount p C key.description.order key.data x.ciphertexts).map _).1, ?_⟩
        rw [map_operations]
        apply (levelledEvaluation_operations p C key.description.order key.data x.ciphertexts).trans
        refine Nat.le_trans ?_ (hP n).2
        obtain ⟨hLam, hKeyLen, hCircuitLen⟩ := encoded_input_field_lengths x
        let nodes := (levelledNodes C key.depth).length
        have hNodes : nodes ≤ nodesBound n := (levelledNodes_length_le C key.depth).trans
          (Nat.mul_le_mul (Nat.succ_le_succ ((readLevelledEvalKey_depth_le hKey).trans hKeyLen))
            ((decodedCircuit_size_le hCircuit).trans (Nat.mul_le_mul_left 2 hCircuitLen)))
        have hV : p.v ≤ n + 2 := (clog_two_le (x.lam + 2)).trans (Nat.add_le_add_right hLam 2)
        have hClog : Nat.clog 2 (nodes + 2) ≤ nodesBound n + 2 :=
          (clog_two_le (nodes + 2)).trans (Nat.add_le_add_right hNodes 2)
        have hLanes : p.nuIn nodes ≤ lanesBound n := by
          unfold Params.nuIn lanesBound
          refine (Nat.two_pow_clog_two_le _).trans ?_
          gcongr
        have hOutput : p.nu ≤ outputBound n := by
          unfold Params.nu outputBound
          refine (Nat.two_pow_clog_two_le _).trans ?_
          gcongr
        have hLog : Nat.log2 (p.nuIn nodes) ≤ lanesBound n := (Nat.log2_le_self _).trans hLanes
        have hb : p.b ≤ B.eval n := (hB x.lam).2.trans (Polynomial.eval_mono B hLam)
        have hj : p.J ≤ J.eval n := by
          change p.grid.J ≤ _
          rw [← dictionaryList_length]
          exact (hJ x.lam).2.trans (Polynomial.eval_mono J hLam)
        have hw : key.description.pointBits ≤ W.eval n := by
          rw [hFormat.2.1]
          exact (hW x.lam).2.trans (Polynomial.eval_mono W hLam)
        have hTerm : phaseOperations p.b key.description.pointBits p.J p.v (p.J + 1) ≤ termBound n := by
          unfold termBound phaseOperations phaseTermCap phaseTrialOperations phaseEstimateOperations
            phaseTestOperations trialRepetitions
          gcongr
        have hCoin : laneOperations p.grid ≤ coinBound n := by
          apply (laneOperations_bound p).trans
          unfold coinBound primeBound
          gcongr
        have hSel : levelledSelectionBits p nodes ≤ 2 * 201 * lanesBound n :=
          Nat.mul_le_mul_left _ hLog
        have hSlot : levelledSlotOperations p key.description.pointBits nodes ≤ slotBound n :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hSel) (Nat.add_le_add hTerm hCoin)
        exact Nat.add_le_add (Nat.mul_le_mul hNodes (Nat.mul_le_mul hLanes hSlot))
          (Nat.mul_le_mul hOutput (Nat.mul_le_mul_left 2 hLog))
      · rw [ite_eq_right hFormat]
        exact ⟨trivial, Nat.zero_le _⟩

end LevelledHE.Lib.GLevelled
end
