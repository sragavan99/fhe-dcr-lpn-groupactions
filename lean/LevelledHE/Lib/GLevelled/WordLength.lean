module

public import LevelledHE.Defs.G.LevelledEfficiency
public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GLevelled


open G
open P2 (BooleanCircuit QWord)

variable {α β : Type}

theorem flatMap_fixed_width (xs : List α) (f : α → List β) (width : ℕ)
    (h : ∀ x ∈ xs, (f x).length = width) :
    (xs.flatMap f).length = xs.length * width := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem flatten_ofFn_eq_replicate {n : ℕ} (f : Fin n → List α) (w : Fin n → ℕ) (bit : α)
    (h : ∀ i, f i = List.replicate (w i) bit) :
    (List.ofFn f).flatten = List.replicate (List.ofFn w).sum bit := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.flatten_nil, List.sum_nil, List.replicate_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := w), List.flatten_cons, List.sum_cons, h,
      ih (fun i => f i.succ) (fun i => w i.succ) (fun i => h i.succ),
      List.replicate_append_replicate]

private theorem lane_weight_length (p : Grid) (lane : Lane p) :
    (List.ofFn fun i => writeBits (Nat.clog 2 p.Q) (lane.weights i).val).flatten.length =
      p.b * Nat.clog 2 p.Q := by
  rw [List.flatten_eq_flatMap]
  simpa only [List.length_ofFn] using flatMap_fixed_width
    (List.ofFn fun i => writeBits (Nat.clog 2 p.Q) (lane.weights i).val) id (Nat.clog 2 p.Q)
    (fun word hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact List.length_ofFn)

private theorem lane_table_length (p : Grid) (lane : Lane p) (i : Fin p.r) :
    (List.ofFn fun j => writeBits p.uBits (lane.tables i j).val).flatten.length =
      p.prime i * p.uBits := by
  rw [List.flatten_eq_flatMap]
  simpa only [List.length_ofFn] using flatMap_fixed_width
    (List.ofFn fun j => writeBits p.uBits (lane.tables i j).val) id p.uBits
    (fun word hw => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; exact List.length_ofFn)

private theorem sum_prime_mul_uBits (p : Grid) :
    (List.ofFn fun i : Fin p.r => p.prime i * p.uBits).sum = p.uBits * p.primes.sum := by
  calc
    _ = (p.primes.map (fun q => p.uBits * q)).sum := by
      congr 1
      have hMap := congrArg (List.map fun q : ℕ => p.uBits * q) (List.ofFn_get p.primes)
      rw [List.map_ofFn] at hMap
      rw [← hMap]
      apply congrArg List.ofFn
      funext i
      exact Nat.mul_comm _ _
    _ = _ := by
      simpa only [List.map_id, id_eq] using List.sum_map_mul_left p.primes id p.uBits

theorem lane_word_length {p : Grid} (lane : Lane p) : lane.word.length = laneWidth p := by
  have hAngle : (writeBits 2 lane.theta.val).length = 2 := List.length_ofFn
  simp only [Lane.word, laneWidth, List.length_append, List.length_singleton, hAngle,
    lane_weight_length]
  have h : (List.ofFn fun k : Fin p.r =>
      (List.ofFn fun y => writeBits p.uBits (lane.tables k y).val).flatten).flatten.length =
        p.uBits * p.primes.sum := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, lane_table_length, sum_prime_mul_uBits]
  change 3 + (_ : ℕ) + _ = _
  rw [h]

theorem bundleWord_length {p : Grid} (lanes : List (Lane p)) :
    (bundleWord lanes).length = lanes.length * laneWidth p :=
  flatMap_fixed_width lanes Lane.word (laneWidth p) (fun lane _ => lane_word_length lane)

private theorem writeBits_zero (n : ℕ) : writeBits n 0 = List.replicate n false := by
  simp only [writeBits, Nat.zero_testBit, List.ofFn_const]

theorem zeroLane_word (p : Grid) : (zeroLane p).word = List.replicate (laneWidth p) false := by
  unfold Lane.word
  change writeBits 2 0 ++ [false] ++
    (List.ofFn fun _ : Fin p.b => writeBits (Nat.clog 2 p.Q) 0).flatten ++
    (List.ofFn fun k : Fin p.r =>
      (List.ofFn fun _ : Fin (p.prime k) => writeBits p.uBits 0).flatten).flatten =
    List.replicate (laneWidth p) false
  simp only [writeBits_zero]
  have hWeights :
      (List.ofFn fun _ : Fin p.b => List.replicate (Nat.clog 2 p.Q) false).flatten =
        List.replicate (p.b * Nat.clog 2 p.Q) false := by
    rw [flatten_ofFn_eq_replicate _ (fun _ => Nat.clog 2 p.Q) false (fun _ => rfl),
      List.ofFn_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hTable (k : Fin p.r) :
      (List.ofFn fun _ : Fin (p.prime k) => List.replicate p.uBits false).flatten =
        List.replicate (p.prime k * p.uBits) false := by
    rw [flatten_ofFn_eq_replicate _ (fun _ => p.uBits) false (fun _ => rfl), List.ofFn_const,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hTables :
      (List.ofFn fun k : Fin p.r =>
        (List.ofFn fun _ : Fin (p.prime k) => List.replicate p.uBits false).flatten).flatten =
        List.replicate (p.uBits * p.primes.sum) false := by
    rw [flatten_ofFn_eq_replicate _ (fun k => p.prime k * p.uBits) false hTable]
    rw [sum_prime_mul_uBits]
  rw [hWeights, hTables, ← show List.replicate 1 false = [false] from rfl]
  simp only [List.replicate_append_replicate, laneWidth]

theorem levelledEvalFallback_word (p : Params) :
    bundleWord (List.replicate p.nu (zeroLane p.grid)) = levelledEvalFallback p := by
  have hReplicate (count : ℕ) :
      (List.replicate count (zeroLane p.grid)).flatMap Lane.word =
        List.replicate (count * laneWidth p.grid) false := by
    induction count with
    | zero => simp only [List.replicate_zero, List.flatMap_nil, Nat.zero_mul]
    | succ count ih =>
      rw [List.replicate_succ, List.flatMap_cons, zeroLane_word, ih, List.replicate_append_replicate,
        Nat.succ_mul, Nat.add_comm]
  exact hReplicate p.nu

private theorem stages_and_delivery_shape {b width n : ℕ} {J K I : Type} (nodes : List I)
    (lanes : List J) (selections : List K) {grid : Grid}
    (slotFor : List (LevelledStage grid) → I → J → P2.Program b width n (Lane grid))
    (select : List (LevelledStage grid) → K → P2.Program b width n (Lane grid)) :
    (do
      let stages ← nodes.foldlM (fun prior u => do
        let out ← P2.Program.recordOutcomes (lanes.mapM (slotFor prior u))
        pure (prior ++ [⟨out.1, out.2⟩])) []
      let delivered ← selections.mapM (select stages)
      pure (stages, delivered) :
        P2.Program b width n (List (LevelledStage grid) × List (Lane grid))).AllLeaves
    (fun out => out.1.length = nodes.length ∧ out.2.length = selections.length ∧
      ∀ stage ∈ out.1, stage.lanes.length = lanes.length) := by
  let inv (i : ℕ) (prior : List (LevelledStage grid)) :=
    prior.length = i ∧ ∀ stage ∈ prior, stage.lanes.length = lanes.length
  let step (prior : List (LevelledStage grid)) (u : I) :=
    (P2.Program.recordOutcomes (lanes.mapM (slotFor prior u))).bind
      (fun out => .done (prior ++ [⟨out.1, out.2⟩]))
  have hStep (i : ℕ) (prior : List (LevelledStage grid)) (u : I)
      (hprior : inv i prior) : (step prior u).AllLeaves (inv (i + 1)) := by
    unfold step
    apply allLeaves_bind (allLeaves_recordOutcomes (allLeaves_mapM_length _ _))
    intro results hLength
    change inv (i + 1) (prior ++ [⟨results.1, results.2⟩])
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hprior.1]
    · intro stage hstage
      rcases List.mem_append.mp hstage with hprev | hnew
      · exact hprior.2 _ hprev
      · rw [List.mem_singleton] at hnew
        subst stage
        exact hLength
  have hzero : inv 0 [] := ⟨rfl, by simp⟩
  have hstages := allLeaves_foldlM (f := step) (inv := inv) hStep nodes 0 [] hzero
  rw [Nat.zero_add] at hstages
  apply allLeaves_bind hstages
  intro stages hs
  apply allLeaves_bind (allLeaves_mapM_length (select stages) selections)
  intro delivered hdelivered
  exact ⟨hs.1, hdelivered, hs.2⟩

theorem levelledEvaluation_shape (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
    (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool)) :
    (levelledEvaluation p C order key inputs).program.AllLeaves fun out =>
      out.1.length = (levelledNodes C L).length ∧ out.2.length = p.nu ∧
      ∀ stage ∈ out.1, stage.lanes.length = p.nuIn (levelledNodes C L).length := by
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
  simpa only [levelledEvaluation, List.length_finRange, slotFor, select, qubits, stageQubits,
    outputQubits, indexBits, slotWidth, selection, count, nodes] using stages_and_delivery_shape
    (List.finRange nodes.length) (List.finRange count) (List.finRange p.nu) slotFor select

private theorem levelledEval_outputFormat (F : ActionFamily) (p : Params) (evk : List Bool)
    (circuit : Option BooleanCircuit) (inputs : List (List Bool)) :
    (levelledEval F p evk circuit inputs).procedure.program.AllLeaves
      (fun output => output.length = levelledOutputWidth p ∧
        ∃ lanes : List (Lane p.grid), lanes.length = p.nu ∧ bundleWord lanes = output) := by
  have fallback : (EvalProcedure.done (levelledEvalFallback p)).procedure.program.AllLeaves
      (fun output => output.length = levelledOutputWidth p ∧
        ∃ lanes : List (Lane p.grid), lanes.length = p.nu ∧ bundleWord lanes = output) :=
    ⟨List.length_replicate, List.replicate p.nu (zeroLane p.grid), List.length_replicate,
      levelledEvalFallback_word p⟩
  unfold levelledEval
  cases hKey : readLevelledEvalKey p.b p.dictionaryList.length evk with
  | none => exact fallback
  | some key =>
    cases circuit with
    | none => exact fallback
    | some circuit =>
      dsimp only
      by_cases hp : key.pp.length = F.descriptionBits p.b ∧
          key.description.pointBits = F.pointBits p.b ∧ circuit.depth ≤ key.depth ∧
          circuit.1 = inputs.length
      · rw [ite_eq_left hp]
        simp only [EvalProcedure.ofRaw]
        apply allLeaves_map
        apply allLeaves_imp (levelledEvaluation_shape _ _ _ _ _)
        intro out h
        exact ⟨by rw [Function.comp_apply, bundleWord_length, h.2.1]; rfl, out.2, h.2.1, rfl⟩
      · rw [ite_eq_right hp]
        exact fallback

/-- Every leaf of the raw evaluator returns exactly its prescribed list of lane words. -/
theorem levelledOutputFormat_proved (F : ActionFamily) : LevelledOutputFormat F := by
  intro lam evk circuit inputs
  exact levelledEval_outputFormat F (G.params lam) evk (BooleanCircuit.decode circuit) inputs

end LevelledHE.Lib.GLevelled
end
