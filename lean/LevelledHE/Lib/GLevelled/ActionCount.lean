module

public import LevelledHE.Lib.GLevelled.ProgramFacts
public import LevelledHE.Lib.GRead.LaneProgram
public import LevelledHE.Lib.GRead.Dictionary

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G
open P2 (QWord RawPointPair BooleanCircuit)
open Lib.GTransition
open Lib.GRead

variable {b width n m : ℕ} {α β γ : Type}

/-- A branchwise upper bound on coherent action calls, with every primitive of that form. -/
def ActionCount (cap : ℕ) (program : P2.Program b width n α) : Prop :=
  Program.OnlyAction program ∧ program.maxOperations true ≤ cap

theorem ActionCount.done (a : α) (cap : ℕ) :
    ActionCount cap (.done a : P2.Program b width n α) :=
  ⟨trivial, Nat.zero_le _⟩

theorem ActionCount.mono {p : P2.Program b width n α} {cap budget : ℕ}
    (h : ActionCount cap p) (hBudget : cap ≤ budget) : ActionCount budget p :=
  ⟨h.1, h.2.trans hBudget⟩

theorem ActionCount.bind {p : P2.Program b width n α} {f : α → P2.Program b width n β}
    {cap budget : ℕ} (hp : ActionCount cap p) (hf : ∀ a, ActionCount budget (f a)) :
    ActionCount (cap + budget) (p >>= f) :=
  ⟨onlyAction_bind p f hp.1 (fun a => (hf a).1),
    (maxOperations_bind_le true p f budget (fun a => (hf a).2)).trans
      (Nat.add_le_add_right hp.2 _)⟩

theorem ActionCount.map {p : P2.Program b width n α} (f : α → β) {cap : ℕ}
    (h : ActionCount cap p) : ActionCount cap (f <$> p) :=
  h.bind (fun a => ActionCount.done (f a) 0)

theorem ActionCount.rewire {p : P2.Program b width n α} (wires : Fin n ↪ Fin m)
    {cap : ℕ} (hp : ActionCount cap p) : ActionCount cap (p.rewire wires) :=
  ⟨onlyAction_rewire p wires hp.1, (maxOperations_rewire _ _ _).le.trans hp.2⟩

theorem ActionCount.recordOutcomes {p : P2.Program b width n α} {cap : ℕ}
    (hp : ActionCount cap p) : ActionCount cap p.recordOutcomes := by
  induction p generalizing cap with
  | done a => exact ActionCount.done _ _
  | gate g valid next ih =>
    have hnext : ActionCount cap next := ⟨hp.1, by
      simpa only [P2.Program.maxOperations, ite_true, zero_add] using hp.2⟩
    exact ⟨(ih hnext).1, by
      simpa only [P2.Program.recordOutcomes, P2.Program.maxOperations, ite_true, zero_add]
        using (ih hnext).2⟩
  | measure i next ih =>
    have hb (bit : Bool) : ActionCount cap (next bit) := by
      have hn := hp.2
      simp only [P2.Program.maxOperations, ite_true, zero_add] at hn
      exact ⟨hp.1 bit, match bit with
        | false => (le_max_left _ _).trans hn
        | true => (le_max_right _ _).trans hn⟩
    constructor
    · exact fun bit => ((ih bit (hb bit)).map _).1
    · simp only [P2.Program.recordOutcomes, P2.Program.maxOperations, ite_true, zero_add]
      exact max_le ((ih false (hb false)).map _).2 ((ih true (hb true)).map _).2
  | primitive code wires next ih =>
    cases code with
    | fourier => exact False.elim hp.1
    | rotated => exact False.elim hp.1
    | action =>
      have hCap : 1 + Finset.univ.sup (fun bits => (next bits).maxOperations true) ≤ cap := hp.2
      have hk (bits : QWord 0) : ActionCount (cap - 1) (next bits) := by
        have hb : bits = Fin.elim0 := Subsingleton.elim _ _
        have hl := Finset.le_sup (f := fun bits => (next bits).maxOperations true) (Finset.mem_univ bits)
        exact ⟨hb ▸ hp.1, by omega⟩
      constructor
      · exact ((ih Fin.elim0 (hk Fin.elim0)).map _).1
      · change 1 + Finset.univ.sup
          (fun bits => ((fun result => (List.ofFn bits ++ result.1, result.2)) <$>
            (next bits).recordOutcomes).maxOperations true) ≤ cap
        have hSup : Finset.univ.sup
            (fun bits => ((fun result => (List.ofFn bits ++ result.1, result.2)) <$>
              (next bits).recordOutcomes).maxOperations true) ≤ cap - 1 :=
          Finset.sup_le (fun bits _ => ((ih bits (hk bits)).map _).2)
        omega

theorem actionCount_mapM (xs : List γ) (f : γ → P2.Program b width n α)
    (cap : ℕ) (hf : ∀ x ∈ xs, ActionCount cap (f x)) :
    ActionCount (xs.length * cap) (xs.mapM f) := by
  induction xs with
  | nil => exact ActionCount.done _ _
  | cons a xs ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (hf a (List.mem_cons_self ..)).bind
      (fun a' => (ih (fun x hx => hf x (List.mem_cons_of_mem a hx))).map (List.cons a'))

theorem actionCount_foldlM (xs : List γ) (f : α → γ → P2.Program b width n α)
    (cap : ℕ) (hf : ∀ init x, x ∈ xs → ActionCount cap (f init x)) (init : α) :
    ActionCount (xs.length * cap) (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => exact ActionCount.done _ _
  | cons a xs ih =>
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (hf init a (List.mem_cons_self ..)).bind
      (ih (fun s x hx => hf s x (List.mem_cons_of_mem a hx)))

theorem actionCount_fairWord {k : ℕ} (wires : Fin k → Fin n) :
    ActionCount 0 (P2.fairWord (κ := b) (width := width) wires) :=
  ⟨onlyAction_of_zero_primitives (zero_primitives_fairWord _), (zero_primitives_fairWord _).le⟩

theorem evalInitialLane_actionCount (p : Grid) (order width J v selection : ℕ)
    (pair : RawPointPair width) (hJ : 1 ≤ J) :
    ActionCount (phaseTrialCap J v) (evalInitialLaneProgramIn p order width J v selection pair) := by
  unfold evalInitialLaneProgramIn
  apply ActionCount.rewire
  exact (show ActionCount _ _ from phaseLaneProgramRaw_action_calls p order width J v [(pair, 1 / 2)]).mono
    (mul_phaseTermCap_le _ _ _ hJ)

theorem evalGateLane_actionCount (p : Grid) (order width J v selection : ℕ)
    (pairs : PairTable p (QWord width)) (input : EvalLaneInput p)
    (hJ : p.dictionaryList.length ≤ J) :
    ActionCount (phaseTrialCap J v) (evalGateLaneProgramIn p order width J v selection pairs input) := by
  unfold evalGateLaneProgramIn
  split
  · rw [← Nat.zero_add (phaseTrialCap J v)]
    apply (actionCount_fairWord _).bind
    intro coins
    apply ActionCount.rewire
    let terms := List.ofFn fun j => (pairs j, input.coefficients coins j)
    have hl : terms.length ≤ J := List.length_ofFn.trans_le hJ
    exact (show ActionCount _ _ from phaseLaneProgramRaw_action_calls p order width J v terms).mono
      (mul_phaseTermCap_le _ _ _ hl)
  · exact ActionCount.done _ _

theorem levelledNodeLane_actionCount (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order selection : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (nodes : List (LevelledNode C)) (node : LevelledNode C) (inputs : List (List Bool))
    (prior : List (LevelledStage p.grid)) :
    ActionCount (phaseTrialCap p.J p.v)
      (levelledNodeLane p C order selection key nodes node inputs prior) := by
  unfold levelledNodeLane
  by_cases h0 : node.1 = 0
  · erw [ite_eq_left h0]
    exact evalInitialLane_actionCount _ _ _ _ _ _ _ (dictionaryCard_pos p.grid)
  · erw [ite_eq_right h0]
    by_cases hL : node.1 - 1 < L
    · erw [dite_eq_left hL]
      exact evalGateLane_actionCount _ _ _ _ _ _ _ _ (dictionaryList_length p.grid).le
    · erw [dite_eq_right hL]
      exact ActionCount.done _ _

private theorem stages_and_delivery_actionCount {I K M : Type} {grid : Grid}
    (nodes : List I) (lanes : List K) (selections : List M) (cap : ℕ)
    (slotFor : List (LevelledStage grid) → I → K → P2.Program b width n (Lane grid))
    (select : List (LevelledStage grid) → M → P2.Program b width n (Lane grid))
    (hslot : ∀ prior u j, ActionCount cap (slotFor prior u j))
    (hselect : ∀ prior i, ActionCount 0 (select prior i)) :
    ActionCount (nodes.length * (lanes.length * cap))
      (do
        let stages ← nodes.foldlM (fun prior u => do
          let out ← P2.Program.recordOutcomes (lanes.mapM (slotFor prior u))
          pure (prior ++ [⟨out.1, out.2⟩])) []
        let delivered ← selections.mapM (select stages)
        pure (stages, delivered)) := by
  apply ActionCount.bind (budget := 0)
  · apply actionCount_foldlM
    intro prior u _
    apply ActionCount.bind (budget := 0)
    · exact (actionCount_mapM lanes _ cap (fun j _ => hslot prior u j)).recordOutcomes
    · intro _
      exact ActionCount.done _ 0
  · intro stages
    apply ActionCount.bind (budget := 0)
    · simpa only [Nat.mul_zero] using
        actionCount_mapM selections (select stages) 0 (fun i _ => hselect stages i)
    · intro _
      exact ActionCount.done _ 0

/-- Each node lane costs one phase cap. Delivery uses only ordinary fair-bit operations. -/
theorem levelledEvaluation_actionCount (p : Params) (C : BooleanCircuit) {L width : ℕ}
    (order : ℕ) (key : LevelledKeyData L p.dictionaryList.length (QWord width))
    (inputs : List (List Bool)) :
    ActionCount ((levelledNodes C L).length * p.nuIn (levelledNodes C L).length * phaseTrialCap p.J p.v)
      (levelledEvaluation p C order key inputs).program := by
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
  have hslot prior u j : ActionCount (phaseTrialCap p.J p.v) (slotFor prior u j) :=
    (levelledNodeLane_actionCount p C order _ key nodes (nodes.get u) inputs prior).rewire _
  have hselect prior i : ActionCount 0 (select prior i) :=
    (actionCount_fairWord _).bind (fun _ => ActionCount.done _ 0)
  simpa only [levelledEvaluation, Nat.mul_assoc, List.length_finRange, slotFor, select, qubits,
    stageQubits, outputQubits, indexBits, slotWidth, selection, count, nodes] using
    stages_and_delivery_actionCount (List.finRange nodes.length) (List.finRange count)
      (List.finRange p.nu) _ slotFor select hslot hselect

end LevelledHE.Lib.GLevelled
end
