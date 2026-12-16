module

public import LevelledHE.Lib.GRead.LanePlacement
public import LevelledHE.Lib.GLevelled.ProgramFacts
public import LevelledHE.Lib.GClosed.FairWord
public import CslibFrontier.Probability.Product

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib.Probability Cslib.Quantum
open P2 (Density QWord OutsideWires)
open Lib.GRead Lib.GInfra

variable {b width n m t : ℕ} {α β γ : Type}

theorem program_rewire_map (p : P2.Program b width n α) (f : α → β)
    (wires : Fin n ↪ Fin m) :
    (f <$> p).rewire wires = f <$> p.rewire wires := by
  change (p.bind fun a => .done (f a)).rewire wires = (p.rewire wires).bind _
  rw [program_rewire_bind]
  rfl

theorem program_rewire_recordOutcomes (p : P2.Program b width n α)
    (wires : Fin n ↪ Fin m) :
    p.recordOutcomes.rewire wires = (p.rewire wires).recordOutcomes := by
  induction p with
  | done => rfl
  | gate g valid p ih =>
    cases g with
    | h | t => simp only [P2.Program.recordOutcomes, P2.Program.rewire, ih]
    | cnot =>
      obtain ⟨_, _, _⟩ := valid
      simp only [P2.Program.recordOutcomes, P2.Program.rewire, ih]
  | measure _ _ ih | primitive _ _ _ ih =>
    simp only [P2.Program.recordOutcomes, P2.Program.rewire, program_rewire_map, ih]

theorem program_rewire_mapM (xs : List γ) (f : γ → P2.Program b width n α)
    (wires : Fin n ↪ Fin m) :
    (xs.mapM f).rewire wires = xs.mapM (fun x => (f x).rewire wires) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    change ((f x).bind fun a => List.cons a <$> xs.mapM f).rewire wires =
      ((f x).rewire wires).bind (fun a => List.cons a <$> xs.mapM (fun x => (f x).rewire wires))
    simp only [program_rewire_bind, program_rewire_map, ih]

theorem program_rewire_foldlM (xs : List γ) (f : α → γ → P2.Program b width n α)
    (wires : Fin n ↪ Fin m) (a : α) :
    (xs.foldlM f a).rewire wires = xs.foldlM (fun a x => (f a x).rewire wires) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    change ((f a x).bind fun a' => xs.foldlM f a').rewire wires =
      ((f a x).rewire wires).bind (fun a' => xs.foldlM (fun a x => (f a x).rewire wires) a')
    simp only [program_rewire_bind, ih]

private noncomputable def otherWiresEquiv (left : Fin n ↪ Fin t) (right : Fin m ↪ Fin t)
    (disjoint : ∀ i j, left i ≠ right j)
    (cover : ∀ x : Fin t, (∃ i, left i = x) ∨ ∃ j, right j = x) :
    Fin m ≃ {x : Fin t // ¬∃ i, left i = x} :=
  Equiv.ofBijective (fun j => ⟨right j, fun ⟨i, h⟩ => disjoint i j h⟩)
    ⟨fun _ _ h => right.injective (congrArg Subtype.val h), fun x => by
      rcases cover x.val with h | ⟨j, hj⟩
      · exact False.elim (x.property h)
      · exact ⟨j, Subtype.ext hj⟩⟩

private noncomputable def outsideEquiv (left : Fin n ↪ Fin t) (right : Fin m ↪ Fin t)
    (disjoint : ∀ i j, left i ≠ right j)
    (cover : ∀ x : Fin t, (∃ i, left i = x) ∨ ∃ j, right j = x) :
    OutsideWires left ≃ QWord m where
  toFun w := w ∘ otherWiresEquiv left right disjoint cover
  invFun w := w ∘ (otherWiresEquiv left right disjoint cover).symm
  left_inv w := by funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv w := by funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]

private theorem density_reindex_swap_disjoint (left : Fin n ↪ Fin t) (right : Fin m ↪ Fin t)
    (disjoint : ∀ i j, left i ≠ right j)
    (cover : ∀ x : Fin t, (∃ i, left i = x) ∨ ∃ j, right j = x)
    (ρ : Density (QWord n)) :
    ((ρ.tensor (Density.basis (fun _ => false) : Density (OutsideWires left))).reindex
      (splitEquiv left)) =
    (((Density.basis (fun _ : Fin m => false)).tensor
      (ρ.reindex (outsideEquiv right left (fun j i h => disjoint i j h.symm)
        (fun x => (cover x).symm)))).reindex (splitEquiv right)) := by
  classical
  let el := outsideEquiv left right disjoint cover
  let er := outsideEquiv right left (fun j i h => disjoint i j h.symm) (fun x => (cover x).symm)
  have hleft (word : QWord t) : el (splitEquiv left word).2 = (splitEquiv right word).1 := by
    funext j
    rfl
  have hright (word : QWord t) : er (splitEquiv right word).2 = (splitEquiv left word).1 := by
    funext i
    rfl
  have hz : (el.symm (fun _ => false) : OutsideWires left) = fun _ => false := rfl
  rw [← hz, ← Sanity.P2.Quantum.reindex_basis]
  apply Subtype.ext
  ext x y
  change ρ.val (splitEquiv left x).1 (splitEquiv left y).1 *
      (Density.basis (fun _ : Fin m => false)).val (el (splitEquiv left x).2) (el (splitEquiv left y).2) =
    (Density.basis (fun _ : Fin m => false)).val (splitEquiv right x).1 (splitEquiv right y).1 *
      ρ.val (er (splitEquiv right x).2) (er (splitEquiv right y).2)
  rw [hleft, hleft, hright, hright, mul_comm]

/-- A freshly allocated program's output law, with both records and the final density dropped. -/
noncomputable def freshProgramOutputs (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (program : P2.Program b width n α) : PMF α :=
  (Program.runJointFrom ideal schedule program (Density.basis (fun _ => false)) [] []).map
    (fun (_, _, out, _) => out)

/-- The second program starts on its own fresh wires. Its output depends on the first
program's output only through the continuation. -/
theorem freshProgramOutputs_disjoint (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (left : Fin n ↪ Fin t) (right : Fin m ↪ Fin t)
    (disjoint : ∀ i j, left i ≠ right j)
    (cover : ∀ x : Fin t, (∃ i, left i = x) ∨ ∃ j, right j = x)
    (first : P2.Program b width n α) (next : α → P2.Program b width m β) :
    freshProgramOutputs ideal schedule ((first.rewire left).bind (fun a => (next a).rewire right)) =
      (freshProgramOutputs ideal schedule first).bind (fun a =>
        freshProgramOutputs ideal schedule (next a)) := by
  unfold freshProgramOutputs
  rw [runJointFrom_bind, ← density_basis_split left (fun _ => false), runJointFrom_rewire,
    PMF.bind_map, PMF.map_bind, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext result
  obtain ⟨history, record, a, post⟩ := result
  have hswap := density_reindex_swap_disjoint left right disjoint cover post
  change PMF.map _ (Program.runJointFrom ideal schedule ((next a).rewire right)
    ((post.tensor (Density.basis (fun _ => false))).reindex (splitEquiv left))
    history record) = _
  rw [hswap, runJointFrom_rewire, PMF.map_comp]
  have hprefix := runJointFrom_prefix ideal schedule (next a) (Density.basis (fun _ => false))
    [] [] history record
  simp only [List.append_nil] at hprefix
  rw [hprefix, PMF.map_comp]
  rfl

theorem freshProgramOutputs_map (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (f : α → β) (program : P2.Program b width n α) :
    freshProgramOutputs ideal schedule (f <$> program) =
      (freshProgramOutputs ideal schedule program).map f := by
  unfold freshProgramOutputs
  rw [runJointFrom_map, PMF.map_comp, PMF.map_comp]
  rfl

theorem freshProgramOutputs_fairWord (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (wires : Fin m ↪ Fin n) :
    freshProgramOutputs ideal schedule (P2.fairWord wires) = PMF.uniformOfFintype (QWord m) := by
  rw [freshProgramOutputs, Lib.GClosed.runJointFrom_fairWord ideal schedule _ wires.injective
    _ (fun _ => rfl), PMF.map_comp]
  exact PMF.map_id _


theorem freshProgramOutputs_rewire (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (program : P2.Program b width n α) (wires : Fin n ↪ Fin t) :
    freshProgramOutputs ideal schedule (program.rewire wires) =
      freshProgramOutputs ideal schedule program := by
  unfold freshProgramOutputs
  rw [← density_basis_split wires (fun _ => false), runJointFrom_rewire, PMF.map_comp]
  rfl

theorem program_recordOutcomes_snd (program : P2.Program b width n α) :
    Prod.snd <$> program.recordOutcomes = program := by
  induction program with
  | done => rfl
  | gate g valid next ih =>
    change P2.Program.gate g valid (Prod.snd <$> next.recordOutcomes) = _
    rw [ih]
  | measure i next ih =>
    change P2.Program.measure i (fun bit => Prod.snd <$>
      ((fun r : List Bool × α => (bit :: r.1, r.2)) <$> (next bit).recordOutcomes)) = _
    congr 1
    funext bit
    rw [← comp_map]
    exact ih bit
  | primitive code wires next ih =>
    change P2.Program.primitive code wires (fun bits => Prod.snd <$>
      ((fun r : List Bool × α => (List.ofFn bits ++ r.1, r.2)) <$> (next bits).recordOutcomes)) = _
    congr 1
    funext bits
    rw [← comp_map]
    exact ih bits

private def remainingBlockWires (count size : ℕ) :
    Fin (count * size) ↪ Fin ((count + 1) * size) :=
  (Fin.natAddEmb size).trans (finCongr (by rw [Nat.succ_mul, Nat.add_comm])).toEmbedding

private theorem blockWires_succ (j : Fin m) :
    P2.blockWires (size := n) j.succ = (P2.blockWires j).trans (remainingBlockWires m n) := by
  apply Function.Embedding.ext
  intro k
  apply Fin.ext
  change (finProdFinEquiv (j.succ, k)).val = n + (finProdFinEquiv (j, k)).val
  simp only [finProdFinEquiv_apply_val, Fin.val_succ, Nat.mul_succ]
  omega

private theorem freshProgramOutputs_consBlock (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (first : P2.Program b width n α)
    (next : α → P2.Program b width (m * n) β) :
    freshProgramOutputs ideal schedule ((first.rewire (P2.blockWires (0 : Fin (m + 1)))).bind
      (fun a => (next a).rewire (remainingBlockWires m n))) =
        (freshProgramOutputs ideal schedule first).bind (fun a =>
          freshProgramOutputs ideal schedule (next a)) := by
  let hcast : n + m * n = (m + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]
  let cast := (finCongr hcast).toEmbedding
  let left := (Fin.castAddEmb (m * n)).trans cast
  let right := remainingBlockWires m n
  have hleft : (P2.blockWires (size := n) (0 : Fin (m + 1))) = left := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    change (finProdFinEquiv ((0 : Fin (m + 1)), j)).val = j.val
    simp only [finProdFinEquiv_apply_val, Fin.val_zero, mul_zero, add_zero]
  have hdisj (i : Fin n) (j : Fin (m * n)) : left i ≠ right j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = n + j.val at he
    omega
  have hcover (i : Fin ((m + 1) * n)) : (∃ j, left j = i) ∨ ∃ j, right j = i := by
    obtain ⟨j, rfl⟩ := (finCongr hcast).surjective i
    cases j using Fin.addCases with
    | left j => exact Or.inl ⟨j, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  rw [hleft]
  exact freshProgramOutputs_disjoint ideal schedule left right hdisj hcover first next

/-- Running one procedure in each fresh block gives the product of the standalone output
laws, in the same order as the block allocation. -/
theorem freshProgramOutputs_blocks (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) [Finite α]
    (count : ℕ) (program : Fin count → P2.Program b width n α) :
    freshProgramOutputs ideal schedule
        ((List.finRange count).mapM (fun j => (program j).rewire (P2.blockWires j))) =
      (PMF.pi (fun j => freshProgramOutputs ideal schedule (program j))).map List.ofFn := by
  induction count with
  | zero =>
    have hempty : (PMF.pi (fun j : Fin 0 => freshProgramOutputs ideal schedule (program j))) =
        PMF.pure Fin.elim0 := by
      ext tuple
      simp [PMF.pi_apply, PMF.pure_apply, Subsingleton.elim tuple Fin.elim0]
    rw [hempty, PMF.pure_map]
    change (Program.runJointFrom ideal schedule (.done ([] : List α))
      (Density.basis (fun _ : Fin (0 * n) => false)) [] []).map _ = PMF.pure []
    rw [Program.runJointFrom, PMF.pure_map]
  | succ count ih =>
    rw [List.finRange_succ, List.mapM_cons, List.mapM_map]
    let tail := (List.finRange count).mapM
      (fun j => (program j.succ).rewire (P2.blockWires j))
    have htail : tail.rewire (remainingBlockWires count n) = (List.finRange count).mapM
        ((fun j => (program j).rewire (P2.blockWires j)) ∘ Fin.succ) := by
      simp only [tail, program_rewire_mapM, program_rewire_trans, ← blockWires_succ]
      rfl
    change freshProgramOutputs ideal schedule (((program 0).rewire (P2.blockWires 0)).bind
      (fun a => List.cons a <$> (List.finRange count).mapM
        ((fun j => (program j).rewire (P2.blockWires j)) ∘ Fin.succ))) = _
    rw [← htail]
    simp only [← program_rewire_map]
    rw [freshProgramOutputs_consBlock, PMF.pi_fin_succ_dep,
      PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext a
    have h := ih (fun j => program j.succ)
    change freshProgramOutputs ideal schedule tail = _ at h
    rw [freshProgramOutputs_map, h, PMF.map_comp, PMF.map_comp]
    congr 1
    funext tuple
    simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]


/-- The first part of a block array has the same product law with extra unused blocks. -/
theorem freshProgramOutputs_blocks_prefix (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) [Finite α]
    {count capacity : ℕ} (hfit : count ≤ capacity) (program : Fin count → P2.Program b width n α) :
    freshProgramOutputs ideal schedule
        ((List.finRange count).mapM (fun j => (program j).rewire (P2.blockWires (Fin.castLE hfit j)))) =
      (PMF.pi (fun j => freshProgramOutputs ideal schedule (program j))).map List.ofFn := by
  let pad := Fin.castLEEmb (Nat.mul_le_mul_right n hfit)
  have hblock (j : Fin count) :
      P2.blockWires (size := n) (Fin.castLE hfit j) = (P2.blockWires j).trans pad := by
    apply Function.Embedding.ext
    intro k
    apply Fin.ext
    rfl
  simp only [hblock, ← program_rewire_trans, ← program_rewire_mapM, freshProgramOutputs_rewire,
    freshProgramOutputs_blocks]

/-- Each step of a dependent fold runs in one fresh block, with input from the preceding
steps and the standalone law of that step. -/
theorem freshProgramOutputs_foldBlocks (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (count : ℕ)
    (step : α → Fin count → P2.Program b width n α) (a : α) :
    freshProgramOutputs ideal schedule
        ((List.finRange count).foldlM (fun a j => (step a j).rewire (P2.blockWires j)) a) =
      (List.finRange count).foldlM (fun a j => freshProgramOutputs ideal schedule (step a j)) a := by
  induction count generalizing a with
  | zero =>
    change (Program.runJointFrom ideal schedule (.done a)
      (Density.basis (fun _ : Fin (0 * n) => false)) [] []).map _ = PMF.pure a
    rw [Program.runJointFrom, PMF.pure_map]
  | succ count ih =>
    simp only [List.finRange_succ, List.foldlM_cons, List.foldlM_map]
    let tail (a : α) := (List.finRange count).foldlM
      (fun a j => (step a j.succ).rewire (P2.blockWires j)) a
    have htail (a : α) : (tail a).rewire (remainingBlockWires count n) = (List.finRange count).foldlM
        (fun a j => (step a j.succ).rewire (P2.blockWires j.succ)) a := by
      simp only [tail, program_rewire_foldlM, program_rewire_trans, ← blockWires_succ]
    change freshProgramOutputs ideal schedule
        (((step a 0).rewire (P2.blockWires 0)).bind (fun a' => (List.finRange count).foldlM
          (fun a j => (step a j.succ).rewire (P2.blockWires j.succ)) a')) = _
    simp only [← htail]
    rw [freshProgramOutputs_consBlock]
    apply congrArg (PMF.bind _)
    funext a'
    exact ih (fun a j => step a j.succ) a'


end LevelledHE.Lib.GLevelled
end
