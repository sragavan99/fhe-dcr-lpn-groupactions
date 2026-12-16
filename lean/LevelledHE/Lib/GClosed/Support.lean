module

public import LevelledHE.Lib.GClosed.Partition
public import LevelledHE.Lib.GClosed.Costs
public import LevelledHE.Lib.GTransition.Fresh
public import LevelledHE.Lib.GTransition.Supports

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GLevelled Lib.GRead Lib.GInfra Lib.GTransition Cslib.Probability Cslib.Quantum
open P2 (BooleanCircuit Density QWord)

private theorem supportedCalls_recordOutcomes {b n : ℕ} {α : Type} (D : GroupAction b)
    (prog : P2.Program b D.pointBits n α) (ρ : Density (QWord n))
    (h : prog.SupportedCalls D.toGroupAction ρ) :
    prog.recordOutcomes.SupportedCalls D.toGroupAction ρ := by
  induction prog generalizing ρ with
  | done => trivial
  | gate _ _ next ih => exact ih _ h
  | measure _ next ih =>
    intro result hr
    exact supportedCalls_bind D (ih result.1 result.2 (h result hr)) (fun _ _ => trivial)
  | primitive _ _ next ih =>
    exact ⟨h.1, fun result hr =>
      supportedCalls_bind D (ih result.1 result.2 (h.2 result hr)) (fun _ _ => trivial)⟩

private theorem supportedCalls_rewire_of_fresh {b n m : ℕ} {α : Type} (D : GroupAction b)
    (prog : P2.Program b D.pointBits n α) (wires : Fin n ↪ Fin m) (ρ : Density (QWord m))
    (hfresh : FreshOn wires ρ)
    (h : prog.SupportedCalls D.toGroupAction (Density.basis (fun _ => false))) :
    (prog.rewire wires).SupportedCalls D.toGroupAction ρ := by
  obtain ⟨σ, rfl⟩ := hfresh.split_zero
  exact (supportedCalls_rewire D.toGroupAction prog wires _ σ).mpr h

private theorem supportedCalls_mapM_disjoint {b n m : ℕ} {α I : Type} (D : GroupAction b)
    (slots : List I) (wires : I → Fin n ↪ Fin m) (step : I → P2.Program b D.pointBits n α)
    (hdisj : slots.Pairwise (fun i j => ∀ x y, wires i x ≠ wires j y))
    (hstep : ∀ i, Program.OnlyAction (step i) ∧
      (step i).SupportedCalls D.toGroupAction (Density.basis (fun _ => false)))
    (ρ : Density (QWord m)) (hfresh : ∀ i ∈ slots, FreshOn (wires i) ρ) :
    (slots.mapM (fun i => (step i).rewire (wires i))).SupportedCalls D.toGroupAction ρ := by
  induction slots generalizing ρ with
  | nil => trivial
  | cons i slots ih =>
    rw [List.mapM_cons]
    have hf := hfresh i (List.mem_cons_self ..)
    apply supportedCalls_bind_of_run D ((step i).rewire (wires i)) _ ρ
      (supportedCalls_rewire_of_fresh D _ _ _ hf (hstep i).2)
      (onlyAction_rewire _ _ (hstep i).1) [] []
    intro out hout
    apply supportedCalls_bind D (next := fun tail => .done (out.2.2.1 :: tail)) _ (fun _ _ => trivial)
    apply ih (List.pairwise_cons.mp hdisj).2
    intro j hj
    exact FreshOn.rewire_support D.coherentGate .exact (step i) (wires i) (wires j)
      ((List.pairwise_cons.mp hdisj).1 j hj) ρ hf (hfresh j (List.mem_cons_of_mem _ hj)) [] []
      out hout

private theorem supportedCalls_foldlM_disjoint {b n m : ℕ} {α I : Type} (D : GroupAction b)
    (slots : List I) (wires : I → Fin n ↪ Fin m) (step : α → I → P2.Program b D.pointBits n α)
    (hdisj : slots.Pairwise (fun i j => ∀ x y, wires i x ≠ wires j y))
    (hstep : ∀ prior i, Program.OnlyAction (step prior i) ∧
      (step prior i).SupportedCalls D.toGroupAction (Density.basis (fun _ => false)))
    (prior : α) (ρ : Density (QWord m)) (hfresh : ∀ i ∈ slots, FreshOn (wires i) ρ) :
    (slots.foldlM (fun prior i => (step prior i).rewire (wires i)) prior).SupportedCalls D.toGroupAction ρ := by
  induction slots generalizing ρ prior with
  | nil => trivial
  | cons i slots ih =>
    rw [List.foldlM_cons]
    have hf := hfresh i (List.mem_cons_self ..)
    apply supportedCalls_bind_of_run D ((step prior i).rewire (wires i)) _ ρ
      (supportedCalls_rewire_of_fresh D _ _ _ hf (hstep prior i).2)
      (onlyAction_rewire _ _ (hstep prior i).1) [] []
    intro out hout
    apply ih (List.pairwise_cons.mp hdisj).2
    intro j hj
    exact FreshOn.rewire_support D.coherentGate .exact (step prior i) (wires i) (wires j)
      ((List.pairwise_cons.mp hdisj).1 j hj) ρ hf (hfresh j (List.mem_cons_of_mem _ hj)) [] []
      out hout

private theorem blockWires_ne {n m : ℕ} {i j : Fin n} (h : i ≠ j) (x y : Fin m) :
    P2.blockWires i x ≠ P2.blockWires j y :=
  fun hxy => h (congrArg Prod.fst (finProdFinEquiv.injective hxy))

theorem closedLocalBundle_supported {p : Params} (D : GroupAction p.b)
    (key : ClosedEvalKey p.dictionaryList.length D.pointBits) (input : ℕ → ClosedCiphertext p.grid D.pointBits)
    (gates : List ClosedGate) (prior : List (ClosedStage p.grid)) (u : Fin gates.length)
    (h : (closedGateLane p D.order D.pointBits key input gates prior (gates.get u)).SupportedCalls
      D.toGroupAction (Density.basis (fun _ => false))) :
    (closedLocalBundle p D.order D.pointBits key input gates prior u).SupportedCalls
      D.toGroupAction (Density.basis (fun _ => false)) := by
  unfold closedLocalBundle
  apply supportedCalls_mapM_disjoint
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij x y
    apply blockWires_ne
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castLE, List.getElem_finRange, Fin.val_cast] at hv
    omega
  · exact fun _ => ⟨(closedGateLane_actionCount _ _ _ _ _ _ _ _).1, h⟩
  · intro i _
    apply freshOn_basis_zero

theorem closedStages_supported {p : Params} (D : GroupAction p.b) (C : BooleanCircuit)
    (key : ClosedEvalKey p.dictionaryList.length D.pointBits) (ciphertexts : List (List Bool))
    (h : let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
         let gates := closedGates C fun i => (input i.val).isFresh
         ∀ prior (u : Fin gates.length),
           (closedGateLane p D.order D.pointBits key input gates prior (gates.get u)).SupportedCalls
             D.toGroupAction (Density.basis (fun _ => false))) :
    (closedStages p D.order D.pointBits C key ciphertexts).program.SupportedCalls
      D.toGroupAction (closedStages p D.order D.pointBits C key ciphertexts).initialState := by
  let input := fun i : ℕ => closedEvalInput p key (ciphertexts[i]?.getD [])
  let gates := closedGates C fun i => (input i.val).isFresh
  let step (prior : List (ClosedStage p.grid)) (u : Fin gates.length) :=
    (fun stage => prior ++ [stage]) <$> closedLocalStage p D.order D.pointBits key input gates prior u
  unfold P2.Procedure.initialState
  rw [closedStages_eq_rewire]
  let program := (List.finRange gates.length).foldlM
    (fun prior u => (step prior u).rewire (closedStageRegister p D.pointBits gates.length u)) []
  let outer := closedStagesRegisterCast p D.pointBits gates.length
  change (program.rewire outer).SupportedCalls D.toGroupAction (Density.basis (fun _ => false))
  apply supportedCalls_rewire_of_fresh D _ _ _ (freshOn_basis_zero outer)
  unfold program
  apply supportedCalls_foldlM_disjoint
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij x y
    apply blockWires_ne
    intro he
    have hv := congrArg Fin.val he
    simp only [List.getElem_finRange, Fin.val_cast] at hv
    omega
  · intro prior u
    have hcount : ActionCount (closedLaneCount p u * phaseTrialCap p.J p.v)
        (closedLocalBundle p D.order D.pointBits key input gates prior u) := by
      unfold closedLocalBundle
      simpa only [List.length_finRange] using actionCount_mapM (List.finRange (closedLaneCount p u)) _ _
        (fun i _ => (closedGateLane_actionCount p D.order D.pointBits key input gates prior
          (gates.get u)).rewire (P2.blockWires (Fin.castLE (closedLaneCount_le p u) i)))
    unfold step closedLocalStage
    refine ⟨((hcount.recordOutcomes.map _).map _).1, ?_⟩
    rw [← comp_map]
    change ((closedLocalBundle p D.order D.pointBits key input gates prior u).recordOutcomes.bind
      (fun out => .done (prior ++ [ClosedStage.mk out.1 out.2]))).SupportedCalls D.toGroupAction _
    exact supportedCalls_bind D
      (supportedCalls_recordOutcomes D _ _ (closedLocalBundle_supported D key input gates prior u (h prior u)))
      (fun _ _ => trivial)
  · intro i _
    apply freshOn_basis_zero

end LevelledHE.Lib.GClosed
end
