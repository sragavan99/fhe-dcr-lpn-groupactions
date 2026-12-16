module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Lanes.KeyEncryption
public import LevelledHE.Sanity.Chain
public import LevelledHE.Lib.Lanes.LaneBounds
public import CslibFrontier.Foundations.Data.List.GetD

/-! Supported output lengths and residue bounds for the closed evaluator. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

open Cslib Cslib.Circuits Cslib.Probability Lib.Lanes

/-- Every closed lane, even on an incorrect history, returns a representative below the square
of the modulus. -/
theorem closedLane_lt (S : LevelledSetup) (lam : ℕ) (key : TransitionKey (S.tp lam))
    (hk : key.IsClosed) (ty : NodeType) (operands : List (List ℕ)) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (DrawComp.run (S.closedLane lam key.pub ty operands))).support) :
    c < key.pub.N ^ 2 := by
  rw [Sanity.Samplers.support_run] at hc
  simp only [LevelledSetup.closedLane, LevelledSetup.closedLaneWithSelections, laneRun,
    OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
  obtain ⟨sel, _, inputs, _, coins, _, rfl⟩ := hc
  let C := S.closedLaneCircuit lam key.pub.N ty sel
  let keys := fun (_ : ℕ) => key.pub
  have hpos := modulus_pos hk.1.modulus
  let _ : NeZero (key.pub.N' ^ 2) := ⟨pow_ne_zero _ (hk.2 ▸ hpos.ne')⟩
  have hrep : ∀ h : ℕ, ∀ c ∈ runSlots keys C inputs coins (h + 1), c < key.pub.N ^ 2 := by
    intro h c hc
    rw [runSlots] at hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [List.getElem_mapIdx]
    rw [← hk.2]
    exact ZMod.val_lt _
  obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (gamma_pos S.alpha S.theta S.delta' lam).ne'
  change (S.prm lam).Gamma = h + 1 at hh
  change (runSlots keys C inputs coins (S.prm lam).Gamma).getD 0 0 < _
  rw [hh]
  by_cases hi : 0 < (runSlots keys C inputs coins (h + 1)).length
  · exact hrep h _ (List.getD_mem _ hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact pow_pos hpos _

/-- Every supported result of a closed gate contains the specified number of residues. -/
theorem closedGateBundle_support (S : LevelledSetup) (lam : ℕ) (key : TransitionKey (S.tp lam))
    (hk : key.IsClosed) (ty : NodeType) (operands : List (List ℕ)) (n : ℕ) {B : List ℕ}
    (hB : B ∈ (ProbComp.eval (DrawComp.run (S.closedGateBundle lam key.pub ty operands n))).support) :
    B.length = n ∧ ∀ c ∈ B, c < key.pub.N ^ 2 := by
  rw [Sanity.Samplers.support_run, LevelledSetup.closedGateBundle] at hB
  have hrel := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hB
  refine ⟨hrel.length_eq.symm.trans List.length_range, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < (List.range n).length := hrel.length_eq.symm ▸ hi
  have h := Sanity.Chain.forall₂_getElem hrel i hi' hi
  rw [← Sanity.Samplers.support_run] at h
  exact closedLane_lt S lam key hk ty operands h

private theorem supported_bind_property {α β : Type} {p : DrawComp α} {f : α → DrawComp β}
    {b : β} {P : Prop} (hb : b ∈ (ProbComp.eval (DrawComp.run (p >>= f))).support)
    (hf : ∀ a, b ∈ (ProbComp.eval (DrawComp.run (f a))).support → P) : P := by
  simp only [eval_run_eq_evalWith, OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨a, _, ha⟩ := hb
  rw [← eval_run_eq_evalWith] at ha
  exact hf a ha

/-- The closed evaluator always produces a full bundle of representatives, on any inputs. -/
theorem closedEvalBundles_support (S : LevelledSetup) (lam : ℕ)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed) {ℓ : ℕ} (C : NandCircuit ℓ 1)
    (inputs : Fin ℓ → List ℕ) {B : List ℕ}
    (hB : B ∈ (ProbComp.eval (DrawComp.run (S.closedEvalBundles lam key.pub C inputs))).support) :
    B.length = (S.prm lam).nu ∧ ∀ c ∈ B, c < key.pub.N ^ 2 := by
  unfold LevelledSetup.closedEvalBundles at hB
  exact supported_bind_property hB (fun _ => closedGateBundle_support S lam key hk .ident _ (S.prm lam).nu)

end LevelledHE.Lib.Closed

end
