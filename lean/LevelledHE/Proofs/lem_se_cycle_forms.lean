module

public import LevelledHE.Statements.lem_se_cycle_forms
public import LevelledHE.Lib.SECycle.ShiftCircuit
public import LevelledHE.Lib.SECycle.Advice

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability Lib.SECycle

/-- The `lem:se-cycle-forms` gate bound in its written proof uses two fixed-width
modular multiplications, one addition, and input and output wiring. -/
theorem se_keyCycle_shiftCircuit {P : SE.PrimeSampler} {lam : ℕ} (h : SE.KeyCycleDefined P lam)
    (A : Circuit Boolean.signature (SE.keyCycleViewWidth (SE.params lam).t (SE.params lam).J) 1) :
    ∃ A' : Circuit Boolean.signature (SE.keyCycleViewWidth (SE.params lam).t (SE.params lam).J) 1,
      A'.size ≤ A.size + SE.keyCycleShiftBudget (SE.params lam).t ∧
      ∀ word ∈ (SE.keyCycleGame P lam false).support ∪ (SE.keyCycleGame P lam true).support,
        SE.cycleCircuitTest A' word = SE.cycleCircuitTest A (SE.keyCycleShift (SE.params lam).t word) := by
  let p := SE.params lam
  let n := SE.keyCycleViewWidth p.t p.J
  have hwidth : 4 * p.t ≤ n := by simp only [n, SE.keyCycleViewWidth]; omega
  obtain ⟨C, hCsize, hC⟩ := exists_keyCycleShiftCircuit p.t n (by
    have ht : 64 ≤ p.t := h.1.t_ge
    omega) hwidth
  refine ⟨A.comp C, ?_, ?_⟩
  · rw [Circuit.size_comp, Nat.add_comm]
    exact Nat.add_le_add_left ((Nat.le_add_right _ 1).trans hCsize) A.size
  · intro word hw
    have hs (z : Bool) (hw : word ∈ (SE.keyCycleGame P lam z).support) :
        word.length = n ∧
        let N := natOfBits (word.take (4 * p.t))
        let B := natOfBits (word.drop (word.length - 4 * p.t))
        1 < N ∧ N < 2 ^ (4 * p.t) ∧ B < 2 ^ (4 * p.t) ∧ B < N ^ 2 := by
      have hlen := length_of_mem_keyCycleGameWith h.1 h.2 hw
      exact ⟨hlen, keyCycleGame_encoded_field_bounds h z hw⟩
    have ht := hw.elim (hs false) (hs true)
    obtain ⟨hlen, hN, hNw, hBw, hB⟩ := ht
    have hB' : natOfBits (word.drop (n - 4 * p.t)) < natOfBits (word.take (4 * p.t)) ^ 2 :=
      hlen ▸ hB
    have hBw' : natOfBits (word.drop (n - 4 * p.t)) < 2 ^ (4 * p.t) := hlen ▸ hBw
    unfold SE.cycleCircuitTest
    rw [Circuit.eval_comp, hC word hlen hN hNw hBw' hB']

theorem lem_se_cycle_forms : Statements.lem_se_cycle_forms := by
  refine ⟨?_, keyCycleShift_polyTime, keyCycleCpaSecurity_of_keyCycleAssumption⟩
  intro P lam ht
  refine ⟨fun hp => keyCycleGame_shift_laws P lam ⟨ht, hp⟩, keyCycleCpaAdvantage_le P lam, ?_⟩
  intro A
  by_cases hp : (SE.params lam).t ∈ P.lengths
  · obtain ⟨A', hsize, heval⟩ := se_keyCycle_shiftCircuit ⟨ht, hp⟩ A
    refine ⟨A', hsize, fun _ => heval, ?_⟩
    have hcongr : SE.keyCycleAdvantage P lam (SE.cycleCircuitTest A') =
        SE.keyCycleAdvantage P lam (SE.cycleCircuitTest A ∘ SE.keyCycleShift (SE.params lam).t) :=
      wordAdvantage_congr (fun word hw => congrArg ProbComp.eval (heval word hw))
    rw [hcongr]
    exact keyCycleCpaAdvantage_le P lam _
  · have hd := keyCycleGameWith_off_domain (P := P) (lam := lam)
      (π := (SE.params lam).toTransitionParams) (fun h => hp h.2)
    refine ⟨A, Nat.le_add_right _ _, fun h => (hp h).elim, ?_⟩
    simp only [SE.keyCycleCpaAdvantage, SE.wordAdvantage, SE.keyCycleCpaGame, hd,
      Cslib.Crypto.Game.advantage_self]
    exact zero_le

end LevelledHE

end
