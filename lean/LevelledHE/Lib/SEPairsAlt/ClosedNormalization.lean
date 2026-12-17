module

public import LevelledHE.Defs.SE.Closed
import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.SEClosed.Codecs

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

/-- A parsed evaluation key supplies a valid modulus and exactly the prescribed
number of fixed-width pairs. -/
theorem readClosedEvaluationKey_normalized {lam : ℕ} (_ht : SE.SetupTests lam)
    {evk : List Bool} {d : SE.TransitionData}
    (hread : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams
      (SE.params lam).J evk = some d) :
    SE.IsKeyModulus (SE.params lam).toTransitionParams d.N ∧
      d.monomials.length = (SE.params lam).J ∧
      ∀ c ∈ d.monomials, c.1 < 2 ^ (4 * (SE.params lam).t) ∧
        c.2 < 2 ^ (4 * (SE.params lam).t) := by
  let p := SE.params lam
  let π := p.toTransitionParams
  dsimp only [SE.readClosedEvaluationKey] at hread
  split at hread
  · cases hkey : SE.readPublicKey π (evk.take (1 + 12 * π.t)) with
    | none =>
      change (SE.readPublicKey π (evk.take (1 + 12 * π.t)) >>= _) = some d at hread
      rw [hkey] at hread
      cases hread
    | some key =>
      change (SE.readPublicKey π (evk.take (1 + 12 * π.t)) >>= _) = some d at hread
      rw [hkey] at hread
      cases hread
      refine ⟨SECircuit.readPublicKey_modulus hkey, ?_, ?_⟩
      · simp only [SE.readPairArray, List.length_map, List.length_range]
      · intro c hc
        rw [SE.readPairArray] at hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        unfold SE.pairOfWord
        constructor <;> exact (Nat.ofBits_lt_two_pow _).trans_le
          (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  · cases hread

/-- The accepted lane counts and the singleton fallback are powers of two.
Every retained lane and the replacement pair are in range. -/
theorem closedInputBundle_normalized {lam : ℕ} (ht : SE.SetupTests lam)
    {N : ℕ} (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N) (w : List Bool) :
    (∃ k, (SE.closedInputBundle (SE.params lam).t (SE.params lam).nu N w).length = 2 ^ k) ∧
      ∀ c ∈ SE.closedInputBundle (SE.params lam).t (SE.params lam).nu N w, SE.PairInRange N c := by
  let p := SE.params lam
  have hN1 : 1 < N := calc
    1 < 2 ^ (2 * p.t - 2) :=
      one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by have := ht.t_ge; change 64 ≤ p.t at this; omega)
    _ ≤ N := hN.2.1
  have hN2 : 1 < N ^ 2 := one_lt_pow₀ hN1 (by decide)
  have hfallback : SE.PairInRange N (1, 1) := ⟨hN2, hN2⟩
  change (∃ k, (SE.closedInputBundle p.t p.nu N w).length = 2 ^ k) ∧
    ∀ c ∈ SE.closedInputBundle p.t p.nu N w, SE.PairInRange N c
  unfold SE.closedInputBundle
  cases hlanes : SE.readClosedLanes p.t p.nu w with
  | none =>
    exact ⟨⟨0, rfl⟩, fun c hc => (List.mem_singleton.mp hc).symm ▸ hfallback⟩
  | some lanes =>
    refine ⟨?_, ?_⟩
    · rw [List.length_map]
      rcases SEClosed.readClosedLanes_length hlanes with h | h
      · exact ⟨0, h⟩
      · exact ⟨_, h⟩
    · intro c hc
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      split
      · rename_i hd
        exact hd.1
      · exact hfallback

end LevelledHE.Lib.SEPairsAlt

end
