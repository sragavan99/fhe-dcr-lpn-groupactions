module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Decoder.Arithmetic

/-! The closed lane uses the same circuit generators on adjusted public powers. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

private theorem length_flatten_of_uniform_length {α : Type} (L : List (List α)) (n : ℕ)
    (hn : ∀ B ∈ L, B.length = n) : L.flatten.length = L.length * n := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, ih]
    · rw [hn A List.mem_cons_self, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · exact fun B hB => hn B (List.mem_cons_of_mem _ hB)

/-- Adjusted powers form a legal decoder list for every operand. -/
theorem closedDecodePowers_isDecList {t N : ℕ} (hN : IsModulus t N) (Q c : ℕ) :
    IsDecList t N (closedDecodePowers t N Q c) := by
  have hpos : 0 < N := (by decide : 0 < 2).trans_le (Lib.Decoder.modulus_ge_two hN)
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
  refine ⟨List.length_ofFn, ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ZMod.val_lt _

/-- The fixed selections determine a well-formed closed lane circuit with the prescribed
shape, gate bound, and Boolean function. -/
theorem closedLaneCircuit_spec (S : LevelledSetup) (hg : IsLaneCircuitGenerator S.nandGen S.identGen)
    (lam N : ℕ) (ht : 64 ≤ (S.tp lam).t) (hmod : IsModulus (S.tp lam).t N)
    (ty : NodeType) (selected : List (List ℕ))
    (hselected : selected.length = (match ty with | .nand => 2 | .ident => 1))
    (hlen : ∀ B ∈ selected, B.length = 33) :
    let π := S.tp lam
    let P := S.prm lam
    let C := S.closedLaneCircuit lam N ty selected
    let powers := selected.flatten.map (closedDecodePowers π.t N π.Q)
    C.levels = P.Gamma ∧ C.inputs = 4 * π.t ∧ C.size ≤ P.H ∧
      C.Computes (match ty with
        | .nand => laneNandFn π.t N powers
        | .ident => laneIdentFn π.t N powers) := by
  dsimp only
  let π := S.tp lam
  let powers := selected.flatten.map (closedDecodePowers π.t N π.Q)
  have hpowers : ∀ c ∈ powers, IsDecList π.t N c := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact closedDecodePowers_isDecList hmod π.Q a
  have hsize : powers.length = selected.length * 33 := by
    rw [List.length_map]
    exact length_flatten_of_uniform_length selected 33 hlen
  cases ty
  · have h : powers.length = 66 := by simp only [hsize, hselected]
    exact hg.nand_spec π.t N ht hmod powers h hpowers
  · have h : powers.length = 33 := by simp only [hsize, hselected]
    exact hg.ident_spec π.t N ht hmod powers h hpowers

end LevelledHE.Lib.Closed

end
