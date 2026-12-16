module

public import LevelledHE.Statements.lem_one_slot
public import LevelledHE.Lib.Slots.SlotPhase
public import LevelledHE.Lib.Transition.SlotRounding
public import LevelledHE.Proofs.lem_bounded_lift
public import LevelledHE.Proofs.lem_paillier

/-! Proof of `lem:one-slot` using the rounded plaintext sum and the bounds on the lifted phases. -/

@[expose] public section

namespace LevelledHE

theorem lem_one_slot : Statements.lem_one_slot := by
  intro π hπ key hk
  have hround (gate : SlotGate) (coins : SlotCoins π) (hu : gate.OperandsUnits key.pub.N) :=
    Lib.Transition.slot_rounding lem_bounded_lift lem_paillier hπ hk gate coins hu
  refine ⟨hround, ?_, ?_, Lib.Transition.const_slot_encryptsBit lem_paillier hπ hk⟩
  · intro c₁ c₂ b₁ b₂ E coins _ hc₁ hc₂ hr
    obtain ⟨hu, herror⟩ := hround (.nand c₁ c₂) coins ⟨hc₁.1, hc₂.1⟩
    exact Lib.Slots.nand_slot_encryptsBit lem_bounded_lift lem_paillier hπ hk hc₁ hc₂ hr hu herror
  · intro c b E coins _ hc hr
    obtain ⟨hu, herror⟩ := hround (.id c) coins hc.1
    exact Lib.Slots.id_slot_encryptsBit lem_bounded_lift lem_paillier hπ hk hc hr hu herror

end LevelledHE

end
