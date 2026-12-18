module

public import LevelledHE.Statements.lem_se_one_slot
public import LevelledHE.Lib.SEPairs.SlotPhase
public import LevelledHE.Lib.SEPairs.SlotRounding

@[expose] public section

namespace LevelledHE

open Lib.SEPairs

theorem lem_se_one_slot : Statements.lem_se_one_slot := by
  intro lam tests π key hk N J Ns K
  have hround := slot_rounding hk (se_degree_half lam)
  refine ⟨hround, ?_, ?_, constant_slot_plaintext hk⟩
  · intro c₁ c₂ b₁ b₂ E coins _ hc₁ hc₂ hr
    obtain ⟨m, hm, hphase⟩ := hround (.nand c₁ c₂) coins
    exact nand_slot_phase lam tests hk hc₁ hc₂ hr m hm hphase
  · intro c b E coins _ hc hr
    obtain ⟨m, hm, hphase⟩ := hround (.id c) coins
    exact id_slot_phase lam tests hk hc hr m hm hphase

end LevelledHE

end
