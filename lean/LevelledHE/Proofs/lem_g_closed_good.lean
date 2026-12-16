module

public import LevelledHE.Statements.lem_g_closed_good
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GClosed.Keys

@[expose] public section

namespace LevelledHE

open G LevelledHE.Lib.GClosed Filter

theorem lem_g_closed_good : Statements.lem_g_closed_good := by
  intro F
  obtain ⟨_, _, _, _, _, _, bound⟩ := lem_g_params
  filter_upwards [bound F] with lam h
  constructor
  · exact closedKeyGen_bad_le h.2.2
  · intro D key hkey
    exact ⟨closedEnc_good hkey, fun _ _ => closedDec_good hkey⟩

end LevelledHE
end
