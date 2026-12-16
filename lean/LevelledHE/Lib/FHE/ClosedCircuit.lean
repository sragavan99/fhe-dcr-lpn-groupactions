module

public import LevelledHE.Lib.Main.Translate

/-! The public Boolean circuits of the FHE wrapper use the two constant inputs of the
closed NAND circuit. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Circuits

/-- Use the existing NAND translation, supplying a constant wire for a folded output. -/
def closedCircuit {m : ℕ} (C : Circuit Boolean.signature m 1) : NandCircuit m 1 :=
  match Main.translate C with
  | .inl b => Circuit.wiring nandSignature (fun _ => Fin.natAdd m (if b then 1 else 0))
  | .inr D => D.mapInputs (Fin.castAdd 2)

theorem closedCircuit_eval {m : ℕ} (C : Circuit Boolean.signature m 1) (x : Fin m → Bool) :
    NandCircuit.eval (closedCircuit C) x 0 = C.eval Boolean.interpretation x 0 := by
  have h := Main.translate_eval C x
  unfold closedCircuit
  rcases hc : Main.translate C with b | D
  · rw [hc] at h
    rw [← h]
    simp only [NandCircuit.eval, Circuit.eval_wiring, Function.comp_apply, Fin.append_right, Sum.elim_inl]
    cases b <;> rfl
  · rw [hc] at h
    rw [← h]
    simp only [NandCircuit.eval, Circuit.eval_mapInputs, Sum.elim_inr]
    congr 1
    funext i
    exact Fin.append_left x ![false, true] i

theorem closedCircuit_size {m : ℕ} (C : Circuit Boolean.signature m 1) :
    (closedCircuit C).size ≤ 3 * C.size := by
  unfold closedCircuit
  split
  · exact Nat.zero_le _
  · rename_i D hD
    exact Main.translate_size C D hD

end LevelledHE.Lib.FHE

end
