module

public import LevelledHE.Defs.SE.ClosedTiming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.Nat.LogRpow

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The unary security parameter is first converted by the linear-time halving machine.
The remaining arithmetic is polynomial in the binary input length, hence costs linear time
in the original unary length. This sharpens Part I's `Efficiency.unary_logLam`. -/
theorem logLam_linear :
    ∃ c : ℕ, DetTimedOn encUnary encUnary logLam (fun _ : Unit => Set.univ)
      (fun _ lam => c * (lam + 1)) := by
  have hbin : ComputableInPolyTime logLam encNat encUnary :=
    binary_clog_two.comp (binary_add' id' (const 2))
  obtain ⟨d, e, hde⟩ := hbin.exists_degree
  have h := hde.inO.comp ComputableInO.unaryToNat
  obtain ⟨K, hK, hpow⟩ := Nat.exists_size_add_one_pow_le_mul_rpow d (ε := 1) (by norm_num)
  let k := ⌈K⌉₊
  have hb (n : ℕ) : (n.size + 1) ^ d ≤ k * (n + 1) := by
    have hR := (hpow n).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K)
      (Real.rpow_nonneg (by positivity) _))
    rw [Real.rpow_one] at hR
    exact_mod_cast hR
  have h' := h.mono_time (T' := fun n => n) (k + 1) (fun n => by
    have hn := hb n
    simp only [encNat_apply, ← Nat.size_eq_bits_len] at *
    rw [Nat.add_mul, one_mul]
    omega)
  obtain ⟨c, hc, _⟩ := h'
  exact ⟨c, _, _, hc, fun _ _ _ => le_rfl⟩

end LevelledHE.Lib.SEClosed

end
