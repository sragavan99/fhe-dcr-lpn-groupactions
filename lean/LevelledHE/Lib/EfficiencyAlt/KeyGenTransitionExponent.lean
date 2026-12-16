module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Lib.EfficiencyAlt.DecMachineInverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Compute the transition exponent from the source totient. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Turing.MultiTapeTM

/-- Compute the transition exponent using the totient already known from the source factors. -/
def transitionExponent (N Q phi : ℕ) : ℕ :=
  phi * (Q * BinaryGcd.modInv (phi % N) N % N)

theorem transitionExponent_eq (N Q : ℕ) :
    transitionExponent N Q N.totient = decExp N Q := by
  by_cases h : N = 0
  · subst N
    simp [transitionExponent, decExp]
  · simp only [transitionExponent, decExp, modInv_mod_eq_zmod_inv_val _ (Nat.pos_of_ne_zero h),
      Int.cast_natCast, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

theorem polyTime_transitionExponent :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => transitionExponent p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
  have h := ComputableInPolyTime.id' (encIn := encProd encNat (encProd encNat encNat))
  have hN := h.fst'
  have hQ := h.snd'.fst'
  have hphi := h.snd'.snd'
  have hinv := ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.binary_mod' hphi hN) hN
  exact ComputableInPolyTime.binary_mul' hphi
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hQ hinv) hN)

end LevelledHE.Lib.EfficiencyAlt

end
