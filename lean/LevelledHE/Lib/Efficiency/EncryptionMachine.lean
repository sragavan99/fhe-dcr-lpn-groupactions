module

public import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

/-! Exact fair-coin machines for one Paillier encryption.
Adapted from the first version's `Lib/Efficiency/EncryptionMachine.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- Binary Paillier encryption with a supplied randomizer, including modulus zero. -/
def encryptNat (N : ℕ) (m : ℤ) (rho : ℕ) : ℕ :=
  if N = 0 then 1 else
    powMod (N ^ 2) (1 + N) (res m N) * powMod (N ^ 2) rho N % N ^ 2

theorem encryptNat_eq (N : ℕ) (m : ℤ) (rho : ℕ) :
    encryptNat N m rho = (encrypt N m (rho : ZMod (N ^ 2))).val := by
  by_cases hN : N = 0
  · subst N
    simp [encryptNat, encrypt]
  · rw [encryptNat, ite_eq_right hN]
    let M := N ^ 2
    have hM : M ≠ 0 := pow_ne_zero _ hN
    change (powMod M (1 + N) (res m N) * powMod M rho N : ℕ) % M =
      ((1 + (N : ZMod M)) ^ res m N * (rho : ZMod M) ^ N).val
    rw [← ZMod.val_natCast, Nat.cast_mul, natCast_powMod hM, natCast_powMod hM,
      Nat.cast_add, Nat.cast_one]

theorem polyTime_encryptNat :
    ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => encryptNat p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encIntBin encNat)) encNat := by
  let ei := encProd encNat (encProd encIntBin encNat)
  have hN : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => p.1) ei encNat :=
    .fst encNat _
  have hm : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => res p.2.1 p.1) ei encNat :=
    ComputableInPolyTime.intBin_emodNat' (by polytime [ei]) hN
  have hM : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => p.1 ^ 2) ei encNat :=
    by polytime [ei]
  have hx := computableInPolyTime_powMod hM (ComputableInPolyTime.binary_add' (.const 1) hN) hm
  have hy := computableInPolyTime_powMod hM
    (by polytime [ei] : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => p.2.2) ei encNat) hN
  have h := (ComputableInPolyTime.decide_eq' hN (.const 0)).ite (.const 1)
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hx hy) hM)
  exact h.of_enc_eq fun p => by simp only [encryptNat, decide_eq_true_eq]

/-- The capped-unit implementation of the scheme's Paillier encryption. -/
theorem isPPTOn_drawEncrypt :
    IsPPTOn (encProd encUnary (encProd encNat encIntBin)) encNat
      (fun x : ℕ × ℕ × ℤ => (drawEncrypt x.1 x.2.1 x.2.2).run) := by
  let tail := encProd encNat encIntBin
  let ei := encProd encUnary tail
  let em := encProd ei encNat
  have ht : ComputableInPolyTime (fun x : ℕ × ℕ × ℤ => x.1) ei encUnary := .fst encUnary tail
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ × ℤ => x.2.1) ei encNat :=
    (ComputableInPolyTime.fst encNat encIntBin).comp (.snd encUnary tail)
  have hm : ComputableInPolyTime (fun x : ℕ × ℕ × ℤ => x.2.2) ei encIntBin :=
    (ComputableInPolyTime.snd encNat encIntBin).comp (.snd encUnary tail)
  have hunit := isPPTOn_drawUnit.preprocess (ht.prod hN)
  have hfirst := ComputableInPolyTime.fst ei encNat
  have hout : ComputableInPolyTime (fun p : (ℕ × ℕ × ℤ) × ℕ =>
      encryptNat p.1.2.1 p.1.2.2 p.2) em encNat :=
    polyTime_encryptNat.comp ((hN.comp hfirst).prod
      ((hm.comp hfirst).prod (ComputableInPolyTime.snd ei encNat)))
  refine (hunit.map_with (f := fun x rho => encryptNat x.2.1 x.2.2 rho) hout).congr fun p => ?_
  rw [drawEncrypt, drawRun_bind, map_eq_bind_pure_comp]
  apply congrArg ProbComp.eval
  congr 1
  funext rho
  simp only [Function.comp_apply, drawRun_pure, encryptNat_eq]

theorem isPPTOn_drawCleanBit :
    IsPPTOn (encProd encUnary (encProd encNat encBool)) encNat
      (fun x : ℕ × ℕ × Bool => (drawCleanBit x.1 x.2.1 x.2.2).run) := by
  have hprepare : ComputableInPolyTime
      (fun p : ℕ × ℕ × Bool => (p.1, p.2.1, if p.2.2 then ((p.2.1 / 2 : ℕ) : ℤ) else 0))
      (encProd encUnary (encProd encNat encBool)) (encProd encUnary (encProd encNat encIntBin)) :=
    by polytime
  exact isPPTOn_drawEncrypt.preprocess hprepare

end LevelledHE.Lib.Efficiency

end
