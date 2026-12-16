module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import LevelledHE.Lib.EfficiencyAlt.DecMachineInverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Data.List.FinRange

/-! Deterministic machine certificates for the modular arithmetic and lane count in Dec. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Turing.MultiTapeTM
open ComputableInPolyTime

private def rawDecExp (p q : ℕ) : ℕ :=
  let phi := (p - 1) * (q - 1)
  phi * BinaryGcd.modInv (phi % (p * q)) (p * q)

private theorem rawDecExp_eq (p q : ℕ) : rawDecExp p q = decExpOfFactors p q := by
  by_cases h : p * q = 0
  · rcases Nat.mul_eq_zero.mp h with h₀ | h₀ <;> simp [h₀, rawDecExp, decExpOfFactors]
  · simp only [rawDecExp, decExpOfFactors, modInv_mod_eq_zmod_inv_val _ (Nat.pos_of_ne_zero h)]

/-- The decryption exponent is computed from binary secret factors by extended Euclid. -/
theorem decExpOfFactors_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => decExpOfFactors a.1 a.2)
      (encProd encNat encNat) encNat := by
  have hp := fst encNat encNat
  have hq := snd encNat encNat
  have hN := binary_mul' hp hq
  have hphi := binary_mul' (binary_sub' hp (const 1)) (binary_sub' hq (const 1))
  exact (binary_mul' hphi (binary_modInv' (binary_mod' hphi hN) hN)).of_enc_eq
    fun a => congrArg encNat (rawDecExp_eq a.1 a.2).symm

private def rawLaneBit (N D c : ℕ) : Bool :=
  if N = 0 then decide (c = 1)
  else if Nat.Coprime c N then decodeBit N ((powMod (N * N) c D - 1) / N)
  else false

private theorem rawLaneBit_eq (N D c : ℕ) : rawLaneBit N D c = laneBit N D c := by
  by_cases hN : N = 0
  · subst N
    by_cases hc : c = 1
    · subst c
      simp [rawLaneBit, laneBit, decodeBit]
    · simp [rawLaneBit, laneBit, Nat.coprime_zero_right, hc]
  · have hnz : N * N ≠ 0 := mul_ne_zero hN hN
    unfold rawLaneBit laneBit
    rw [ite_eq_right hN, powMod_of_ne_zero hnz, pow_two, ← Nat.cast_pow, ZMod.val_natCast]

private theorem decodeBit_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => decodeBit p.1 p.2) (encProd encNat encNat) encBool := by
  unfold decodeBit
  have hN := fst encNat encNat
  have hμ := snd encNat encNat
  exact (binary_le' (binary_div' (binary_add' hN (const 3)) (const 4)) hμ).decide_and
    (binary_le' hμ (binary_div' (binary_mul' (const 3) hN) (const 4)))

/-- The lane procedure uses bounded modular powering and works on every binary triple. -/
theorem laneBit_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × ℕ => laneBit a.1 a.2.1 a.2.2)
      (encProd encNat (encProd encNat encNat)) encBool := by
  have hN := fst encNat (encProd encNat encNat)
  have hD := fst' (snd encNat (encProd encNat encNat))
  have hc := snd' (snd encNat (encProd encNat encNat))
  have hwhole := computableInPolyTime_powMod (binary_mul' hN hN) hc hD
  have hμ := binary_div' (binary_sub' hwhole (const 1)) hN
  have hbit := decodeBit_polyTime.comp (hN.prod hμ)
  have hcop := (binary_gcd' hc hN).decide_eq' (const 1)
  have hraw := ite (hN.decide_eq' (const 0)) (hc.decide_eq' (const 1))
    (ite hcop hbit (const false))
  refine hraw.of_enc_eq fun a => congrArg encBool ?_
  simpa only [rawLaneBit, decide_eq_true_eq, Function.comp_apply, Nat.Coprime] using
    (rawLaneBit_eq a.1 a.2.1 a.2.2).symm

private theorem natOfBits_polyTime : ComputableInPolyTime natOfBits encBits encNat := by
  apply bitsToNat.of_enc_eq
  intro bs
  congr 1
  simpa only [List.ofFn_get, natOfBits, Cslib.BitString.val_equivFin_eq_ofBits] using (ofBits_ofFn bs.get).symm

/-- Compute and count the decoded lane bits for the given lane width and number of lanes. -/
def decLanes (N D width count : ℕ) (word : List Bool) : Bool :=
  majorityBit ((List.range count).map fun i =>
    laneBit N D (natOfBits ((word.drop (width * i)).take width)))

theorem decLanes_eq_ofFn (N D width count : ℕ) (word : List Bool) :
    decLanes N D width count word = majorityBit (List.ofFn fun i : Fin count =>
      laneBit N D (natOfBits ((word.drop (width * i)).take width))) := by
  unfold decLanes
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- The modulus and exponent are binary. The lane dimensions are unary. -/
abbrev encDecLanesInput : ℕ × ℕ × ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encUnary (encProd encUnary encBits)))

/-- The lane computation is polynomial time in its combined input encoding. -/
theorem decLanes_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × ℕ × List Bool =>
      decLanes a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDecLanesInput encBool := by
  have hrest := snd' (id' (encIn := encDecLanesInput))
  have hdims := snd' hrest
  have htail := snd' hdims
  have hrange := range.comp (fst' htail)
  have hinput := fst encDecLanesInput encUnary
  have hN := fst' hinput
  have hD := (fst' hrest).comp hinput
  have hw := (fst' hdims).comp hinput
  have hword := (snd' htail).comp hinput
  have hi := snd encDecLanesInput encUnary
  have hd := bitsDropWithInput hword (unary_mul' hw hi)
  have hval := natOfBits_polyTime.comp (bitsTakeWithInput hd hw)
  have hbit := laneBit_polyTime.comp (hN.prod (hD.prod hval))
  have hbits : ComputableInPolyTime (fun a : ℕ × ℕ × ℕ × ℕ × List Bool =>
      (List.range a.2.2.2.1).map fun i =>
        laneBit a.1 a.2.1 (natOfBits ((a.2.2.2.2.drop (a.2.2.1 * i)).take a.2.2.1)))
      encDecLanesInput (encList encBool) := by
    apply mapWithInput hrange
    exact hbit
  have hcount := countWithInput hbits (const true)
  exact unary_lt' ((length_list encBool).comp hbits) (unary_mul' (const 2) hcount)

end LevelledHE.Lib.EfficiencyAlt

end
