module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Binary evaluation of the Newton residue formula -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM

private theorem polytime_choose_with_unary_index :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.choose p.2) (encProd encNat encUnary) encNat := by
  let e := encProd encNat encUnary
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 - p.2)
      (encProd e encUnary) encNat := by
    have h := ComputableInPolyTime.id' (encIn := encProd e encUnary)
    exact ComputableInPolyTime.binary_sub' h.fst'.fst'
      (ComputableInPolyTime.unary_to_binary.comp h.snd')
  have hprod := ComputableInPolyTime.binary_prod.comp
    (ComputableInPolyTime.mapWithInput (f := fun (p : ℕ × ℕ) i => p.1 - i)
      (ComputableInPolyTime.range.comp hp.snd') hf)
  have hfac := ComputableInPolyTime.binary_factorial.comp hp.snd'
  refine (ComputableInPolyTime.binary_div' hprod hfac).of_enc_eq (fun p => congrArg encNat ?_)
  change p.1.choose p.2 = ((List.range p.2).map fun i => p.1 - i).prod / p.2.factorial
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_eq_prod_range,
    ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]

private theorem choose_int_negSucc (a i : ℕ) :
    Ring.choose (Int.negSucc a) i = (-1 : ℤ) ^ i * ((a + i).choose i : ℤ) := by
  have ha : Int.negSucc a = -(↑(a + 1) : ℤ) := by omega
  rw [ha, Ring.choose_neg, show (↑(a + 1) : ℤ) + i - 1 = ↑(a + i) by omega,
    Ring.choose_natCast]
  change ((Int.negOnePow (i : ℤ) : ℤˣ) : ℤ) * ((a + i).choose i : ℤ) = _
  rw [Int.coe_negOnePow_natCast]

private def chooseInt (x : ℤ) (k : ℕ) : ℤ :=
  if x < 0 then (-1 : ℤ) ^ k * (((x.natAbs + k - 1).choose k : ℕ) : ℤ)
  else (x.toNat.choose k : ℤ)

private theorem chooseInt_eq (x : ℤ) (k : ℕ) : chooseInt x k = Ring.choose x k := by
  cases x with
  | ofNat n =>
    change (if (n : ℤ) < 0 then _ else (n.choose k : ℤ)) = _
    rw [ite_eq_right (by omega)]
    change (n.choose k : ℤ) = Ring.choose (n : ℤ) k
    rw [Ring.choose_natCast]
  | negSucc n =>
    have h : (Int.negSucc n).natAbs + k - 1 = n + k := by
      change n + 1 + k - 1 = n + k
      omega
    rw [chooseInt, ite_eq_left (by omega), h, choose_int_negSucc]

private theorem polytime_chooseInt :
    ComputableInPolyTime (fun p : ℤ × ℕ => chooseInt p.1 p.2)
      (encProd encIntBin encUnary) encIntBin := by
  let e := encProd encIntBin encUnary
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hnatAbs := ComputableInPolyTime.intBin_natAbs.comp hp.fst'
  have hindex := ComputableInPolyTime.unary_to_binary.comp hp.snd'
  have hminus := ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_add' hnatAbs hindex) (ComputableInPolyTime.const 1)
  have hchooseNeg := ComputableInPolyTime.intBin_natCast.comp
    (polytime_choose_with_unary_index.comp (hminus.prod hp.snd'))
  have hchooseNonneg := ComputableInPolyTime.intBin_natCast.comp
    (polytime_choose_with_unary_index.comp
      ((ComputableInPolyTime.intBin_toNat.comp hp.fst').prod hp.snd'))
  have hsign := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (-1 : ℤ)) hp.snd'
  have h := (ComputableInPolyTime.intBin_isNeg.comp hp.fst').ite'
    (ComputableInPolyTime.intBin_mul' hsign hchooseNeg) hchooseNonneg
  refine h.of_enc_eq (fun p => congrArg encIntBin ?_)
  simp only [chooseInt, Function.comp_apply, decide_eq_true_eq]

private def signedModEq (r : ℕ) (x y : ℤ) : Bool :=
  if r = 0 then decide (x = y) else decide ((x % (r : ℤ)).toNat = (y % (r : ℤ)).toNat)

private theorem signedModEq_eq (r : ℕ) (x y : ℤ) :
    signedModEq r x y = decide (x ≡ y [ZMOD (r : ℤ)]) := by
  by_cases hr : r = 0
  · subst r
    simp only [signedModEq, ite_true, Nat.cast_zero, Int.modEq_zero_iff]
  · rw [signedModEq, ite_eq_right hr]
    apply decide_eq_decide.mpr
    change (x % (r : ℤ)).toNat = (y % (r : ℤ)).toNat ↔ x % (r : ℤ) = y % (r : ℤ)
    have hnr : (r : ℤ) ≠ 0 := by exact_mod_cast hr
    constructor
    · intro h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ hnr)] using h'
    · exact congrArg Int.toNat

private theorem polytime_signedModEq :
    ComputableInPolyTime (fun p : ℕ × ℤ × ℤ => signedModEq p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encIntBin encIntBin)) encBool := by
  let e := encProd encNat (encProd encIntBin encIntBin)
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hzero := ComputableInPolyTime.decide_eq' hp.fst' (ComputableInPolyTime.const 0)
  have habs₁ := ComputableInPolyTime.intBin_emodNat' hp.snd'.fst' hp.fst'
  have habs₂ := ComputableInPolyTime.intBin_emodNat' hp.snd'.snd' hp.fst'
  exact hzero.ite' (ComputableInPolyTime.decide_eq' hp.snd'.fst' hp.snd'.snd')
    (ComputableInPolyTime.decide_eq' habs₁ habs₂) |>.of_enc_eq (fun p => congrArg encBool (by
      simp only [signedModEq, decide_eq_true_eq]))

private def newtonTerm (r s W i j : ℕ) : ℤ :=
  if signedModEq r ((j : ℤ) - W) s then (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) else 0

private abbrev encNewtonInput : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encUnary))

private theorem polytime_newtonTerm :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ => newtonTerm p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encProd encNewtonInput encUnary) encIntBin := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encNewtonInput encUnary)
  have hs := ComputableInPolyTime.intBin_natCast.comp hp.fst'.snd'.fst'
  have hW := ComputableInPolyTime.intBin_natCast.comp hp.fst'.snd'.snd'.fst'
  have hj := ComputableInPolyTime.intBin_natCast_unary.comp hp.snd'
  have hcond := polytime_signedModEq.comp
    (hp.fst'.fst'.prod ((ComputableInPolyTime.intBin_sub' hj hW).prod hs))
  have hi := hp.fst'.snd'.snd'.snd'
  have hchoose := ComputableInPolyTime.intBin_natCast.comp
    (polytime_choose_with_unary_index.comp
      ((ComputableInPolyTime.unary_to_binary.comp hi).prod hp.snd'))
  have hsign := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (-1 : ℤ))
    (ComputableInPolyTime.unary_sub' hi hp.snd')
  exact hcond.ite' (ComputableInPolyTime.intBin_mul' hsign hchoose)
    (ComputableInPolyTime.const 0) |>.of_enc_eq (fun p => congrArg encIntBin (by
      simp only [newtonTerm, Function.comp_apply]))

private def newtonSum (r s W i : ℕ) : ℤ :=
  ((List.range (i + 1)).map (newtonTerm r s W i)).sum

private theorem newtonSum_eq (r s W i : ℕ) : newtonSum r s W i = newtonCoeff r s W i := by
  rw [newtonSum, newtonCoeff, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [newtonTerm, signedModEq_eq, decide_eq_true_eq]
  split <;> simp

private theorem polytime_newtonSum :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => newtonSum p.1 p.2.1 p.2.2.1 p.2.2.2)
      encNewtonInput encIntBin := by
  have hp := ComputableInPolyTime.id' (encIn := encNewtonInput)
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hp.snd'.snd'.snd' (ComputableInPolyTime.const 1)))
    polytime_newtonTerm)

/-- Evaluate Newton's formula with the outer summation capped by a unary budget. -/
@[no_expose] def boundedResidueValue (r s W : ℕ) (x : ℤ) (cap : ℕ) : ℤ :=
  ((List.range (min cap (2 * W + 1))).map fun i =>
    newtonSum r s W i * chooseInt (x + W) i).sum

theorem boundedResidueValue_eq (r s W : ℕ) (x : ℤ) {cap : ℕ} (hcap : 2 * W + 1 ≤ cap) :
    boundedResidueValue r s W x cap = residueValue r s W x := by
  simp only [boundedResidueValue, Nat.min_eq_right hcap, newtonSum_eq, chooseInt_eq, residueValue]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- The modulus, residue, half-width, and signed evaluation point are binary. The cap is unary. -/
abbrev encBoundedResidueInput : ℕ × ℕ × ℕ × ℤ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encIntBin encUnary)))

theorem polytime_boundedResidueValue :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℤ × ℕ =>
        boundedResidueValue p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encBoundedResidueInput encIntBin := by
  have hp := ComputableInPolyTime.id' (encIn := encBoundedResidueInput)
  have hW := hp.snd'.snd'.fst'
  have hbound := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hW)
    (ComputableInPolyTime.const 1)
  have hrange := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.binary_min_unary' hp.snd'.snd'.snd'.snd' hbound)
  have hterm : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℤ × ℕ) × ℕ =>
        newtonSum p.1.1 p.1.2.1 p.1.2.2.1 p.2 *
          chooseInt (p.1.2.2.2.1 + p.1.2.2.1) p.2)
      (encProd encBoundedResidueInput encUnary) encIntBin := by
    have h := ComputableInPolyTime.id' (encIn := encProd encBoundedResidueInput encUnary)
    have hsum := polytime_newtonSum.comp
      (h.fst'.fst'.prod (h.fst'.snd'.fst'.prod (h.fst'.snd'.snd'.fst'.prod h.snd')))
    have hpoint := ComputableInPolyTime.intBin_add' h.fst'.snd'.snd'.snd'.fst'
      (ComputableInPolyTime.intBin_natCast.comp h.fst'.snd'.snd'.fst')
    have hchoose := polytime_chooseInt.comp (hpoint.prod h.snd')
    exact ComputableInPolyTime.intBin_mul' hsum hchoose
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hrange hterm)

end LevelledHE.Lib.ReadMachineAlt

end
