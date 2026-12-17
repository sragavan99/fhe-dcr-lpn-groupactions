module

public import LevelledHE.Defs.SE.Pairs
import Mathlib.Tactic.NormNum

/-!
# Toy pair checks

The exponent is `5`, the public key is `2^5`, and the modulus is `35`.
-/

namespace LevelledHE.Sanity.SE.Pairs

open LevelledHE.SE
set_option maxRecDepth 2048

private def toy : Pair := encryptPair 35 2 32 17 3

example : toy = (8, 778) := by decide +kernel
example : PairInRange 35 toy ∧ PairUnit 35 toy := by decide +kernel
example : ¬ PairInRange 35 (8, 778 + 35 ^ 2) ∧
    ¬ PairInRange 35 (1, 35 ^ 2) ∧
    ¬ PairUnit 35 (8, 778 + 35 ^ 2) ∧ ¬ PairUnit 35 (5, 778) ∧ ¬ PairUnit 35 (8, 5) := by decide +kernel
example : canonicalPair 35 (8, 778 + 35 ^ 2) = toy := by decide +kernel

example : inverseResidue 15 3 = 0 ∧ LevelledHE.Lib.TransitionAlt.invNat 3 225 ≠ 0 := by decide +kernel
example : residuePow 15 3 (-1) = 0 := by decide +kernel
example : (pairCore 35 5 toy).val = 596 ∧ (pairCore 35 0 toy).val = 778 := by decide +kernel

example : IsPairPlaintext 35 5 toy 17 ∧ ¬ IsPairPlaintext 35 0 toy 17 ∧
    ¬ IsPairPlaintext 35 5 toy (17 + 35) := by decide +kernel
example : pairPlaintext 35 5 toy = 17 ∧ pairPlaintext 35 0 toy = 0 := by decide +kernel

example : IsPairPlaintext 35 5 (pairPow 35 toy (-1)) 18 := by decide +kernel
example : pairMul 35 toy (pairPow 35 toy (-1)) = (1, 1) ∧
    pairMul 35 toy (constantPair 35 true) = (8, 638) := by decide +kernel
example : IsPairPlaintext 35 5 (encryptPair 35 2 32 (-1) 3) 34 := by decide +kernel
example : constantPair 35 true = (1, 596) ∧ constantPair 35 false = (1, 1) := by decide +kernel

example : SE.decodedBit 35 5 toy = true ∧ bitX 35 5 toy = true := by decide +kernel
example : bitX 35 5 (1, 316) = true ∧ bitX 35 5 (1, 911) = true := by decide +kernel
example : bitX 35 5 (1, 281) = false ∧ bitX 35 5 (1, 946) = false ∧
    bitX 35 5 (1, 1541) = false := by decide +kernel

example : SE.phaseError 35 5 (constantPair 35 false) false = 0 := by
  have hp : pairPlaintext 35 5 (constantPair 35 false) = 0 := by decide +kernel
  simp [SE.phaseError, plaintextPhase, hp, LevelledHE.distToInt]

example : SE.phaseError 35 5 toy true = 1 / 70 := by
  have hp : pairPlaintext 35 5 toy = 17 := by decide +kernel
  have harg : ((17 : ℕ) : ℝ) / ((35 : ℕ) : ℝ) - (true.toNat : ℝ) / 2 =
      (17 / 35 - 1 / 2 : ℝ) := by norm_num
  rw [SE.phaseError, hp, plaintextPhase, harg]
  have hround : round (17 / 35 - 1 / 2 : ℝ) = 0 :=
    round_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [LevelledHE.distToInt, hround]

example : SE.EncryptsBit 35 5 (constantPair 35 false) false 0 := by
  refine ⟨0, by decide +kernel, ?_⟩
  simp [plaintextPhase, LevelledHE.distToInt]

example : ¬ SE.EncryptsBit 35 5 (5, 1) false 1 := by
  rintro ⟨μ, h, _⟩
  exact (by decide +kernel : ¬ PairUnit 35 (5, 1)) h.1

example : (pairWord 20 (1, 2)).length = 160 ∧
    (pairWord 20 (1, 2)).getD 0 false = true ∧
    (pairWord 20 (1, 2)).getD 81 false = true := by decide +kernel
example : pairOfWord 20 (pairWord 20 toy ++ [true]) = toy ∧
    pairOfWord 20 [false, true] = (2, 0) := by decide +kernel

end LevelledHE.Sanity.SE.Pairs
