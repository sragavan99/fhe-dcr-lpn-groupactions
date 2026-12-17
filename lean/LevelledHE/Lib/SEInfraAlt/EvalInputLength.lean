module

public import LevelledHE.Lib.SECircuit.KeyWidths
public import LevelledHE.Lib.SECircuit.EvalPrefix
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM Polynomial

abbrev SEEvalCircuit := Σ m, SE.SchemeCircuit m

private theorem gateCode_length_le (c : SEEvalCircuit) (g : SE.SchemeGate × List ℕ)
    (hg : g ∈ c.2.code.1) :
    (Circuit.encGate SE.encSchemeGate g).length ≤ 4 * (c.1 + c.2.size) + 7 := by
  change g ∈ c.2.program.code at hg
  rw [Program.code_eq_ofFn_lines] at hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  let line := c.2.program.lines i
  have hWire : ∀ w ∈ line.code.2, (encNat w).length ≤ c.1 + c.2.size := by
    intro w hw
    rw [Line.code] at hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact (length_encNat_eq_size _).trans_le ((Nat.size_le_self _).trans (Wire.toNat_lt _).le)
  have hLen := length_encList_le encNat line.code.2 hWire
  have hArity : line.code.2.length ≤ 2 := by
    rw [Line.length_code_snd]
    cases line.op <;> simp
  have hList := hLen.trans (Nat.mul_le_mul_right _ hArity)
  have hOp : (SE.encSchemeGate line.op).length = 2 := by cases line.op <;> rfl
  change (Circuit.encGate SE.encSchemeGate line.code).length ≤ _
  rw [Circuit.encGate, length_encProd]
  change 2 * (SE.encSchemeGate line.op).length + 1 + (encList encNat line.code.2).length ≤ _
  omega

/-- The arities of all SE gates are at most two, so the circuit encoding has a
quadratic bound by the same argument as `GLevelled.booleanCircuit_encoding_length_le`. -/
theorem schemeCircuit_encoding_length_le (c : SEEvalCircuit) :
    (SE.encSchemeCircuit c).length ≤ 37 * (c.1 + c.2.size + 1) ^ 2 := by
  let n := c.1 + c.2.size
  have hGates := length_encList_le (Circuit.encGate SE.encSchemeGate) c.2.code.1
    (gateCode_length_le c)
  rw [Circuit.length_code_fst] at hGates
  have hWire : ∀ w ∈ c.2.code.2, (encNat w).length ≤ n := by
    intro w hw
    rw [Circuit.code] at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact (length_encNat_eq_size _).trans_le ((Nat.size_le_self _).trans (Wire.toNat_lt _).le)
  have hOut := length_encList_le encNat c.2.code.2 hWire
  have hArity : c.2.code.2.length = 1 := by simp [Circuit.code]
  rw [hArity] at hOut
  have hSize : c.1 + c.2.size = n := rfl
  have hGates' := hGates.trans
    (Nat.mul_le_mul_right _ (show c.2.size ≤ c.1 + c.2.size from Nat.le_add_left _ _))
  change (Circuit.encCircuit SE.encSchemeGate 1 c).length ≤ _
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd,
    encUnary_apply, List.length_replicate]
  change 2 * c.1 + 1 + (2 * (encList (Circuit.encGate SE.encSchemeGate) c.2.code.1).length + 1 +
    (encList encNat c.2.code.2).length) ≤ 37 * (n + 1) ^ 2
  nlinarith only [hSize, hOut, hGates', Nat.zero_le c.2.size, Nat.zero_le n]

/-- The supported Eval input length is polynomial in the L17 quantities, including
the case of missing operand words. This adapts `EvalScheduleAlt.encEvalInput_length_le`. -/
theorem encLevelledEvalInput_length_le :
    ∃ q : Polynomial ℕ, ∀ (P : SE.PrimeSampler) L
      (a : ℕ × List Bool × SEEvalCircuit × List (List Bool)), a ∈ SE.LevelledEvalSupported P L →
      (SE.encLevelledEvalInput a).length ≤
        q.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1)) := by
  obtain ⟨p, hp⟩ := SECircuit.levelledEvalKey_length
  obtain ⟨b, hb⟩ := exists_readWidthBounds
  refine ⟨3 + 2 * X + 2 * (X * p) + 74 * X ^ 2 + X * (4 * b + 1), ?_⟩
  intro P L a h
  obtain ⟨lam, word, c, cs⟩ := a
  obtain ⟨keys, hkeys, hword, hcount, hw⟩ := h
  let s := c.1 + c.2.size + 1
  let x := (L + 1) ^ 2 * s * (lam + 1)
  have hs : s ≤ x := by
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hL : L + 1 ≤ x := by
    have hPow : L + 1 ≤ (L + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact hPow.trans ((Nat.le_mul_of_pos_right _ (by dsimp [s]; positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hlam : lam ≤ x := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_left _ (by dsimp [s]; positivity))
  have hKeyLen : word.length ≤ x * p.eval x := by
    change keys.evk = word at hword
    rw [← hword]
    exact (hp P lam L keys hkeys).trans (Nat.mul_le_mul hL (Polynomial.eval_mono p hlam))
  have hCircuitLen : (SE.encSchemeCircuit c).length ≤ 37 * x ^ 2 :=
    (schemeCircuit_encoding_length_le c).trans (Nat.mul_le_mul_left 37 (Nat.pow_le_pow_left hs 2))
  have hBound : 4 * (SE.params lam).t ≤ b.eval x :=
    (hb lam).1.trans (Polynomial.eval_mono b hlam)
  have hLen : (encList encBits cs).length ≤ x * (4 * b.eval x + 1) := by
    have hcs := length_encList_le encBits cs (b := 8 * (SE.params lam).t) hw
    have hInputs : c.1 ≤ x := (show c.1 ≤ s by dsimp [s]; omega).trans hs
    exact hcs.trans (Nat.mul_le_mul (hcount.trans hInputs) (by omega))
  change (SE.encLevelledEvalInput (lam, word, c, cs)).length ≤
    (3 + 2 * X + 2 * (X * p) + 74 * X ^ 2 + X * (4 * b + 1)).eval x
  simp only [SE.encLevelledEvalInput, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  omega

end LevelledHE.Lib.SEInfraAlt

end
