module

public import LevelledHE.Defs.SE.Cycle
public import LevelledHE.Lib.SEInfra.Quotient
import LevelledHE.Sanity.Levelled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod

@[expose] public section

namespace LevelledHE.Lib.SEInfra

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.SE

private def factorCheck (N d q B : ℕ) : Bool :=
  if 1 < d ∧ 1 < q ∧ d * q = N then
    decide (B ^ ((d - 1) * (q - 1)) % N ^ 2 = 1)
  else false

private theorem factorCheck_eq (N d q B : ℕ) :
    factorCheck N d q B =
      (((decide (1 < d) && decide (1 < q)) && decide (d * q = N)) &&
        decide (powMod (N ^ 2) B ((d - 1) * (q - 1)) = 1)) := by
  by_cases h : 1 < d ∧ 1 < q ∧ d * q = N
  · have hN : 0 < N := h.2.2 ▸ Nat.mul_pos (by omega) (by omega)
    simp [factorCheck, h, powMod_of_ne_zero (pow_ne_zero 2 hN.ne')]
  · have hn : ((decide (1 < d) && decide (1 < q)) && decide (d * q = N)) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      exact h (by simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using htrue)
    simp only [factorCheck, h, ↓reduceIte, hn, Bool.false_and]

private def factorCheckWords (a : ℕ × List Bool) : List Bool :=
  let read (j : ℕ) := natOfBits ((a.2.drop (j * a.1)).take a.1)
  [factorCheck (read 0) (read 1) (read 2) (read 3)]

private theorem factorCheckWords_polyTime :
    ComputableInPolyTime factorCheckWords (encProd encUnary encBits) encBits := by
  have w := fst encUnary encBits
  have word := snd encUnary encBits
  have read (j : ℕ) := Main.natOfBits_polyTime.comp
    (bitsTakeWithInput (bitsDropWithInput word (unary_mul' (const j) w)) w)
  have hN := read 0
  have hd := read 1
  have hq := read 2
  have hB := read 3
  have hmod := binary_mul' hN hN
  have hexp := binary_mul' (binary_sub' hd (const 1)) (binary_sub' hq (const 1))
  have hpow := computableInPolyTime_powMod hmod hB hexp
  have hcheck := bool_and' (bool_and' (binary_lt' (const 1) hd) (binary_lt' (const 1) hq))
    (decide_eq' (binary_mul' hd hq) hN)
  exact (bool_and' hcheck (decide_eq' hpow (const 1))).of_enc_eq fun a => by
    rw [factorCheckWords]
    dsimp only
    rw [factorCheck_eq]
    simp only [encBits_apply, encBool_apply, Function.comp_apply, pow_two]

private theorem exists_factorCheckCircuits :
    ∃ (C : (w : ℕ) → Circuit Boolean.signature (w + (w + (w + w))) 1) (p : Polynomial ℕ),
      (∀ w, (C w).size ≤ p.eval w) ∧
      ∀ w (x d q B : BitString w),
        (C w).eval Boolean.interpretation (Fin.append x (Fin.append d (Fin.append q B))) 0 =
          factorCheck (natOfBits (List.ofFn x)) (natOfBits (List.ofFn d))
            (natOfBits (List.ofFn q)) (natOfBits (List.ofFn B)) := by
  have hw : ComputableInPolyTime (fun w : ℕ => w) encUnary encUnary := id'
  obtain ⟨C, p, _, hsize, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    (unary_add' hw (unary_add' hw (unary_add' hw hw)))
    (show ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary from const 1)
    factorCheckWords_polyTime (fun _ _ _ => rfl)
  refine ⟨C, p, fun w => ?_, ?_⟩
  · simpa only [encUnary_apply, List.length_replicate] using hsize w
  · intro w x d q B
    have h := heval w (List.ofFn (Fin.append x (Fin.append d (Fin.append q B)))) (by simp)
    rw [evalCircuitOutputs_code, List.ofFn_succ, factorCheckWords] at h
    simp only [List.cons.injEq] at h
    have h2 : 2 * w = w + w := by omega
    have h3 : 3 * w = w + (w + w) := by omega
    simpa only [List.ofFn_fin_append, Nat.zero_mul, Nat.one_mul, h2, h3, List.drop_zero,
      ← List.drop_drop, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn,
      List.take_of_length_le (show (List.ofFn B).length ≤ w by simp)] using h.1

private theorem natOfBits_lt_pow {w : ℕ} (x : BitString w) :
    natOfBits (List.ofFn x) < 2 ^ w := by
  rw [Sanity.Samplers.natOfBits_ofFn, ← BitString.val_equivFin_eq_ofBits x]
  exact (BitString.equivFin w x).isLt

private theorem writeBits_natOfBits {w : ℕ} (x : BitString w) :
    writeBits w (natOfBits (List.ofFn x)) = List.ofFn x := by
  rw [Sanity.Samplers.natOfBits_ofFn, writeBits]
  congr 1
  funext i
  rw [Nat.testBit_ofBits_lt _ _ i.isLt]

/-- The quotient and arithmetic check on three equal-width words. The numerator, candidate
factor and challenge residue are supplied to the circuit once each. -/
private theorem exists_checkedQuotientCircuits :
    ∃ (C : (w : ℕ) → Circuit Boolean.signature (w + (w + w)) 1) (p : Polynomial ℕ),
      (∀ w, (C w).size ≤ p.eval w) ∧
      ∀ w (x d B : BitString w),
        let N := natOfBits (List.ofFn x)
        let a := natOfBits (List.ofFn d)
        (C w).eval Boolean.interpretation (Fin.append x (Fin.append d B)) 0 =
          factorCheck N a (N / a) (natOfBits (List.ofFn B)) := by
  obtain ⟨quotient, pQ, _, hQsize, hQ⟩ := exists_quotientCircuitFamily
  obtain ⟨check, pC, hCsize, hC⟩ := exists_factorCheckCircuits
  let left (w : ℕ) : Circuit Boolean.signature (w + (w + w)) w :=
    Circuit.wiring _ (Fin.castAdd (w + w))
  let middle (w : ℕ) : Circuit Boolean.signature (w + (w + w)) w :=
    Circuit.wiring _ (Fin.natAdd w ∘ Fin.castAdd w)
  let right (w : ℕ) : Circuit Boolean.signature (w + (w + w)) w :=
    Circuit.wiring _ (Fin.natAdd w ∘ Fin.natAdd w)
  let q (w : ℕ) := (quotient w).comp ((left w).append (middle w))
  let C (w : ℕ) := (check w).comp ((left w).append ((middle w).append ((q w).append (right w))))
  refine ⟨C, pQ + pC, fun w => ?_, ?_⟩
  · simpa only [C, q, left, middle, right, Circuit.size_comp, Circuit.size_append,
      Circuit.size_wiring, Nat.zero_add, Nat.add_zero, Polynomial.eval_add] using
      Nat.add_le_add (hQsize w) (hCsize w)
  · intro w x d B
    dsimp only
    simp only [C, q, left, middle, right, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_wiring, Function.comp_def, Fin.append_left, Fin.append_right]
    rw [hC, hQ]
    exact congrArg (fun v => factorCheck _ _ v _)
      (Sanity.Levelled.natOfBits_writeBits ((Nat.div_le_self _ _).trans_lt (natOfBits_lt_pow x)))

/-- A modulus-only factoring circuit can be called once and followed by the verified
quotient and last-residue check. The extra gates have polynomial cost in `t`, independent
of the width of the intervening fields. This is the arithmetic circuit used in
`rem:se-sampler-scope` and `rem:se-cycle-range`. -/
theorem exists_factoringChallengeCircuits :
    ∃ overhead : Polynomial ℕ, ∀ (t n : ℕ), 4 * t ≤ n → ∀ F : ModulusFactoringCircuit t,
      ∃ C : Circuit Boolean.signature n 1, C.size ≤ F.size + overhead.eval t ∧
        ∀ word : List Bool, word.length = n →
          cycleCircuitTest C word = pure (factoringChallengeTest t F word) := by
  obtain ⟨check, p, hsize, hcheck⟩ := exists_checkedQuotientCircuits
  refine ⟨p.comp (4 * Polynomial.X), ?_⟩
  intro t n hwidth F
  let w := 4 * t
  let first : Fin w → Fin n := fun i => ⟨i, i.isLt.trans_le hwidth⟩
  let last : Fin w → Fin n := fun i => ⟨n - w + i, by omega⟩
  let takeN := Circuit.wiring Boolean.signature first
  let takeB := Circuit.wiring Boolean.signature last
  let candidate := F.comp takeN
  let C := (check w).comp (takeN.append (candidate.append takeB))
  refine ⟨C, ?_, ?_⟩
  · simpa only [C, candidate, takeN, takeB, Circuit.size_comp, Circuit.size_append,
      Circuit.size_wiring, Nat.zero_add, Nat.add_zero, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] using Nat.add_le_add_left (hsize w) F.size
  · intro word hword
    let x := BitString.ofList n word
    have hw : w ≤ n := hwidth
    have hfirst : List.ofFn (x ∘ first) = word.take w := by
      refine List.ext_getElem (by simp [List.length_take, hword, Nat.min_eq_left hw]) ?_
      intro i hi hj
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, Function.comp_apply, x, first, BitString.ofList,
        List.getElem_take]
      exact List.getD_eq_getElem _ _ (by omega)
    have hlast : List.ofFn (x ∘ last) = word.drop (word.length - w) := by
      refine List.ext_getElem (by simp; omega) ?_
      intro i hi hj
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, Function.comp_apply, x, last, BitString.ofList,
        List.getElem_drop, hword]
      exact List.getD_eq_getElem _ _ (by omega)
    have hx : BitString.ofList w (writeBits w (natOfBits (word.take w))) = x ∘ first := by
      rw [← hfirst, writeBits_natOfBits, BitString.ofList_ofFn]
    unfold cycleCircuitTest
    congr 1
    simp only [C, candidate, takeN, takeB, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_wiring]
    rw [hcheck, hfirst, hlast]
    unfold factoringChallengeTest factoringCircuitFactors
    dsimp only
    rw [hx]
    rfl

end LevelledHE.Lib.SEInfra

end
