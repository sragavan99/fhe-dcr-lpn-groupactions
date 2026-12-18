module

public import LevelledHE.Lib.Main.FormatTime
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.SEInfra

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def quotientWords (a : ℕ × List Bool) : List Bool :=
  writeBits a.1 (natOfBits (a.2.take a.1) / natOfBits (a.2.drop a.1))

private theorem quotientWords_polyTime :
    ComputableInPolyTime quotientWords (encProd encUnary encBits) encBits := by
  have width := fst encUnary encBits
  have word := snd encUnary encBits
  exact Main.writeBits_polyTime width
    (binary_div' (Main.natOfBits_polyTime.comp (bitsTakeWithInput word width))
      (Main.natOfBits_polyTime.comp (bitsDropWithInput word width)))

/-- The quotient of two little-endian words of width `w`, truncated to width `w`.
The circuits are uniformly generated and have gate count bounded by a single polynomial in
the word width. The arithmetic uses the binary division machine, including its zero-divisor
convention. Part I's `Main.writeBits_polyTime` and `Main.natOfBits_polyTime` supply the codecs. -/
theorem exists_quotientCircuitFamily :
    ∃ (C : (w : ℕ) → Circuit Boolean.signature (w + w) w) (p : Polynomial ℕ),
      ComputableInPolyTime (fun w => (C w).code) encUnary Boolean.encCode ∧
      (∀ w, (C w).size ≤ p.eval w) ∧
      ∀ w (x y : BitString w),
        List.ofFn ((C w).eval Boolean.interpretation (Fin.append x y)) =
          writeBits w (natOfBits (List.ofFn x) / natOfBits (List.ofFn y)) := by
  have hw : ComputableInPolyTime (fun w : ℕ => w) encUnary encUnary := id'
  obtain ⟨C, p, hgen, hsize, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    (unary_add' hw hw) hw quotientWords_polyTime
    (fun w u _ => Sanity.Levelled.length_writeBits w _)
  refine ⟨C, p, hgen, fun w => ?_, ?_⟩
  · simpa only [encUnary_apply, List.length_replicate] using hsize w
  · intro w x y
    have h := heval w (List.ofFn (Fin.append x y)) (by simp)
    rw [evalCircuitOutputs_code, quotientWords, List.ofFn_fin_append,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn] at h
    exact h

/-- Factoring uses a `4t`-bit modulus and a `4t`-bit candidate divisor. Their quotient
has the same width and its circuit has polynomial overhead in `t`. -/
theorem exists_factoringQuotientCircuits :
    ∃ (C : (t : ℕ) → Circuit Boolean.signature (4 * t + 4 * t) (4 * t))
      (p : Polynomial ℕ), (∀ t, (C t).size ≤ p.eval t) ∧
      ∀ t N d, N < 2 ^ (4 * t) → d < 2 ^ (4 * t) →
        List.ofFn ((C t).eval Boolean.interpretation
          (Fin.append (BitString.ofList (4 * t) (writeBits (4 * t) N))
            (BitString.ofList (4 * t) (writeBits (4 * t) d)))) = writeBits (4 * t) (N / d) := by
  obtain ⟨C, p, _, hsize, heval⟩ := exists_quotientCircuitFamily
  refine ⟨fun t => C (4 * t), p.comp (4 * Polynomial.X), fun t => ?_, ?_⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] using hsize (4 * t)
  · intro t N d hN hd
    rw [heval, BitString.ofFn_ofList_eq_take, BitString.ofFn_ofList_eq_take,
      List.take_left' (Sanity.Levelled.length_writeBits _ _),
      List.take_left' (Sanity.Levelled.length_writeBits _ _),
      Sanity.Levelled.natOfBits_writeBits hN, Sanity.Levelled.natOfBits_writeBits hd]

end LevelledHE.Lib.SEInfra

end
