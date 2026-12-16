module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Exact repeated squaring with an explicit time schedule for arbitrary moduli. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime

abbrev encSquareState : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

/-- The repeated-squaring input contains the modulus, ciphertext and unary row length. -/
abbrev encSquaringInput : ((ℕ × ℕ) × ℕ) ↪ List Bool := encProd encSquareState encUnary

/-- Generate a single row of the circuit input. -/
def squaringRow (a : (ℕ × ℕ) × ℕ) : List ℕ :=
  List.ofFn fun i : Fin a.2 => squarings a.1.1 (a.1.2 : ZMod (a.1.1 ^ 2)) i

private def squareStep (a : ℕ × ℕ) : ℕ × ℕ := (a.1, a.2 * a.2 % a.1 ^ 2)

private def squareEmit (a : ℕ × ℕ) : List Bool := delimit (encNat (a.2 % a.1 ^ 2))

private theorem square_step_polyTime :
    ComputableInPolyTime squareStep encSquareState encSquareState := by
  have hm := fst encNat encNat
  have hc := snd encNat encNat
  exact (hm.prod (binary_mod' (binary_mul' hc hc) (binary_mul' hm hm))).of_enc_eq
    fun a => by rw [squareStep, pow_two]

private theorem square_emit_polyTime :
    ComputableInPolyTime squareEmit encSquareState encBits := by
  have hm := fst encNat encNat
  have hc := snd encNat encNat
  have hencode : ComputableInPolyTime (fun z : ℕ => encNat z) encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := ComputableInPolyTime.delimit.comp (hencode.comp (binary_mod' hc (binary_mul' hm hm)))
  exact h.of_enc_eq fun a => by rw [squareEmit, pow_two]; rfl

private theorem square_iterate_fst (a : ℕ × ℕ) (i : ℕ) :
    (squareStep^[i] a).1 = a.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih

private theorem square_iterate_mod (a : ℕ × ℕ) (i : ℕ) :
    (squareStep^[i] a).2 % a.1 ^ 2 = a.2 ^ (2 ^ i) % a.1 ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [squareStep, square_iterate_fst, Nat.mod_mod]
    rw [Nat.mul_mod, ih, ← Nat.mul_mod, ← pow_add, ← Nat.mul_two, ← pow_succ]

private theorem emit_square_iterate (a : ℕ × ℕ) (i : ℕ) :
    squareEmit (squareStep^[i] a) = delimit (encNat (squarings a.1 (a.2 : ZMod (a.1 ^ 2)) i)) := by
  unfold squareEmit squarings
  rw [square_iterate_fst, square_iterate_mod, ← Nat.cast_pow, ZMod.val_natCast]

private theorem enc_map_range (M c n : ℕ) :
    encList encNat ((List.range n).map (squarings M (c : ZMod (M ^ 2)))) =
      ((List.range n).map fun i => squareEmit (squareStep^[i] (M, c))).flatten ++
        encList encNat [] := by
  simp only [emit_square_iterate]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.flatten_cons, encList_cons, ih, List.append_assoc]

private theorem enc_squaringRow (a : (ℕ × ℕ) × ℕ) :
    encList encNat (squaringRow a) =
      ((List.range a.2).map fun i => squareEmit (squareStep^[i] a.1)).flatten ++
        encList encNat [] := by
  unfold squaringRow
  rw [List.ofFn_eq_map]
  change encList encNat ((List.finRange a.2).map
    ((squarings a.1.1 (a.1.2 : ZMod (a.1.1 ^ 2))) ∘ Fin.val)) = _
  have hrange : (List.finRange a.2).map Fin.val = List.range a.2 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [← List.map_map, hrange]
  exact enc_map_range a.1.1 a.1.2 a.2

private theorem size_square (M x : ℕ) (h : x < M ^ 2) : x.size ≤ 2 * M.size := by
  apply Nat.size_le.mpr
  rw [Nat.mul_comm, Nat.pow_mul]
  exact h.trans (Nat.pow_lt_pow_left (Nat.lt_size_self M) (by decide))

private theorem square_iterate_length (a : ℕ × ℕ) (h : 0 < a.1) (i : ℕ) :
    (encSquareState (squareStep^[i] a)).length ≤ 7 * ((encSquareState a).length + 1) := by
  cases i with
  | zero => simp; omega
  | succ i =>
    have hr : (squareStep^[i + 1] a).2 < a.1 ^ 2 := by
      rw [Function.iterate_succ_apply']
      simpa only [squareStep, square_iterate_fst] using
        Nat.mod_lt ((squareStep^[i] a).2 * (squareStep^[i] a).2) (Nat.pow_pos h)
    have hsize := size_square a.1 _ hr
    simp only [encSquareState, length_encProd, length_encNat_eq_size, square_iterate_fst] at *
    omega

/-- One machine computes the exact row at every modulus. The schedule is polynomial in the
encoded input length whenever the modulus is positive. -/
theorem squaring_row_timed :
    ∃ p : Polynomial ℕ, DetTimedOn encSquaringInput (encList encNat) squaringRow
      (fun _ : Unit => {a | 0 < a.1.1}) (fun _ a => p.eval (encSquaringInput a).length) := by
  obtain ⟨dn, en, hn⟩ := square_step_polyTime.exists_degree
  obtain ⟨de, ee, he⟩ := square_emit_polyTime.exists_degree
  obtain ⟨cn, hnext, -⟩ := hn.inO
  obtain ⟨ce, hemit, -⟩ := he.inO
  have hfinish : ComputableInDegree (fun _ : ℕ × ℕ => encList encNat []) encSquareState encBits 1 0 :=
    ComputableInDegree.const _
  obtain ⟨cf, hfin, -⟩ := hfinish.inO
  let visit (a : (ℕ × ℕ) × ℕ) (i : ℕ) : ℕ := (encSquareState (squareStep^[i] a.1)).length
  let cap (a : (ℕ × ℕ) × ℕ) : ℕ := (Finset.range (a.2 + 1)).sup (visit a)
  have hcap (a : (ℕ × ℕ) × ℕ) (i : ℕ) (hi : i ≤ a.2) : visit a i ≤ cap a :=
    Finset.le_sup (f := visit a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let round (a : (ℕ × ℕ) × ℕ) (i : ℕ) :=
    cn * ((visit a i + 1) ^ dn + 1) + ce * ((visit a i + 1) ^ de + 1) +
      visit a i + visit a (i + 1) + 1
  let workspace (a : (ℕ × ℕ) × ℕ) :=
    cn * ((cap a + 1) ^ dn + 1) + ce * ((cap a + 1) ^ de + 1)
  obtain ⟨C, hC⟩ := hnext.iterate_unary_stream_sum hemit hfin
    (R := round) (Q := workspace) (B := cap) (fun _ _ _ => le_rfl)
    (fun a i hi => by
      have hpow (d : ℕ) : (visit a i + 1) ^ d + 1 ≤ (cap a + 1) ^ d + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (hcap a i hi.le) 1) d) 1
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hpow dn)) (Nat.mul_le_mul_left _ (hpow de)))
    hcap
  let bound (X : Polynomial ℕ) : Polynomial ℕ := Polynomial.C 7 * (X + 1)
  let roundBound (X : Polynomial ℕ) : Polynomial ℕ :=
    Polynomial.C cn * ((bound X + 1) ^ dn + 1) +
      Polynomial.C ce * ((bound X + 1) ^ de + 1) + bound X + bound X + 1
  let p : Polynomial ℕ := Polynomial.C C *
    (Polynomial.C cf * (bound Polynomial.X + Polynomial.C 2) + Polynomial.X * roundBound Polynomial.X +
      bound Polynomial.X + 1)
  obtain ⟨k, State, hfinite, tm, htm⟩ := hC
  let T (a : (ℕ × ℕ) × ℕ) :=
    C * (cf * ((visit a a.2 + 1) ^ 1 + 1) +
      (∑ i ∈ Finset.range a.2, round a i) + cap a + 1)
  let s (a : (ℕ × ℕ) × ℕ) :=
    C * (cf * ((visit a a.2 + 1) ^ 1 + 1) + workspace a + cap a + 1)
  refine ⟨p, T, s, ⟨k, State, hfinite, tm, fun a => ?_⟩, ?_⟩
  · rw [enc_squaringRow]
    exact htm a
  · intro _ a ha
    change 0 < a.1.1 at ha
    let n := (encSquaringInput a).length
    have hlength : n = 2 * (encSquareState a.1).length + 1 + a.2 := by
      simp [n, length_encProd, encUnary_apply]
    have hlen : (encSquareState a.1).length ≤ n := by omega
    have hcount : a.2 ≤ n := by omega
    have hv (i : ℕ) : visit a i ≤ 7 * (n + 1) :=
      (square_iterate_length a.1 ha i).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen 1))
    have hc : cap a ≤ 7 * (n + 1) := Finset.sup_le fun i _ => hv i
    have hround (i : ℕ) : round a i ≤ (roundBound Polynomial.X).eval n := by
      simp only [round, roundBound, bound, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
      gcongr <;> exact hv _
    have hsum : (∑ i ∈ Finset.range a.2, round a i) ≤ n * (roundBound Polynomial.X).eval n := by
      calc
        _ ≤ ∑ _i ∈ Finset.range a.2, (roundBound Polynomial.X).eval n :=
          Finset.sum_le_sum fun i _ => hround i
        _ = a.2 * (roundBound Polynomial.X).eval n := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hcount
    change C * (cf * (((visit a a.2 + 1) ^ 1) + 1) +
      (∑ i ∈ Finset.range a.2, round a i) + cap a + 1) ≤ p.eval n
    simp only [p, bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, pow_one]
    refine Nat.mul_le_mul_left C (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add ?_ hsum) hc) 1)
    apply Nat.mul_le_mul_left cf
    simpa only [Nat.add_assoc] using Nat.add_le_add_right (hv a.2) 2

end LevelledHE.Lib.EfficiencyAlt

end
