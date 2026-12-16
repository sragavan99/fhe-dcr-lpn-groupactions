module

public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSquarings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Foundations.Data.Polynomial.Monotone

/-! A deterministic streaming pass computing the selected squaring rows. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Turing.MultiTapeTM
open Turing.MultiTapeTM.Encodings

abbrev encSquareRowsState : (ℕ × ℕ) ↪ List Bool := encProd encNat encUnary

/-- The batch input contains the modulus, unary row length and a flat list of ciphertexts. -/
abbrev encSquareRowsInput : (ℕ × ℕ) × List ℕ ↪ List Bool :=
  encProd encSquareRowsState (encList encNat)

/-- The squaring rows, in input order. -/
def squareRows (a : (ℕ × ℕ) × List ℕ) : List (List ℕ) :=
  a.2.map fun c => squaringRow ((a.1.1, c), a.1.2)

private theorem squareRows_row_input_polyTime :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => ((z.1.1, z.2), z.1.2))
      (encProd encSquareRowsState encNat) encSquaringInput := by
  have hp := ComputableInPolyTime.fst encSquareRowsState encNat
  have hc := ComputableInPolyTime.snd encSquareRowsState encNat
  exact (hp.fst'.prod hc).prod hp.snd'

private theorem squareRows_emit_time :
    ∃ p : Polynomial ℕ, ∃ t s : (ℕ × ℕ) × ℕ → ℕ,
      ComputableInTimeAndSpace (fun z => [squaringRow ((z.1.1, z.2), z.1.2)])
        (encProd encSquareRowsState encNat) (encList (encList encNat)) t s ∧
      ∀ z, 0 < z.1.1 → t z ≤ p.eval (encProd encSquareRowsState encNat z).length := by
  obtain ⟨q, t, s, h, ht⟩ := squaring_row_timed
  obtain ⟨k, hlin⟩ := h.exists_space_linear
  have hr := ComputableInO.of_bounds (T := t) (S := t) hlin (k + 1)
    (fun a => Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.le_succ _))
    (fun a => by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
    (fun a => (h.length_le a).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _) |>.trans' (Nat.le_succ _)))
  let e := encList encNat
  have hsingle : ComputableInDegree (fun row : List ℕ => [row]) e (encList e) 1 1 :=
    ComputableInDegree.of_delimit fun row => by simp only [encList_cons, encList_nil, List.append_nil]
  obtain ⟨d, g, hp⟩ := squareRows_row_input_polyTime.exists_degree
  obtain ⟨c, hc, -⟩ := (hsingle.inO_one.comp_linear hr).comp hp.inO
  obtain ⟨r, hq⟩ := squareRows_row_input_polyTime.exists_polynomial_eval_length_le q
  refine ⟨Polynomial.C c * ((Polynomial.X + 1) ^ d + r + 1), _, _, hc, ?_⟩
  intro z hz
  have htr := (ht () ((z.1.1, z.2), z.1.2) hz).trans (hq z)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left htr _) _)

private theorem squareRows_streamState (s : ℕ × ℕ) (l : List ℕ) (j : ℕ) :
    streamState s Prod.fst l j = s := by
  unfold streamState
  generalize l.take j = L
  induction L <;> simp_all

private theorem squareRows_input_enc (a : (ℕ × ℕ) × List ℕ) :
    encSquareRowsInput a = delimit (encSquareRowsState a.1) ++
      a.2.flatMap (fun c => delimit (encNat c)) := rfl

private theorem squareRows_output_enc (s : ℕ × ℕ) (l : List ℕ) :
    encList (encList encNat) (squareRows (s, l)) =
      streamEmit Prod.fst
        (fun p : (ℕ × ℕ) × ℕ => encList (encList encNat) [squaringRow ((p.1.1, p.2), p.1.2)])
        s l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold squareRows at ih ⊢
    simp only [List.map_cons, streamEmit, encList_cons, encList_nil, List.append_nil, ih]

/-- One machine computes all requested rows, with a polynomial time bound at positive moduli. -/
theorem square_rows_timed :
    ∃ p : Polynomial ℕ, DetTimedOn encSquareRowsInput (encList (encList encNat)) squareRows
      (fun _ : Unit => {a | 0 < a.1.1}) (fun _ a => p.eval (encSquareRowsInput a).length) := by
  obtain ⟨p, te, se, he, hte⟩ := squareRows_emit_time
  obtain ⟨df, ef, hfd⟩ := (ComputableInPolyTime.fst encSquareRowsState encNat).exists_degree
  obtain ⟨cf, hf, -⟩ := hfd.inO
  obtain ⟨cfini, hfinish⟩ := computableInTimeAndSpace_of_const (encIn := encSquareRowsState)
    (encOut := encUnit) ()
  let lengthIn (a : (ℕ × ℕ) × List ℕ) := (encSquareRowsInput a).length
  let timeEach (a : (ℕ × ℕ) × List ℕ) := listMax (fun c => te (a.1, c)) a.2
  let round (a : (ℕ × ℕ) × List ℕ) :=
    cf * ((lengthIn a + 1) ^ df + 1) + timeEach a + 3 * lengthIn a + 1
  let space (a : (ℕ × ℕ) × List ℕ) :=
    cf * ((lengthIn a + 1) ^ df + 1) + listMax (fun c => se (a.1, c)) a.2
  have hstate (a : (ℕ × ℕ) × List ℕ) : (encSquareRowsState a.1).length ≤ lengthIn a := by
    simp only [lengthIn, encSquareRowsInput, length_encProd]
    omega
  have hcell (a : (ℕ × ℕ) × List ℕ) (c : ℕ) (hc : c ∈ a.2) :
      (encProd encSquareRowsState encNat (a.1, c)).length ≤ lengthIn a := by
    have h := length_le_encList_of_mem encNat hc
    change (encNat c).length ≤ (encList encNat a.2).length at h
    simpa only [lengthIn, encSquareRowsInput, length_encProd] using Nat.add_le_add_left h _
  have hwidth (a : (ℕ × ℕ) × List ℕ) (c : ℕ) (hc : c ∈ a.2) :
      (encNat c).length ≤ lengthIn a := by
    have h := hcell a c hc
    simp only [length_encProd] at h
    omega
  have hpow (a : (ℕ × ℕ) × List ℕ) (c : ℕ) (hc : c ∈ a.2) :
      cf * (((encProd encSquareRowsState encNat (a.1, c)).length + 1) ^ df + 1) ≤
        cf * ((lengthIn a + 1) ^ df + 1) := by
    gcongr
    exact hcell a c hc
  obtain ⟨C, hC⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := squareRows) (encOut := encList (encList encNat))
    frameValueReader (fun c => delimit (encNat c)) (fun c => delimit_ne_nil (encNat c))
    (fun c rest => read_frameValueReader (encNat c) rest) Prod.fst Prod.snd squareRows_input_enc
    hf he hfinish
    (fun a => by simp only [encUnit_apply, List.append_nil]; exact squareRows_output_enc a.1 a.2)
    (roundCost := fun a _ => round a) (sMax := space) (lMax := lengthIn)
    (fun a j hj => by
      simp only [squareRows_streamState]
      have hp := hpow a a.2[j] (List.getElem_mem hj)
      have ht : te (a.1, a.2[j]) ≤ timeEach a :=
        le_listMax (f := fun c => te (a.1, c)) (List.getElem_mem hj)
      have hw := hwidth a a.2[j] (List.getElem_mem hj)
      have hs := hstate a
      dsimp only [round]
      omega)
    (fun a j hj => by
      simp only [squareRows_streamState]
      exact Nat.add_le_add (hpow a a.2[j] (List.getElem_mem hj))
        (le_listMax (f := fun c => se (a.1, c)) (List.getElem_mem hj)))
    (fun a j _ => by rw [squareRows_streamState]; exact hstate a)
    (fun a j hj => hwidth a a.2[j] (List.getElem_mem hj))
  let X : Polynomial ℕ := Polynomial.X
  let r := Polynomial.C cf * ((X + 1) ^ df + 1) + p + Polynomial.C 3 * X + 1
  refine ⟨Polynomial.C C * (Polynomial.C cfini + X + X * r + X + 1), _, _, hC, ?_⟩
  intro _ a ha
  change 0 < a.1.1 at ha
  have hn : a.2.length ≤ lengthIn a := by
    have h := length_le_length_encList encNat a.2
    simp only [lengthIn, encSquareRowsInput, length_encProd]
    omega
  have ht : timeEach a ≤ p.eval (lengthIn a) :=
    listMax_le fun c hc => (hte (a.1, c) ha).trans (Polynomial.eval_mono p (hcell a c hc))
  have hr : round a ≤ r.eval (lengthIn a) := by
    simp only [r, X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, round]
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, X, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  change C * (cfini + lengthIn a + a.2.length * round a + lengthIn a + 1) ≤
    C * (cfini + lengthIn a + lengthIn a * r.eval (lengthIn a) + lengthIn a + 1)
  gcongr

end LevelledHE.Lib.EfficiencyAlt

end
