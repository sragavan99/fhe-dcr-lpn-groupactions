module

public import LevelledHE.Lib.SEClosed.DecTime
public import LevelledHE.Lib.SEClosed.KeyWidth
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Probabilistic.Time

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Cslib.Encoding (length_encProd)

private theorem length_encNat_le_val (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self n

private theorem gateCode_width (C : Σ m, SE.SchemeCircuit m) (gate : SE.SchemeGate × List ℕ)
    (hgate : gate ∈ C.2.code.1) :
    (Circuit.encGate SE.encSchemeGate gate).length ≤ 4 * (C.1 + C.2.size) + 7 := by
  change gate ∈ C.2.program.code at hgate
  rw [Program.code_eq_ofFn_lines] at hgate
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hgate
  let line := C.2.program.lines j
  change (Circuit.encGate SE.encSchemeGate line.code).length ≤ _
  have hw : ∀ wire ∈ line.code.2, (encNat wire).length ≤ C.1 + C.2.size := by
    intro wire hwire
    rw [Line.code] at hwire
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwire
    exact (length_encNat_le_val _).trans (Wire.toNat_lt _).le
  have hlength := length_encList_le encNat line.code.2 hw
  have hcount : line.code.2.length ≤ 2 := by
    rw [Line.length_code_snd]
    cases line.op <;> decide +revert
  have hopp : (SE.encSchemeGate line.code.1).length = 2 := by
    change (SE.encSchemeGate line.op).length = 2
    cases line.op <;> rfl
  rw [Circuit.encGate, length_encProd, hopp]
  have h := hlength.trans (Nat.mul_le_mul_right _ hcount)
  omega

/-- Scheme gates have at most two wire indices. The framing adds a fixed number of bits
per field, giving the same quadratic type of bound as Part II's Boolean circuit encoding. -/
theorem schemeEncoding_length_le (C : Σ m, SE.SchemeCircuit m) :
    (SE.encSchemeCircuit C).length ≤ 40 * (C.1 + C.2.size + 1) ^ 2 := by
  let n := C.1 + C.2.size
  have hgates := length_encList_le (Circuit.encGate SE.encSchemeGate) C.2.code.1 (gateCode_width C)
  rw [Circuit.length_code_fst] at hgates
  have hout : ∀ wire ∈ C.2.code.2, (encNat wire).length ≤ n := by
    intro wire hwire
    rw [Circuit.code] at hwire
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwire
    exact (length_encNat_le_val _).trans (Wire.toNat_lt _).le
  have houtput := length_encList_le encNat C.2.code.2 hout
  have hcount : C.2.code.2.length = 1 := by simp [Circuit.code]
  rw [hcount] at houtput
  have hmul : C.2.size * (2 * (4 * n + 7) + 1) ≤ n * (2 * (4 * n + 7) + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  change (Circuit.encCircuit SE.encSchemeGate 1 C).length ≤ 40 * (n + 1) ^ 2
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd,
    encUnary_apply, List.length_replicate]
  dsimp only
  exact (by
    change (encList (Circuit.encGate SE.encSchemeGate) C.2.code.1).length ≤
      C.2.size * (2 * (4 * n + 7) + 1) at hgates
    have hlo : C.1 ≤ n := Nat.le_add_right _ _
    nlinarith only [hlo, houtput, hgates.trans hmul, Nat.zero_le n])

def EvalPrefixSupported (P : SE.PrimeSampler) : Set SE.ClosedEvalInput :=
  {a | SE.ClosedEvalKeySupported P a.1 a.2.1 ∧ a.2.2.2.length ≤ a.2.2.1.1 ∧
    ∀ c ∈ a.2.2.2, c.length ≤ SE.closedEvalPrefix a.1}

def evalPrefixSize (a : SE.ClosedEvalInput) : ℕ := a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1

/-- The restricted input pays for just the supported evaluation key, circuit, and supplied
ciphertext prefixes. This lets one strict machine realize both clocks in Section 11. -/
theorem evalPrefixEncoding_le :
    ∃ Q : Polynomial ℕ, ∀ (P : SE.PrimeSampler) (a : SE.ClosedEvalInput),
      a ∈ EvalPrefixSupported P → (SE.encClosedEvalInput a).length ≤ Q.eval (evalPrefixSize a) := by
  open Polynomial in
  obtain ⟨p, hp⟩ := closedEvalKey_length
  obtain ⟨w, hw⟩ := closedEvalPrefix_polyTime.exists_polynomial_eval_length_le Polynomial.X
  let Q : Polynomial ℕ := 2 * Polynomial.X + 2 * p + 80 * Polynomial.X ^ 2 +
    Polynomial.X * (2 * w + 1) + 3
  refine ⟨Q, fun P a ha => ?_⟩
  rcases a with ⟨lam, evk, C, cs⟩
  let n := evalPrefixSize (lam, evk, C, cs)
  have hLam : lam ≤ n := by dsimp only [n, evalPrefixSize]; omega
  have hArity : C.1 ≤ n := by dsimp only [n, evalPrefixSize]; omega
  have hCirc : C.1 + C.2.size + 1 ≤ n := by dsimp only [n, evalPrefixSize]; omega
  have hK := (hp P lam evk ha.1).trans (Polynomial.eval_mono p hLam)
  have hW : SE.closedEvalPrefix lam ≤ w.eval lam := by
    simpa only [encUnary_apply, List.length_replicate, Polynomial.eval_X] using hw lam
  have hC := (schemeEncoding_length_le C).trans (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hCirc _))
  have hWords : (encList encBits cs).length ≤ n * (2 * w.eval n + 1) := by
    exact (length_encList_le encBits cs (fun c hc => (ha.2.2 c hc).trans
      (hW.trans (Polynomial.eval_mono w hLam)))).trans
      (Nat.mul_le_mul_right _ (ha.2.1.trans hArity))
  change ((SE.encClosedEvalInput (lam, evk, C, cs)).length) ≤ Q.eval n
  simp only [SE.encClosedEvalInput, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  omega

/-- Convert the whole-input strict evaluator certificate into both of the frozen clock
clauses, by retaining the same halting schedule on the restricted inputs. -/
theorem closedEval_clocks_of_ppt
    (he : IsPPTOn SE.encClosedEvalInput encBits
      (fun a => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run)) :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      let ev := fun a : SE.ClosedEvalInput => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run
      TimedOn SE.encClosedEvalInput encBits ev
        (fun _ : Unit => Set.univ) (fun _ a => p.eval (SE.encClosedEvalInput a).length) ∧
      TimedOn SE.encClosedEvalInput encBits ev
        (fun _ : Unit => EvalPrefixSupported P) (fun _ a => p.eval (evalPrefixSize a)) := by
  obtain ⟨T, ht, hT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp he
  obtain ⟨P, hp⟩ := ht.exists_polynomial
  obtain ⟨Q, hq⟩ := evalPrefixEncoding_le
  refine ⟨P + P.comp Q, fun S => ⟨⟨T, hT, fun _ a _ => ?_⟩, ⟨T, hT, fun _ a ha => ?_⟩⟩⟩
  · change T a ≤ (P + P.comp Q).eval (SE.encClosedEvalInput a).length
    rw [Polynomial.eval_add]
    exact (hp a).trans (Nat.le_add_right _ _)
  · change T a ≤ (P + P.comp Q).eval (evalPrefixSize a)
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    exact ((hp a).trans (Polynomial.eval_mono P (hq S a ha))).trans (Nat.le_add_left _ _)

end LevelledHE.Lib.SEClosed

end
