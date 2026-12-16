module

public import LevelledHE.Defs.G.ClosedEfficiency
public import LevelledHE.Lib.GClosed.KeyWidths
public import LevelledHE.Lib.GLevelled.EvalBudget
public import LevelledHE.Lib.GSetupAlt.DecMachine
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE.Lib.GClosed

open Cslib Cslib.Encoding G Lib.GLevelled
open Turing.MultiTapeTM (encUnary encUnary_apply length_encList_le PolyBounded)

private theorem closedOutputWidth_polynomiallyBounded :
    PolynomiallyBounded (fun lam => closedEvalWidth (G.params lam)) := by
  have h : PolyBounded (fun lam : ℕ => lam) (fun lam => levelledOutputWidth (G.params lam)) := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using
      Lib.GSetupAlt.levelledOutputWidth_unary.polyBounded_length
  obtain ⟨bound, hp, hb⟩ := h
  have hl : PolynomiallyBounded (fun lam => levelledOutputWidth (G.params lam)) :=
    hp.mono (Filter.Eventually.of_forall hb)
  exact (PolynomiallyBounded.const 1).add hl

private theorem closedEvalInput_length (F : ActionFamily) :
    ∃ Q : Polynomial ℕ, ∀ (C : P2.BooleanCircuit) (x : QuantumEvalInput), x ∈ ClosedEvalDomain F C →
      (encQuantumEvalInput x).length ≤ Q.eval (x.lam + C.size) := by
  obtain ⟨P, hkeys⟩ := closedKeyLaw_widths F
  have hpoint := F.pointSize.comp Lib.GSetup.params_b_polynomiallyBounded
  have hWidth : PolynomiallyBounded (fun lam =>
      1 + 2 * F.pointBits (G.params lam).b + closedEvalWidth (G.params lam)) :=
    ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 2).mul hpoint)).add
      closedOutputWidth_polynomiallyBounded
  obtain ⟨W, hW⟩ := hWidth.exists_polynomial_le
  let lengthBound (n : ℕ) := 2 * n + 4 * P.eval n + 8 * (32 * (n + 1) ^ 2) +
    n * (2 * W.eval n + 1) + 7
  have hlength : PolynomiallyBounded lengthBound := by
    have hp := PolynomiallyBounded.polynomial_eval P
    have hw := PolynomiallyBounded.polynomial_eval W
    unfold lengthBound
    fun_prop
  obtain ⟨Q, hQ⟩ := hlength.exists_polynomial_le
  refine ⟨Q, fun C x hx => ?_⟩
  let n := x.lam + C.size
  obtain ⟨hc, hCt, ⟨keys, hk, he⟩, hWidths⟩ := hx
  have hl : x.lam ≤ n := Nat.le_add_right _ _
  have hcs : C.size ≤ n := Nat.le_add_left _ _
  have hkey : x.evalKey.length ≤ P.eval n := by
    rw [← he]
    exact (le_max_left _ _ : keys.evalKey.length ≤ max keys.evalKey.length keys.secretKey.length).trans
      ((le_max_right _ _).trans ((hkeys x.lam keys hk).trans (Polynomial.eval_mono P hl)))
  have hCircuit : x.circuit.length ≤ 32 * (n + 1) ^ 2 := by
    rw [hc]
    exact (booleanCircuit_encoding_length_le C).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hcs) _)
  have hword : ∀ ct ∈ x.ciphertexts, (encBits ct).length ≤ W.eval n := by
    intro ct hct
    have hsum : max (1 + 2 * F.pointBits (G.params x.lam).b) (closedEvalWidth (G.params x.lam)) ≤
        1 + 2 * F.pointBits (G.params x.lam).b + closedEvalWidth (G.params x.lam) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    exact (hWidths ct hct).trans (hsum.trans ((hW x.lam).2.trans (Polynomial.eval_mono W hl)))
  have hctList := length_encList_le encBits x.ciphertexts hword
  rw [hCt] at hctList
  have hctSum : (encList encBits x.ciphertexts).length ≤ n * (2 * W.eval n + 1) :=
    hctList.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _ : C.1 ≤ C.size).trans hcs))
  refine Nat.le_trans ?_ (hQ n).2
  change ((encProd encUnary (encProd encBits (encProd encBits (encList encBits))))
    (x.lam, x.evalKey, x.circuit, x.ciphertexts)).length ≤ _
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, id_eq, lengthBound]
  omega

theorem closedEval_sharp_of_whole {F : ActionFamily} (h : (closedScheme F).EvalEfficient) :
    ∃ P : Polynomial ℕ, (closedScheme F).EvalWorkBoundOn (ClosedEvalDomain F)
      (fun C x => P.eval (x.lam + C.size)) := by
  obtain ⟨P, desc, qubits, ctl, bt, bs, ct, mt, ms, hBuild, hControl, hWork⟩ := h
  obtain ⟨Q, hLen⟩ := closedEvalInput_length F
  refine ⟨P.comp Q, desc, qubits, ctl, bt, bs, ct, mt, ms, hBuild, hControl, ?_⟩
  intro C x hx
  obtain ⟨hOnly, hQubits, hTime, hCommand⟩ := hWork (x.lam, ()) x ⟨rfl, hx.2.2.1⟩
  refine ⟨hOnly, hQubits, hTime.trans ?_, hCommand⟩
  change P.eval (encQuantumEvalInput x).length ≤ (P.comp Q).eval _
  rw [Polynomial.eval_comp]
  exact Polynomial.eval_mono P (hLen C x hx)

end LevelledHE.Lib.GClosed
end
