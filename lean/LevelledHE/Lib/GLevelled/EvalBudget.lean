module

public import LevelledHE.Defs.G.LevelledEfficiency
public import LevelledHE.Lib.GLevelled.KeyWidths
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Cslib.Circuits Cslib.Encoding G
open Turing.MultiTapeTM (encUnary encUnary_apply length_encList_le)

private theorem length_encNat_le_val (n : ℕ) : (encNat n).length ≤ n := by
  change n.bits.length ≤ n
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le_self n

private theorem gateCode_width (C : P2.BooleanCircuit) (gate : NandOp × List ℕ)
    (hgate : gate ∈ C.2.code.1) : ((Circuit.encGate encNandOp) gate).length ≤ 4 * C.size + 3 := by
  change gate ∈ C.2.program.code at hgate
  rw [Cslib.Circuits.Program.code_eq_ofFn_lines] at hgate
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hgate
  let line := C.2.program.lines j
  change ((Circuit.encGate encNandOp) line.code).length ≤ _
  have hw : ∀ wire ∈ line.code.2, (encNat wire).length ≤ C.size := by
    intro wire hwire
    rw [Line.code] at hwire
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwire
    exact (length_encNat_le_val _).trans (Wire.toNat_lt _).le
  have hlength := length_encList_le encNat line.code.2 hw
  have hcount : line.code.2.length = 2 := by
    rw [Line.length_code_snd]
  rw [hcount] at hlength
  rw [Circuit.encGate, length_encProd]
  change 2 * 0 + 1 + _ ≤ _
  omega

/-- The canonical encoding is bounded by a fixed quadratic in the native circuit size. -/
theorem booleanCircuit_encoding_length_le (C : P2.BooleanCircuit) :
    (P2.BooleanCircuit.enc C).length ≤ 32 * (C.size + 1)^2 := by
  let n := C.size
  have hgates := length_encList_le (Circuit.encGate encNandOp) C.2.code.1 (gateCode_width C)
  rw [Circuit.length_code_fst] at hgates
  have hout : ∀ wire ∈ C.2.code.2, (encNat wire).length ≤ n := by
    intro wire hwire
    rw [Circuit.code] at hwire
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwire
    exact (length_encNat_le_val _).trans (Wire.toNat_lt _).le
  have houtput := length_encList_le encNat C.2.code.2 hout
  have hcount : C.2.code.2.length = 1 := by simp [Circuit.code]
  rw [hcount] at houtput
  have hsize : C.1 + C.2.size = n := rfl
  change (Circuit.encCircuit encNandOp 1 C).length ≤ _
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd,
    encUnary_apply, List.length_replicate]
  dsimp only
  have hmul : C.2.size * (2 * (4 * n + 3) + 1) ≤ n * (2 * (4 * n + 3) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  change (encList (Circuit.encGate encNandOp) C.2.code.1).length ≤
    C.2.size * (2 * (4 * n + 3) + 1) at hgates
  change 2 * C.1 + 1 + (2 * (encList (Circuit.encGate encNandOp) C.2.code.1).length + 1 +
    (encList encNat C.2.code.2).length) ≤ 32 * (n + 1) ^ 2
  nlinarith only [hsize, houtput, hgates.trans hmul, Nat.zero_le n, Nat.zero_le C.2.size]

private theorem levelledEvalInput_length (F : ActionFamily) :
    ∃ Q : Polynomial ℕ, ∀ (index : ℕ × P2.BooleanCircuit) (x : QuantumEvalInput),
      x ∈ LevelledEvalDomain F index →
      (encQuantumEvalInput x).length ≤ Q.eval (x.lam + index.1 + index.2.size) := by
  obtain ⟨P, hkeyWidth⟩ := levelledKeyLaw_widths F
  have hp := F.pointSize.comp Lib.GSetup.params_b_polynomiallyBounded
  obtain ⟨W, hpointWidth⟩ := hp.exists_polynomial_le
  let lengthBound (n : ℕ) := 2 * n + 4 * ((n + 1) * P.eval n) +
    8 * (32 * (n + 1) ^ 2) + n * (4 * W.eval n + 1) + 7
  have hlength : PolynomiallyBounded lengthBound := by
    have hp' := PolynomiallyBounded.polynomial_eval P
    have hw' := PolynomiallyBounded.polynomial_eval W
    dsimp only [lengthBound]
    fun_prop
  obtain ⟨Q, hQ⟩ := hlength.exists_polynomial_le
  refine ⟨Q, fun index x hx => ?_⟩
  let n := x.lam + index.1 + index.2.size
  obtain ⟨⟨keys, hk, hkey⟩, hCircuit, hArity, hWidths⟩ := hx
  have hLam : x.lam ≤ n := by dsimp only [n]; omega
  have hCircuitSize : index.2.size ≤ n := by dsimp only [n]; omega
  have hDepth : index.1 ≤ n := by dsimp only [n]; omega
  have hkeyLen : x.evalKey.length ≤ (n + 1) * P.eval n := by
    rw [← hkey]
    exact (hkeyWidth x.lam index.1 keys hk).2.1.trans <|
      Nat.mul_le_mul (Nat.succ_le_succ hDepth) (Polynomial.eval_mono P hLam)
  have hcircuitLen : x.circuit.length ≤ 32 * (n + 1)^2 := by
    rw [hCircuit]
    exact (booleanCircuit_encoding_length_le _).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hCircuitSize) _)
  have hwordLen : ∀ w ∈ x.ciphertexts, (encBits w).length ≤ 2 * W.eval n := by
    intro w hw
    change w.length ≤ _
    exact (hWidths w hw).trans <|
      Nat.mul_le_mul_left _ ((hpointWidth x.lam).2.trans (Polynomial.eval_mono W hLam))
  have hctsLen := length_encList_le encBits x.ciphertexts hwordLen
  rw [hArity] at hctsLen
  have hctsLen' : (encList encBits x.ciphertexts).length ≤ n * (4 * W.eval n + 1) := by
    refine hctsLen.trans ?_
    simp only [← Nat.mul_assoc, show 2 * 2 = 4 by rfl]
    exact Nat.mul_le_mul_right _ (show index.2.1 ≤ n from (Nat.le_add_right _ _).trans hCircuitSize)
  refine Nat.le_trans ?_ (hQ n).2
  change ((encProd encUnary (encProd encBits (encProd encBits (encList encBits))))
    (x.lam, x.evalKey, x.circuit, x.ciphertexts)).length ≤ _
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, id_eq, lengthBound]
  omega

/-- A polynomial evaluator clock in the input encoding length gives the sharp clock on
formatted keys, circuit and ciphertexts. Both clocks use the same builder and controller. -/
theorem levelledEval_sharp_of_whole {F : ActionFamily} (h : (levelledScheme F).EvalEfficient) :
    ∃ P : Polynomial ℕ, (levelledScheme F).EvalWorkBoundOn (LevelledEvalDomain F)
      (fun index x => P.eval (x.lam + index.1 + index.2.size)) := by
  obtain ⟨P, desc, qubits, ctl, bt, bs, ct, mt, ms, hBuild, hControl, hWork⟩ := h
  obtain ⟨Q, hLen⟩ := levelledEvalInput_length F
  refine ⟨P.comp Q, desc, qubits, ctl, bt, bs, ct, mt, ms, hBuild, hControl, ?_⟩
  intro index x hx
  obtain ⟨hOnly, hQubits, hTime, hCommand⟩ := hWork (x.lam, index.1) x ⟨rfl, hx.1⟩
  refine ⟨hOnly, hQubits, hTime.trans ?_, hCommand⟩
  change P.eval (encQuantumEvalInput x).length ≤ (P.comp Q).eval _
  rw [Polynomial.eval_comp]
  exact Polynomial.eval_mono P (hLen index x hx)

end LevelledHE.Lib.GLevelled
end
