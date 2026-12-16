module

public import LevelledHE.Defs.Cycle
public import LevelledHE.Defs.FHE
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- `thm:p1-fhe`, paper-v2 intro.tex at f8b6d4a6. At the exponents and template of
`thm:p1-levelled`, the key-cycle assumption gives public-key fully homomorphic encryption for Boolean
circuits, with adaptive multi-hop correctness and nonuniform IND-CPA security with the evaluation
key public. The public key carries the evaluation key, and KeyGen takes only the security
parameter. The length bound covers every evaluation output regardless of the circuit, its number
of inputs and prior requests. Its constant is absolute (L20); its threshold may depend on the
template. The security assumption is `asm:cycle` alone. -/
def thm_p1_fhe : Prop :=
  ∃ B : ℝ,
  ∀ εD εL δ : ℝ, 0 < εD → 0 < εL → 0 < δ → δ < 1 → (1 - δ) / 2 < min εD εL →
    ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
      ∀ α δ' : ℚ, IsTemplate εD δ εL α θ δ' → KeyCycleAssumption α θ δ' →
        ∃ (E : Homomorphic.Scheme) (ciphertextWidth : ℕ → ℕ),
          IsFHE E ciphertextWidth ∧ MultiHopCorrect E ∧
          Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool E.keyGen E.encrypt ∧
          ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
            (ciphertextWidth lam : ℝ) ≤ B * Real.logb 2 lam ^ ((θ : ℝ) + 2)

end LevelledHE.Statements

end
