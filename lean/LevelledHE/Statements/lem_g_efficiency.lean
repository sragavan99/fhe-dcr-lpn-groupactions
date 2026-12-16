module

public import LevelledHE.Defs.G.LevelledEfficiency

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.G

/-- `lem:g-efficiency`, paper-v3 g_levelled.tex at 42f397fa. One polynomial serves all
security parameters, depth bounds and circuit sizes. Under D5 and L60 (reading 2), the
KeyGen tape clock is polynomial in `(L+1)(λ+1)` and may grow superlinearly in `L`.
The key length bounds retain their factors of `1` for the public key and `L+1` for
the evaluation key. The sharp Enc and Dec clocks are polynomial in `λ` on supported
public and secret keys respectively, with arbitrary ciphertexts for Dec. The sharp Eval
bound in `λ + L + |C|` uses a supported evaluation key, an encoded circuit and
format-sized operands of the correct count.
The theorem-level Dec and Eval clocks on supported keys include the whole input encoding,
allowing a bound that grows with an oversized ciphertext or operands. Partial (L25).
The machine certificates charge the uniform procedure builder, controller, registers
and operations. Every output contains exactly `ν` lanes with the stated asymptotic bit length. -/
def lem_g_efficiency : Prop :=
  ∃ B : ℝ, 0 < B ∧
    LevelledWidthBound B (fun lam => levelledOutputWidth (G.params lam)) ∧
    ∀ F : ActionFamily, LevelledEfficiency F ∧ LevelledOperationBound F ∧ LevelledOutputFormat F

end LevelledHE.Statements
