module

public import LevelledHE.Defs.Closed

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:decode-dq`, paper-v2 p1_cycle.tex at f8b6d4a6. The public
powers from the adjusted operand `c' = [c^[Q⁻¹]_N]_{N²}` are a decoder list. On a unit with
plaintext `μ`, the product selected by the bits of `D^(Q)_N` is positive, within the decoder's
width bound, and congruent to `1 + N μ` modulo `N²`. Its decoder returns the decoded bit of
the original operand. -/
def lem_decode_dq : Prop :=
  ∀ (α θ δ' : ℚ) (lam : ℕ), SetupTests α θ δ' lam →
    let π := (params α θ δ' lam).toTransitionParams
    ∀ key : TransitionKey π, key.IsClosed →
    ∀ c : ℕ,
      let N := key.pub.N
      let cs := closedDecodePowers π.t N π.Q c
      let x := exponentBits π N
      let X := selectedProduct π.t cs x
      IsDecList π.t N cs ∧
        (∀ μ : ℕ, IsUnit (c : ZMod (N ^ 2)) → IsPlaintext N (c : ZMod (N ^ 2)) μ →
          0 < X ∧ X < 2 ^ (16 * π.t ^ 2) ∧ X ≡ 1 + N * μ [MOD N ^ 2] ∧
          LevelledHE.dec π.t N cs x = decodedBit N (c : ZMod (N ^ 2)))

end LevelledHE.Statements

end
