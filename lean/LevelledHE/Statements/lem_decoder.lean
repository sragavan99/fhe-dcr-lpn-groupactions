module

public import LevelledHE.Defs.AppCircuit

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits LevelledHE Turing.MultiTapeTM

/-- `lem:decoder`, paper-v2 app_circuit.tex at f8b6d4a6. For `t ≥ 64`, a modulus `N`,
and a list `c ∈ [0,N²)^{4t}`, the decoder gadget computes `dec_{N,c}` on `4t` bits. Its depth is at
most `8⌈log(64(t+1))⌉³` and its gate count at most `17tΛ³`, where `Λ = 16t² + 1`. The uniform
generator takes unary `t` and binary `N` and `c`, and its output code includes two fixed constant
wires along with the `4t` data inputs. On valid inputs the encoded length is polynomial in `t`. -/
def lem_decoder : Prop :=
  ∃ decoder : (p : ℕ × ℕ × List ℕ) → NandCircuit (4 * p.1) 1,
    ComputableInPolyTime (fun p => (⟨4 * p.1 + 2, decoder p⟩ : Σ n, Circuit nandSignature n 1))
      encDecoderInput encNandCircuit ∧
    ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : List ℕ, IsDecList t N c →
      (decoder (t, N, c)).depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 ∧
      (decoder (t, N, c)).size ≤ 17 * t * paramΛ t ^ 3 ∧
      ∀ x : Fin (4 * t) → Bool, (decoder (t, N, c)).eval x 0 = dec t N c x

end LevelledHE.Statements

end
