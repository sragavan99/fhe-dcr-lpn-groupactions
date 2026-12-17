module

public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Defs.SE.Pairs

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE

/-- `lem:se-message-shift`, short-exponent write-up s2_assumption.tex at a7d4e8d8.
At a supported length the real-side identity holds pointwise. On the random side
the law of the message residue `a` conditional on `(N,g,h,A₀,s,ζ)` must be uniform
on `[0,N)`. The joint atom equation expresses this conditioning. -/
def lem_se_message_shift : Prop :=
  let shift (N B mu : ℕ) :=
    ((B : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ mu).val
  ∀ (P : PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ), 1 ≤ ell → tOf ell ∈ P.lengths →
    (∀ (N g x rho : ℕ) (message : ZMod N),
      (N, g, x) ∈ (seddhSetup P tOf ell).support → rho < N ^ 2 →
      let (A, B) := seddhRealPairAt N g x rho
      (A, shift N B message.val) =
        encryptPair N g (publicPower N g x) (message.val : ℤ) rho) ∧
    (∀ (ζ : Type) (message : (N : ℕ) → ℕ → ℕ → ζ → ZMod N),
      let base : PMF (ℕ × ℕ × ℕ × ℕ × ℕ) :=
        (seddhSetup P tOf ell).bind fun (N, g, x) =>
          (uniformRange (N ^ 2)).bind fun rhoPrime =>
            (uniformRange (N ^ 2)).map fun s =>
              (N, g, publicPower N g x, publicPower N g rhoPrime, s)
      ∀ joint : PMF ((ℕ × ℕ × ℕ × ℕ × ℕ) × ζ × ℕ),
        joint.map Prod.fst = base →
        (∀ W z a, joint (W, z, a) =
          (joint.map fun (w, z, _) => (w, z)) (W, z) * uniformRange W.1 a) →
        let view (W : ℕ × ℕ × ℕ × ℕ × ℕ) (z : ζ) (a : ℕ) :=
          let (N, g, h, A, s) := W
          let B := ((g : ZMod (N ^ 2)) ^ s * (1 + (N : ZMod (N ^ 2))) ^ a).val
          (N, g, h, A, B, z)
        joint.map (fun (W, z, a) =>
          let (N, g, h, A, B, _) := view W z a
          (N, g, h, A, shift N B (message N g h z).val, z)) =
        joint.map (fun (W, z, a) => view W z a))

end LevelledHE.Statements

end
