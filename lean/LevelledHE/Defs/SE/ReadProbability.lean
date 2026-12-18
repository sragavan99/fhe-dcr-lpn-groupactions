module

public import LevelledHE.Defs.SE.Transition
public import Cslib.Probability.PMF

/-!
# Adaptive short-exponent reads

Each read uses fresh range samples. Decisions about the next read use the strict prefix of
finished reads.
-/

@[expose] public section

namespace LevelledHE.SE

/-- The fixed exact-coin bound in `lem:se-interval`. -/
noncomputable def readFailureBound (π : TransitionParams) (r : ℕ) : ℝ :=
  2 * Real.exp (-2 * ((π.W r : ℝ) - ((r : ℝ) - 1) / 2) ^ 2 /
    ((π.ell : ℝ) * (r : ℝ) ^ 2))

/-- An adaptive computation with at most `m` reads. After seeing earlier coins, it specifies the
next pair and primes, or skips that round. -/
structure ReadStrategy (π : TransitionParams) (N m : ℕ) where
  next : Fin m → List ((r : π.R) × ReadCoins π r) →
    Option ({c : Pair // PairInRange N c} × π.P × π.R)

/-- Run an adaptive read strategy and return whether some interval event failed. The exponent
of each round and the modulus are fixed before the computation. -/
def ReadStrategy.fails {π : TransitionParams} {N m : ℕ} (S : ReadStrategy π N m)
    (exponent : Fin m → ℕ) : DrawComp Bool := do
  let initial : List ((r : π.R) × ReadCoins π r) × Bool := ([], false)
  let (_, failed) ← (List.finRange m).foldlM (init := initial) fun (history, failed) k => do
    match S.next k history with
    | none => pure (history, failed)
    | some (c, P, r) =>
      let coins ← drawReadCoins π r
      let value := liftedValue r (checksumWeights π N c.val P) coins (truePoint (exponent k))
      pure (history ++ [⟨r, coins⟩], failed || decide ((π.W r : ℤ) < |value|))
  pure failed

end LevelledHE.SE

end
