module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Lib.FHE.ClosedKeyFormat

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Probability

/-- The Paillier re-randomization after rescaling the derived bit ciphertext. -/
def rerandomizeDerived (N c υ : ℕ) : ℕ :=
  ((c : ZMod (N ^ 2)) ^ (N - 2) * (υ : ZMod (N ^ 2)) ^ N).val

/-- Read the transition data and final challenge of a key-cycle word. -/
noncomputable def readCycleInput (π : TransitionParams) (word : List Bool) : TransitionData × ℕ :=
  let width := 4 * π.t
  (Lib.FHE.readClosedTransition π (word.take (word.length - width)),
    natOfBits (word.drop (word.length - width)))

/-- Derive the exponent ciphertexts using fresh lift coins and independent unit draws. -/
noncomputable def drawBitVector {π : TransitionParams} (pub : TransitionPublic π) :
    DrawComp (Fin (4 * π.t) → ℕ) := do
  let derived ← drawDerivedBits pub
  let units ← (List.finRange (4 * π.t)).mapM fun _ => drawUnit π.t pub.N
  pure (fun i => rerandomizeDerived pub.N (derived.getD i.val 0) (units.getD i.val 1))

/-- The single EXB input in the linear reduction. -/
noncomputable def drawLinearInput {π : TransitionParams} (pub : TransitionPublic π)
    (challenge : ℕ) : DrawComp (List Bool) := do
  let ciphertexts ← drawBitVector pub
  pure (encExponentCiphertextView π.t ⟨pub.N, ciphertexts, challenge⟩)

/-- The original challenge, a fresh independent test challenge, and its hidden bit. -/
noncomputable def drawQuadraticInputs {π : TransitionParams} (pub : TransitionPublic π)
    (challenge : ℕ) : DrawComp (List Bool × List Bool × Bool) := do
  let ciphertexts ← drawBitVector pub
  let coin ← drawBits 1
  let b := decide (coin = 1)
  let testChallenge ← drawCleanBit π.t pub.N b
  pure (encExponentCiphertextView π.t ⟨pub.N, ciphertexts, challenge⟩,
    encExponentCiphertextView π.t ⟨pub.N, ciphertexts, testChallenge⟩, b)

/-- The one-call reduction at one decoded key-cycle input. -/
noncomputable def linearTest {π : TransitionParams} (test : List Bool → ProbComp Bool)
    (input : TransitionData × ℕ) : ProbComp Bool := do
  let word ← (drawLinearInput (input.1.toPublic π) input.2).run
  test word

/-- The two-call reduction at one decoded key-cycle input, with separate adversary coins. -/
noncomputable def quadraticTest {π : TransitionParams} (test : List Bool → ProbComp Bool)
    (input : TransitionData × ℕ) : ProbComp Bool := do
  let (word, testWord, b) ← (drawQuadraticInputs (input.1.toPublic π) input.2).run
  let answer ← test word
  let guess ← test testWord
  pure (if guess = b then answer else !answer)

end LevelledHE.Lib.KDM

end
