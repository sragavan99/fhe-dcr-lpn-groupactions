module

public import LevelledHE.Defs.G.ClosedCorrectness

@[expose] public section

namespace LevelledHE.Statements

open G Cslib Cslib.Probability Filter

/-- `lem:g-closed-good`, paper-v3 g_cycle.tex at 42f397fa.
The bad-key probability is at most `f + 2^(-b²)`. The adjacent good-ciphertext paragraph
applies to every supported fresh output and to deterministic decryption of either good format. -/
def lem_g_closed_good : Prop :=
  ∀ F : ActionFamily, ∀ᶠ lam : ℕ in atTop,
    let p := G.params lam
    let law := ProbComp.eval (closedKeyGenWitness F p)
    P2.closedEventProbability law (fun
      | none => True
      | some key => ¬ key.Good F) ≤ closedKeyError F p ∧
    ∀ (D : G.GroupAction p.b) (key : ClosedKey p), key.GoodFor F D →
      let keys := closedKeyWords (some key)
      (∀ bit ct, ct ∈ (ProbComp.eval (closedEnc F p keys.publicKey bit)).support →
        key.GoodCiphertext D ct bit) ∧
      ∀ ct bit, key.GoodCiphertext D ct bit → closedDec F p keys.secretKey ct = bit

end LevelledHE.Statements
