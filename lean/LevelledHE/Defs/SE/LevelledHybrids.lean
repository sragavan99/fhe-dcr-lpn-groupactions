module

public import LevelledHE.Defs.SE.LevelledKeys
public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- A pair position names the challenge or a dictionary entry of the table leaving a key index. -/
inductive ChainPosition where
  | challenge
  | table (source entry : ℕ)
  deriving DecidableEq

/-- The challenge followed by the tables in increasing key index and dictionary order. -/
def chainPositions (J M : ℕ) : List ChainPosition :=
  .challenge :: (List.range (M - 1)).flatMap fun k => (List.range J).map (.table k)

/-- The key index under which the pair is encrypted. -/
def ChainPosition.keyIndex : ChainPosition → ℕ
  | .challenge => 0
  | .table k _ => k + 1

/-- The challenge plaintext or the designated monomial of the source exponent. -/
def ChainPosition.plaintext {ell : ℕ} (dictionary : List (Finset (Fin ell))) (N : ℕ) (b : Bool)
    (exponents : List ℕ) : ChainPosition → ℕ
  | .challenge => (N / 2) * b.toNat
  | .table k i => monomialValue (exponents.getD k 0) (dictionary.getD i ∅)

/-- The public key, evaluation key and challenge words of the levelled scheme. -/
abbrev LevelledView : Type := List Bool × List Bool × List Bool

/-- Reassemble a view from its public powers and pairs in chain order. -/
def assembleChainView (p : SchemeParams) (L N g : ℕ) (powers : List ℕ)
    (pairs : List Pair) : LevelledView :=
  let transitions := (List.range (p.M L - 1)).map fun k =>
    (pairs.drop (1 + k * p.J)).take p.J
  (publicKeyWord p.t ⟨N, g, powers.headD 0⟩,
    evalKeyWord p.t ⟨L, N, g, powers, transitions⟩,
    pairWord p.t (pairs.headD (0, 0)))

/-- Sample the view at a given modulus and base, retaining the first `cut` pairs in chain order.
Each honest position draws its own randomizer. A replaced position draws two exponents in
`[0,N²)` and one residue in `[0,N)`. The exact and capped views supply their own draw operations. -/
def sampleChain {m : Type → Type} [Monad m] (p : SchemeParams) (L cut : ℕ) (b : Bool)
    (dictionary : List (Finset (Fin p.ell))) (N g : ℕ)
    (drawExponent : m ℕ) (drawBelow : ℕ → m ℕ) : m LevelledView := do
  let exponents ← (List.range (p.M L)).mapM fun _ => drawExponent
  let powers := exponents.map (publicPower N g)
  let pairs ← (chainPositions p.J (p.M L)).zipIdx.mapM fun (pos, i) => do
    if i < cut then
      let rho ← drawBelow (N ^ 2)
      let μ := pos.plaintext dictionary N b exponents
      pure (encryptPair N g (powers.getD pos.keyIndex 0) μ rho)
    else
      let rhoPrime ← drawBelow (N ^ 2)
      let s ← drawBelow (N ^ 2)
      let a ← drawBelow N
      pure (seddhRandomPairAt N g rhoPrime s a)
  pure (assembleChainView p L N g powers pairs)

/-- Assemble the full honest view in chain order once setup has returned. -/
def chainViewFromSetup (p : SchemeParams) (L : ℕ) (b : Bool)
    (setup : Option (ℕ × ℕ)) : DrawComp LevelledView :=
  match setup with
  | none => pure (LevelledKeys.dummy.pk, LevelledKeys.dummy.evk, List.replicate (8 * p.t) false)
  | some (N, g) =>
    sampleChain p L (p.U L) b (dictionaryList p.toTransitionParams) N g (drawBits p.ell) (drawRange p.t)

/-- The full honest view in chain order, with the actual setup and capped draws. -/
noncomputable def chainViewAt (P : PrimeSampler) (p : SchemeParams) (L : ℕ) (b : Bool) :
    ProbComp LevelledView := do
  let setup ← drawModulusAndBase P p.t
  (chainViewFromSetup p L b setup).run

/-- The same continuation with the conditional modulus law and exact unit and range draws. -/
noncomputable def exactChainViewAt (P : PrimeSampler) (p : SchemeParams) (L : ℕ) (b : Bool) :
    PMF LevelledView :=
  (exactSetupLaw P p.t).bind fun (N, gamma) =>
    (chainViewFromSetup p L b (some (N, baseFromSeed N gamma))).exactEval

/-- The ordinary public-view width, with the three paper words concatenated. -/
def levelledViewWidth (p : SchemeParams) (L : ℕ) : ℕ :=
  1 + 12 * p.t + evalKeyWidth p L + 8 * p.t

/-- Write the three words in paper order and pad with zeroes on the right to the given width. -/
def encLevelledView (width : ℕ) (v : LevelledView) : List Bool :=
  let word := v.1 ++ v.2.1 ++ v.2.2
  word ++ List.replicate (width - word.length) false

/-- The actual fixed-bit experiment, with the dummy view padded to ordinary length and
with the one-bit clear view at failed tests. -/
noncomputable def levelledViewLaw (P : PrimeSampler) (lam L : ℕ) (b : Bool) : PMF (List Bool) :=
  let width := if paramsTestsPass lam then levelledViewWidth (params lam) L else 1
  (ProbComp.eval (levelledView P lam L b)).map (encLevelledView width)

/-- The exact hybrid conditional on the sampled modulus and base seed. -/
noncomputable def levelledHybridAt (p : SchemeParams) (L : ℕ) (b : Bool)
    (cut N gamma : ℕ) : PMF (List Bool) :=
  (sampleChain p L cut b (dictionaryList p.toTransitionParams) N (baseFromSeed N gamma)
    (uniformRange (2 ^ p.ell)) uniformRange).map (encLevelledView (levelledViewWidth p L))

open Classical in
/-- `def:se-hybrids`, short-exponent write-up s10_security.tex at a7d4e8d8.
When the tests pass and `t` belongs to the sampler's domain, draw the two primes from
its law conditional on success and distinctness, and draw the unit seed uniformly.
Keep the prefix of length `cut` and replace the suffix with draws from the random law of
`asm:se-ddh` that are independent given the common modulus and base. The one-bit point
mass totalizes the law outside the write-up's regime. -/
noncomputable def levelledHybridLaw (P : PrimeSampler) (lam L : ℕ) (b : Bool) (cut : ℕ) :
    PMF (List Bool) :=
  let p := params lam
  if paramsTestsPass lam ∧ p.t ∈ P.lengths then
    (exactSetupLaw P p.t).bind fun (N, gamma) => levelledHybridAt p L b cut N gamma
  else PMF.pure [b]

/-- `def:se-hybrids`, short-exponent write-up s10_security.tex at a7d4e8d8.
The ideal view keeps every pair and uses the exact setup and interval draws. -/
noncomputable def idealLevelledView (P : PrimeSampler) (lam L : ℕ) (b : Bool) : PMF (List Bool) :=
  levelledHybridLaw P lam L b ((params lam).U L)

/-- A single capped range draw has error at most `2^(-t²)`. -/
noncomputable def rangeDrawError (t : ℕ) : ℝ := (2 : ℝ) ^ (-((t : ℝ) ^ 2))

/-- The D1 fixed-pair advantage for the actual capped key and encryption programs. -/
noncomputable def levelledAdvantage (P : PrimeSampler) (A : AdvisedTest) (lam L : ℕ)
    (advice : List Bool) : ℝ≥0 :=
  A.advantage lam advice (levelledViewLaw P lam L false) (levelledViewLaw P lam L true)

/-- A single machine has a common polynomial bound on its advice length and running time
on the actual levelled views at the prescribed depth. -/
def PolynomialLevelledTest (P : PrimeSampler) (A : AdvisedTest) (L : ℕ → ℕ)
    (advice : ℕ → List Bool) : Prop :=
  ∃ p : Polynomial ℕ, ∀ lam,
    A.SizeAtMostOn lam (advice lam)
      ((levelledViewLaw P lam (L lam) false).support ∪ (levelledViewLaw P lam (L lam) true).support)
      (p.eval lam : ℕ)

/-- The fixed-bit bounds of the levelled security theorem and the headline, against one advised
machine per adversary family. The explicit exponential estimates apply eventually. -/
def LevelledSecurityBounds (P : PrimeSampler) (eps : ℝ) : Prop :=
  ∀ (L : ℕ → ℕ), PolynomiallyBounded L →
    ∀ (A : AdvisedTest) (advice : ℕ → List Bool), PolynomialLevelledTest P A L advice →
      let advantage lam := levelledAdvantage P A lam (L lam) (advice lam)
      let primeLoss lam := 4 * P.delta (params lam).t + 2 * P.epsilon (params lam).t
      let expBound lam : ℝ := (2 : ℝ) ^ (-seddhExponent eps (params lam).ell / 3)
      (∃ err : ℕ → ℝ≥0, Negligible err ∧
        ∀ lam, (params lam).t ∈ P.lengths →
          (advantage lam : ℝ) ≤ primeLoss lam + err lam) ∧
      (∀ᶠ lam : ℕ in Filter.atTop, (advantage lam : ℝ) ≤ primeLoss lam + expBound lam) ∧
      (P.IsUniform → Negligible advantage ∧
        ∀ᶠ lam : ℕ in Filter.atTop, (advantage lam : ℝ) ≤ expBound lam)

end LevelledHE.SE

end
