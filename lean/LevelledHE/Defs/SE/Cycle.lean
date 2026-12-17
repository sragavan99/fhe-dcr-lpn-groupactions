module

public import LevelledHE.Defs.SE.KeyWords
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- The public tuple of the exact self-loop game before encoding. -/
structure KeyCycleView where
  publicData : PublicData
  table : List Pair
  challenge : Pair

/-- The common exact setup and table law of both key-cycle forms. The prime, base-seed and
exponent draws are those of short-exponent DDH. Each row invokes a new uniform draw of an
integer in `[0,N²)`, and the challenge is drawn after the table. -/
noncomputable def keyCycleView (P : PrimeSampler) (π : TransitionParams)
    (challengeLaw : ℕ → ℕ → ℕ → PMF Pair) : PMF KeyCycleView := do
  let (N, g, x) ← seddhSetup P (fun _ => π.t) π.ell
  let h := publicPower N g x
  let table ← sampleTable π N g h x (uniformRange (N ^ 2))
  let challenge ← challengeLaw N g x
  pure ⟨⟨N, g, h⟩, table, challenge⟩

/-- The exact output is `N || g || h || T || C*`; each coordinate is a `4t`-bit word. -/
def encKeyCycleView (t : ℕ) (view : KeyCycleView) : List Bool :=
  publicResiduesWord t view.publicData ++ view.table.flatMap (pairWord t) ++ pairWord t view.challenge

/-- The input width of a key-cycle test at passing parameters. -/
def keyCycleViewWidth (t J : ℕ) : ℕ := 20 * t + 8 * t * J

/-- The same cycle tuple in big-endian words, with a `2t`-bit modulus and `4t`-bit residues. -/
def encKeyCycleBigEndian (t : ℕ) (view : KeyCycleView) : List Bool :=
  let residue (n : ℕ) := (writeBits (4 * t) n).reverse
  let pair (c : Pair) := residue c.1 ++ residue c.2
  (writeBits (2 * t) view.publicData.N).reverse ++ residue view.publicData.g ++
    residue view.publicData.h ++ view.table.flatMap pair ++ pair view.challenge

/-- The same dictionary as `dictionaryList`, ordered by the integer bit masks of its sets. -/
def keyCycleDictionaryByMask (π : TransitionParams) : List (Finset (Var π)) :=
  let mask (I : Finset (Var π)) := natOfBits (List.ofFn (indicatorPoint I))
  (dictionaryList π).insertionSort fun I I' => mask I ≤ mask I'

/-- The literal real-or-random challenge laws of `asm:se-cycle`. -/
noncomputable def keyCycleChallenge (z : Bool) (N g x : ℕ) : PMF Pair :=
  if z then seddhRandomPair N g else seddhRealPair N g x

/-- The challenge of `def:se-cycle-cpa`, with an independent randomizer in `[0,N²)`. -/
noncomputable def keyCycleCpaChallenge (b : Bool) (N g x : ℕ) : PMF Pair :=
  let h := publicPower N g x
  let μ := (N / 2) * b.toNat
  (uniformRange (N ^ 2)).map (encryptPair N g h (μ : ℤ))

/-- Both exact key-cycle games are defined where the tests pass and the sampler certifies
the prime length. -/
def KeyCycleDefined (P : PrimeSampler) (lam : ℕ) : Prop :=
  SetupTests lam ∧ (params lam).t ∈ P.lengths

/-- The exact encoded cycle for a choice of table parameters and challenge law. The two
challenge laws both give the empty word outside the game domain. -/
noncomputable def keyCycleGameWith (P : PrimeSampler) (lam : ℕ) (π : TransitionParams)
    (challengeLaw : ℕ → ℕ → ℕ → PMF Pair) : PMF (List Bool) := by
  classical
  exact if paramsTestsPass lam then
    if π.t ∈ P.lengths then (keyCycleView P π challengeLaw).map (encKeyCycleView π.t)
    else PMF.pure []
  else PMF.pure []

/-- `asm:se-cycle`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The real-or-random game draws the modulus from the sampler's distinct-success law. -/
noncomputable def keyCycleGame (P : PrimeSampler) (lam : ℕ) (z : Bool) : PMF (List Bool) :=
  keyCycleGameWith P lam (params lam).toTransitionParams (keyCycleChallenge z)

/-- `def:se-cycle-cpa`, short-exponent write-up s11_closed.tex at a7d4e8d8.
This uses the same game domain and replaces the exact challenge by a bit encryption. -/
noncomputable def keyCycleCpaGame (P : PrimeSampler) (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  keyCycleGameWith P lam (params lam).toTransitionParams (keyCycleCpaChallenge b)

/-- Fixed-challenge distinguishing advantage for the supplied encoded word laws. -/
noncomputable def wordAdvantage (X Y : PMF (List Bool)) (A : List Bool → ProbComp Bool) : ℝ≥0 :=
  Game.advantage (distinguishingGame X A) (distinguishingGame Y A)

noncomputable def keyCycleAdvantage (P : PrimeSampler) (lam : ℕ)
    (A : List Bool → ProbComp Bool) : ℝ≥0 :=
  wordAdvantage (keyCycleGame P lam false) (keyCycleGame P lam true) A

noncomputable def keyCycleCpaAdvantage (P : PrimeSampler) (lam : ℕ)
    (A : List Bool → ProbComp Bool) : ℝ≥0 :=
  wordAdvantage (keyCycleCpaGame P lam false) (keyCycleCpaGame P lam true) A

/-- `asm:se-cycle`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The real-or-random advantage is negligible for strict-PPT classical tests with polynomially
bounded advice, with zero advantage off the game domain. Its plausibility depends on the
prime sampler `P`. -/
def KeyCycleAssumption (P : PrimeSampler) : Prop :=
  NonuniformlyIndistinguishable (fun lam => keyCycleGame P lam false)
    (fun lam => keyCycleGame P lam true)

/-- IND-CPA-form security of the exact cycle ensemble. -/
def KeyCycleCpaSecurity (P : PrimeSampler) : Prop :=
  NonuniformlyIndistinguishable (fun lam => keyCycleCpaGame P lam false)
    (fun lam => keyCycleCpaGame P lam true)

/-- The table-free DDH ensemble restricted to the cycle domain. -/
noncomputable def tableFreeDDHGame (P : PrimeSampler) (lam : ℕ) (z : Bool) : PMF (List Bool) := by
  classical
  exact if KeyCycleDefined P lam then
    if z then seddhRandom P seT (params lam).ell else seddhReal P seT (params lam).ell
  else PMF.pure []

/-- The exact message shift multiplies only the final residue by `F^(⌊N/2⌋)` modulo `N²`.
It uses the identity `F^m = 1+Nm (mod N²)` and also applies to the table-free word. -/
def keyCycleShift (t : ℕ) (word : List Bool) : List Bool :=
  let width := 4 * t
  let N := natOfBits (word.take width)
  let last := word.length - width
  let shifted := (natOfBits (word.drop last) * (1 + N * (N / 2))) % N ^ 2
  word.take last ++ writeBits width shifted

/-- Use a Boolean circuit as a deterministic test of its fixed-width input word. -/
def cycleCircuitTest {n : ℕ} (C : Circuit Boolean.signature n 1) (word : List Bool) :
    ProbComp Bool :=
  pure (C.eval Boolean.interpretation (BitString.ofList n word) 0)

/-- The factoring circuit reads only the `4t`-bit encoding of `N` and outputs a candidate factor. -/
abbrev ModulusFactoringCircuit (t : ℕ) := Circuit Boolean.signature (4 * t) (4 * t)

/-- Recover the candidate pair by taking the factor returned by the circuit and its quotient. -/
def factoringCircuitFactors (t : ℕ) (F : ModulusFactoringCircuit t) (N : ℕ) : ℕ × ℕ :=
  let input := BitString.ofList (4 * t) (writeBits (4 * t) N)
  let p := natOfBits (List.ofFn (F.eval Boolean.interpretation input))
  (p, N / p)

/-- The probability of recovering a nontrivial factor under the sampler's modulus law. -/
noncomputable def factoringCircuitSuccess (P : PrimeSampler) (t : ℕ) (F : ModulusFactoringCircuit t) : ℝ≥0 :=
  let law := (P.modulusLaw t).map fun factors =>
    match factors with
    | some (p, q) => p * q
    | none => 1
  Game.succProbability (modulusFactoringGame (fun _ => law)
    (fun _ N => pure (factoringCircuitFactors t F N)) t)

/-- The same factoring test serves the short-exponent DDH and cycle words. It checks the
factor and its integer quotient before testing the final challenge residue. -/
def factoringChallengeTest (t : ℕ) (F : ModulusFactoringCircuit t) (word : List Bool) : Bool :=
  let N := natOfBits (word.take (4 * t))
  let (p, q) := factoringCircuitFactors t F N
  let B := natOfBits (word.drop (word.length - 4 * t))
  if 1 < p ∧ 1 < q ∧ p * q = N then
    decide (B ^ ((p - 1) * (q - 1)) % N ^ 2 = 1)
  else false

/-- The Boolean gate overhead of `lem:se-cycle-forms`, with `w₀ = 16t`. -/
def keyCycleShiftBudget (t : ℕ) : ℕ := 2 ^ 14 * (16 * t) ^ 2

/-- Add both ordinary flag bits and copy `N,g,h` into the public key. -/
def keyCycleReformat (t : ℕ) (word : List Bool) : List Bool :=
  (true :: word.take (12 * t)) ++ (true :: word)

/-- Delete both flags and the second copies of `N,g,h`. -/
def keyCycleUnformat (t : ℕ) (word : List Bool) : List Bool :=
  (word.drop 1).take (12 * t) ++ word.drop (2 + 24 * t)

/-- The encoded `prop:se-acyclic-part` projection, dropping only the table. -/
def keyCycleProjection (t J : ℕ) (word : List Bool) : List Bool :=
  word.take (12 * t) ++ word.drop (12 * t + 8 * t * J)

/-- An input-wire selection with constant bits for public flags or zero padding. -/
def IsFixedWiring (inputs outputs : ℕ) (f : List Bool → List Bool) : Prop :=
  ∃ wire : Fin outputs → Bool ⊕ Fin inputs, ∀ word : List Bool, word.length = inputs →
    f word = List.ofFn fun i => Sum.elim id (fun j => word.getD j false) (wire i)

end LevelledHE.SE

end
