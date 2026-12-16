module

public import LevelledHE.Defs.Assumptions
public import LevelledHE.Defs.Closed
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic

/-!
# The exact key-cycle game

`asm:cycle`, paper-v2 p1_cycle.tex at f8b6d4a6, uses an exact draw law and a fixed-width view with
the CRT product, mask caps and ordered dictionary of `def:params`.

`rem:cycle-range`, paper-v2 p1_cycle.tex at f8b6d4a6, gives a rigorous exclusion of `θ < 2`
and a heuristic exclusion of `θ < 3` from the modulus and clean bit challenge laws.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- The public view of `asm:cycle` before encoding. Matrices and masked exponents are stored in
increasing field order and the monomial encryptions in dictionary order. -/
structure KeyCycleView where
  modulus : ℕ
  matrices : List (List (List ℕ))
  maskedExponents : List (List ℕ)
  monomials : List ℕ
  challenge : ℕ

/-- The exact draw law of `asm:cycle`, paper-v2 p1_cycle.tex at f8b6d4a6, used at parameters
passing the setup tests.
1. The ordered pair of distinct `t`-bit primes has the law `dcrModulusLaw`, and `N = pq`.
2. Read the `4t` bits of `D^(Q)_N`, with the CRT product `Q`.
3. `drawMasked` with exact draws independently samples each uniform matrix and product
   replacement-noise mask, clips the mask at its field's cap, and computes `Aᵣ fᵣ + x`.
4. Encrypt the monomial values in dictionary order with independent exact unit draws.
5. Encrypt `⌊N/2⌋ b` with a further independent exact unit draw. -/
noncomputable def keyCycleView (P : SchemeParams) (b : Bool) : PMF KeyCycleView := do
  let modulus ← dcrModulusLaw P.t
  let N := modulus.modulus
  let π := P.toTransitionParams
  let exponent := decExp N π.Q
  let (A, f, y) ← (drawMasked P (fun i => exponent.testBit i)).exactEval
  let monomials ← (drawMonomials π N f).exactEval
  let challenge ← (drawCleanBit P.t N b).exactEval
  pure ⟨N, A, y, monomials, challenge⟩

/-- Encode the exact game view of `asm:cycle`, paper-v2 p1_cycle.tex at f8b6d4a6. Use the
evaluation-key format of `cons:closed` and append the `4t`-bit challenge. Integers are little-endian. -/
noncomputable def encKeyCycleView (π : TransitionParams) (view : KeyCycleView) : List Bool :=
  encClosedTransitionData π ⟨view.modulus, view.modulus, view.matrices, view.maskedExponents,
    view.monomials⟩ ++ writeBits (4 * π.t) view.challenge

open Classical in
/-- The encoded exact game. Both challenge bits give the same point mass at parameters where
a setup test fails, so every adversary has advantage zero there (P25). -/
noncomputable def keyCycleGame (α θ δ' : ℚ) (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  if SetupTests α θ δ' lam then
    let P := params α θ δ' lam
    (keyCycleView P b).map (encKeyCycleView P.toTransitionParams)
  else PMF.pure []

/-- The distinguishing advantage in the two exact games at `lam`. -/
noncomputable def keyCycleAdvantage (α θ δ' : ℚ) (lam : ℕ) (A : List Bool → ProbComp Bool) :
    ℝ≥0 :=
  Game.advantage (distinguishingGame (keyCycleGame α θ δ' lam false) A)
    (distinguishingGame (keyCycleGame α θ δ' lam true) A)

/-- `asm:cycle`, paper-v2 p1_cycle.tex at f8b6d4a6. For each polynomially bounded advice family,
every strict-PPT machine taking the unary security parameter, advice and the encoded game output
has negligible distinguishing advantage (L1). -/
def KeyCycleAssumption (α θ δ' : ℚ) : Prop :=
  NonuniformlyIndistinguishable (fun lam => keyCycleGame α θ δ' lam false)
    (fun lam => keyCycleGame α θ δ' lam true)

/-- The format map of `lem:cycle-game`, paper-v2 p1_cycle.tex at f8b6d4a6. Prepend a copy of
the `4t`-bit modulus for the closed scheme's public key. -/
def keyCycleReformat (t : ℕ) (word : List Bool) : List Bool := word.take (4 * t) ++ word

/-- The reverse format map of `lem:cycle-game`, paper-v2 p1_cycle.tex at f8b6d4a6. Drop the
second `4t`-bit modulus on an ordinary closed view. -/
def keyCycleUnformat (t : ℕ) (word : List Bool) : List Bool :=
  word.take (4 * t) ++ word.drop (2 * (4 * t))

/-- The sampling error `Δ_smp` of `lem:cycle-game`, paper-v2 p1_cycle.tex at f8b6d4a6. Its terms
cover prime, field and unit samplers in order. -/
noncomputable def keyCycleSamplingError (P : SchemeParams) (lam : ℕ) : ℝ :=
  let π := P.toTransitionParams
  2 * Real.exp (-(8 * (logLam lam : ℝ) ^ 2)) +
    ((4 * P.t + 1) * numVars π : ℕ) * (2 : ℝ) ^ (-((P.t : ℝ) ^ 2)) +
    (numMonomials π + 1 : ℕ) * Real.exp (-(2 * (P.t : ℝ) ^ 2))

end LevelledHE

end
