module

public import LevelledHE.Defs.Cycle
public import CslibFrontier.Probability.PMF.Uniform

/-! Exact exponent-bit views and their base-`2^x` digit variant from paper-v2 app_kdm.tex
at f625dadd. Both challenges use the modulus and clean-bit encryption laws of `asm:cycle`. -/

@[expose] public section

namespace LevelledHE

open Cslib.Crypto Cslib.Probability

/-- A modulus, a vector of encryptions of its exponent bits or digits, and a challenge. -/
structure ExponentCiphertextView (n : ℕ) where
  /-- The Paillier modulus. -/
  modulus : ℕ
  /-- Paillier ciphertext representatives in increasing bit or digit order. -/
  ciphertexts : Fin n → ℕ
  /-- The separate clean-bit challenge ciphertext representative. -/
  challenge : ℕ

/-- Encode the modulus, ciphertexts in index order, and challenge in blocks of `4t` bits. -/
def encExponentCiphertextView {n : ℕ} (t : ℕ) (view : ExponentCiphertextView n) : List Bool :=
  writeBits (4 * t) view.modulus ++
    (List.ofFn view.ciphertexts).flatMap (writeBits (4 * t)) ++
    writeBits (4 * t) view.challenge

/-- An exact view for a modulus-dependent vector of plaintexts. Conditional on the modulus,
the vector of unit randomizers is uniform and the challenge uses a separate draw. -/
noncomputable def exponentCiphertextView (t : ℕ) {n : ℕ} (message : ℕ → Fin n → ℕ)
    (b : Bool) : PMF (ExponentCiphertextView n) := do
  let d ← dcrModulusLaw t
  let N := d.modulus
  let randomizers ← PMF.uniformOfFintype (Fin n → (ZMod (d.modulus ^ 2))ˣ)
  let challenge ← (drawCleanBit t N b).exactEval
  pure ⟨N, fun i => (encrypt N (message N i) (randomizers i)).val, challenge⟩

open Classical in
/-- `EXB_b` outputs independent encryptions of the bits of `D^(Q)_N` given `N`. Both challenge
bits give the same empty word wherever a parameter test fails. -/
noncomputable def exbGame (α θ δ' : ℚ) (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  if SetupTests α θ δ' lam then
    let P := params α θ δ' lam
    (exponentCiphertextView P.t
      (fun N i => (exponentBits P.toTransitionParams N i).toNat) b).map
      (encExponentCiphertextView P.t)
  else PMF.pure []

/-- The `j`-th digit of `D` in base `2^width`, counting from the least significant digit. -/
def exponentDigit (D width j : ℕ) : ℕ := D / 2 ^ (width * j) % 2 ^ width

/-- Group the powers for digit `j`. Each available bit with index `width * j + k`
contributes its `2^k`-th power. The same product is used for ciphertexts and randomizers. -/
def exbDigitProduct {G : Type*} [CommMonoid G] {n : ℕ} (width j : ℕ)
    (values : Fin n → G) : G :=
  ∏ i : Fin n with i.val / width = j, values i ^ (2 ^ (i.val % width))

open Classical in
/-- The exact digit variant, using fresh encryptions of the base-`2^width` digits.
The last digit may contain fewer than `width` bits. The proposition uses admissible widths
`width ≥ 1` with `2^width ≤ N`. -/
noncomputable def exbDigitGame (α θ δ' : ℚ) (lam width : ℕ) (b : Bool) : PMF (List Bool) :=
  if SetupTests α θ δ' lam then
    let P := params α θ δ' lam
    (exponentCiphertextView P.t (fun N (j : Fin (4 * P.t ⌈/⌉ width)) =>
      exponentDigit (decExp N P.toTransitionParams.Q) width j) b).map
      (encExponentCiphertextView P.t)
  else PMF.pure []

/-- The sampler-exhaustion part of each loss. The squared bound uses one extra unit draw
for its independent challenge. -/
noncomputable def exbSamplingError (P : SchemeParams) (extraUnitDraws : ℕ) : ℝ :=
  ((4 * P.t * numVars P.toTransitionParams : ℕ) : ℝ) * (2 : ℝ) ^ (-((P.t : ℝ) ^ 2)) +
    ((4 * P.t + extraUnitDraws : ℕ) : ℝ) * Real.exp (-(2 * (P.t : ℝ) ^ 2))

end LevelledHE

end
