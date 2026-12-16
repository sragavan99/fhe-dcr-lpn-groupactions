module

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Probabilistic.PPT
public import Cslib.Computability.Circuit.Depth
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Levelled homomorphic encryption (`def:lhe`), on cslib-frontier's `Homomorphic.Scheme`

`def:lhe` (paper-v2 prelims.tex at f8b6d4a6). By decision L4 the definition
sits on cslib-frontier's interface `Cslib.Crypto.Homomorphic.Scheme`, in the shape of the
library's `GSW.DepthParameters.exists_leveled_of_decisionLWE`, with one decryption algorithm and
fixed widths, and a scheme for circuits of each polynomially bounded depth family.

**Syntax.** A `LevelledScheme` has the paper's four algorithms on bit words, each given the
security parameter (written `n`, the paper's `λ`). Key generation also receives the depth bound
`L` (the paper's `KeyGen(1^λ, 1^L)`); encryption, evaluation and decryption are the same for every
`L`. The public key carries the paper's evaluation key: `Homomorphic.Scheme` has one public key,
and IND-CPA on it is the paper's "IND-CPA with the evaluation key public". For a depth family `L`,
`atDepth L` is the `Homomorphic.Scheme` whose permitted circuits are exactly those of depth at most
`L n`.

**Circuits** are those of `Homomorphic.Scheme`: cslib's circuits over the De Morgan basis
(constants, NOT, binary AND and OR), with one output and cslib's depth (inputs `0`, each gate one
more, measured at the output). The paper's circuits use the basis `{NAND}`, which has no constant
gates. On circuits without constants the two depths are within a factor `2` of each other
(`¬x = NAND(x, x)`, `x ∧ y = ¬NAND(x, y)`, `x ∨ y = NAND(¬x, ¬y)`, and back). Constants need a
convention: a NAND circuit with no inputs computes nothing, and from one input the constant `false`
has De Morgan depth `1` but NAND depth `3`. With constants supplied as inputs (for instance two
extra inputs carrying fresh encryptions of `0` and `1`, or constant gates folded), "every polynomial
depth" means the same in both bases. The witness of `thm_p1_levelled` is a wrapper of the paper's scheme
that makes this translation (deviation D6 in `CORRESPONDENCE.md`); the definition here is stated
for the De Morgan basis and needs no convention.

**Conditions** (`IsLevelledHE`):
- (i) correctness except with negligible probability, for every polynomially bounded depth family
  (`NegligiblyCorrect`, new: the library's `Scheme.Correct` is perfect correctness);
- (ii) compactness, and the strict form: fixed polynomial widths of the secret key and of all
  ciphertexts, fresh and evaluated, common to every depth family (the library's `FixedWidth`), and
  the width bounds every output of `Eval`, on any input ciphertexts, as the paper states;
- (iii) efficiency: key generation strict PPT in `(n, L)`, encryption and evaluation strict PPT
  and decryption polynomial time in their whole inputs, one machine each for all `L`;
- (iv) security: for every polynomially bounded depth family, the library's nonuniform IND-CPA
  (`Encryption.NonuniformINDCPAOn`) for bit messages: one machine in strict polynomial time with
  advice of polynomial length (decision L1).
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-! ### Correctness except with negligible probability -/

/-- The experiment of homomorphic correctness: generate keys, encrypt the bits `bits` one by one
with fresh coins, evaluate the circuit `C` on the ciphertexts, decrypt; output `true` when the
result differs from `C(bits)`. -/
noncomputable def correctnessError (E : Homomorphic.Scheme) (n : ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) : Experiment := do
  let keys ← E.keyGen n
  let cs ← E.encryptBits n keys.1 bits
  let c' ← E.evaluate n keys.1 C cs
  pure (E.decrypt n keys.2 c' != C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0)

/-- **Correctness except with negligible probability** (`def:lhe`(i)), new to this project: for
every family of permitted circuits `C_n` whose number of inputs is polynomially bounded, and every
family of input bits of matching length, the probability over all coins that decrypting the
evaluation of `C_n` on fresh encryptions of the bits differs from `C_n(bits)` is negligible in `n`.
cslib-frontier's `Homomorphic.Scheme.Correct` asks for this with probability `0` (and also for
fresh ciphertexts, which `def:lhe` does not ask). -/
def NegligiblyCorrect (E : Homomorphic.Scheme) : Prop :=
  ∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
    PolynomiallyBounded (fun n => (C n).1) → (∀ n, E.permitted n (C n)) →
    (∀ n, (bits n).length = (C n).1) →
    Negligible fun n => (correctnessError E n (C n) (bits n)).succProbability

/-! ### Levelled schemes -/

/-- **The syntax of a levelled homomorphic encryption scheme** (`def:lhe`), on bit words.
Key generation takes the depth bound; the other three algorithms are common to all depth bounds.
- `keyGen n L`: `KeyGen(1^λ, 1^L)`, outputs the public key (carrying the evaluation key) and the
  secret key.
- `encrypt n pk μ`: `Enc(pk, μ)` for a bit `μ`.
- `evaluate n pk C cs`: `Eval(evk, C, c₁, …, c_ℓ)` for a circuit `C` with `ℓ` inputs.
- `decrypt n sk c`: `Dec(sk, c')`, deterministic, as in `Homomorphic.Scheme`. -/
structure LevelledScheme where
  /-- `KeyGen(1^λ, 1^L)`: a public key, carrying the evaluation key, and a secret key. -/
  keyGen : ℕ → ℕ → ProbComp (List Bool × List Bool)
  /-- `Enc(pk, μ)`. -/
  encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)
  /-- `Eval(evk, C, c₁, …, c_ℓ)`. -/
  evaluate : ℕ → List Bool → (Σ m, Circuit Boolean.signature m 1) → List (List Bool) →
    ProbComp (List Bool)
  /-- `Dec(sk, c')`. -/
  decrypt : ℕ → List Bool → List Bool → Bool

namespace LevelledScheme

variable (E : LevelledScheme)

/-- The scheme for the depth family `L`: keys from `KeyGen(1^n, 1^{L n})`, the common encryption,
evaluation and decryption, and exactly the circuits of depth at most `L n` permitted. -/
def atDepth (L : ℕ → ℕ) : Homomorphic.Scheme where
  keyGen n := E.keyGen n (L n)
  encrypt := E.encrypt
  decrypt := E.decrypt
  evaluate := E.evaluate
  permitted n C := C.2.depth ≤ L n

/-- **A levelled homomorphic encryption scheme in the strict form** (`def:lhe`, conditions
(i)–(iv) and the strict form), with secret keys of `secretWidth n` bits and ciphertexts of
`ciphertextWidth n` bits. -/
structure IsLevelledHE (secretWidth ciphertextWidth : ℕ → ℕ) : Prop where
  /-- (i) Correctness: for every polynomially bounded depth family, every family of permitted
  circuits (of that depth) **with a polynomially bounded number of inputs** is evaluated correctly
  except with negligible probability (`NegligiblyCorrect`, `def:lhe`(i)). Correctness for any
  number of inputs is the separate `AnyArityCorrect` below (decision L15), which
  `thm_p1_levelled` asks in addition. -/
  correct : ∀ L : ℕ → ℕ, PolynomiallyBounded L → NegligiblyCorrect (E.atDepth L)
  /-- (ii) and the strict form: for every depth family, secret keys have `secretWidth n` bits and
  every fresh or evaluated ciphertext (of a permitted circuit on fresh ciphertexts) has
  `ciphertextWidth n` bits (the library's `FixedWidth`); neither width depends on the depth. -/
  fixedWidth : ∀ L : ℕ → ℕ, (E.atDepth L).FixedWidth secretWidth ciphertextWidth
  /-- (ii) Compactness: the ciphertext width is polynomially bounded. -/
  compact : PolynomiallyBounded ciphertextWidth
  /-- (ii) Compactness, as the paper states it: "every output of `Eval`" has at most
  `ciphertextWidth n` bits, for every depth bound `L`, keys output by `KeyGen(1^λ, 1^L)`, circuit of
  depth at most `L` and list of words given as ciphertexts, fresh or not. (`FixedWidth` covers only
  fresh ciphertexts.) -/
  evaluate_length_le : ∀ n L keys, keys ∈ (ProbComp.eval (E.keyGen n L)).support →
    ∀ (C : Σ m, Circuit Boolean.signature m 1), C.2.depth ≤ L → ∀ cs c',
      c' ∈ (ProbComp.eval (E.evaluate n keys.1 C cs)).support → c'.length ≤ ciphertextWidth n
  /-- (iii) `KeyGen(1^λ, 1^L)` is strict PPT in `(λ, L)`: one machine for all depth bounds. -/
  keyGen_ppt : IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
    (fun p => E.keyGen p.1 p.2)
  /-- (iii) `Enc` is strict PPT in its input `(1^λ, pk, μ)`. -/
  encrypt_ppt : IsPPTOn (encKeyedInput encBool) encBits (fun p => E.encrypt p.1 p.2.1 p.2.2)
  /-- (iii) `Eval` is strict PPT in its input `(1^λ, pk, C, c₁, …, c_ℓ)`. -/
  evaluate_ppt : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- (iii) `Dec` runs in polynomial time in its input `(1^λ, sk, c')`. -/
  decrypt_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
    E.decrypt p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBool
  /-- (iv) Security: for every polynomially bounded depth family, IND-CPA for bit messages, with
  the public key (and so the evaluation key) given to the adversary, against one machine in strict
  polynomial time with advice of polynomially bounded length (`NonuniformINDCPAOn`). -/
  secure : ∀ L : ℕ → ℕ, PolynomiallyBounded L →
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (E.atDepth L).keyGen E.encrypt

/-- **Correctness for any number of inputs** (`thm:p1-levelled`, decision L15). For every
polynomially bounded depth family `L`, every family of circuits `C_n` of
depth at most `L n` **with any number of inputs**, and every family of input bits of matching
length, the probability over all coins that decrypting the evaluation of `C_n` on fresh encryptions
of the bits differs from `C_n(bits)` is negligible in `n`. It is `def:lhe`(i)
(`IsLevelledHE.correct`) without the bound on the number of inputs, and implies it
(`Sanity/Delta.lean`, `anyArityCorrect_imp_correct`). -/
def AnyArityCorrect : Prop :=
  ∀ L : ℕ → ℕ, PolynomiallyBounded L →
    ∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
      (∀ n, (C n).2.depth ≤ L n) → (∀ n, (bits n).length = (C n).1) →
      Negligible fun n => (correctnessError (E.atDepth L) n (C n) (bits n)).succProbability

end LevelledScheme

end LevelledHE

end
