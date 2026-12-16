module

public import LevelledHE.Defs.Levelled
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The levelled scheme on machines: encodings, running times, the IND-CPA interface

`lem:slot-cost`, `lem:efficiency` and `thm:levelled-correct` (paper-v2 p1_levelled.tex at f8b6d4a6).
The public-word interface serves `def:lhe` (paper-v2 prelims.tex at f8b6d4a6) and
`thm:levelled-secure` (paper-v2 p1_security.tex at f8b6d4a6).

Under D2 naturals and signed integers use binary encodings. Rational numbers use binary
numerator-denominator pairs, lists are framed, and `λ` and `L` are unary. Keys use the encodings
generated from their fields, and `Eval` uses cslib-frontier's `encNandCircuit`.
Ciphertexts are words (`encBits`).

**Running times** (deviation D5). The paper counts time on a word RAM (O7); the Lean asks for one
fair-coin multi-tape machine (`ComputesInTimeOn`) or one deterministic machine
(`ComputableInTimeAndSpace`) that computes the algorithm on **every encoded typed input** (the word
`encIn a` of every input `a`; a word that encodes no input is outside the predicates), within a step
schedule that meets a polynomial bound **on the supported inputs** (`TimedOn`, `DetTimedOn`; the
bound may depend on an index `L`, the depth bound of the key): for Enc and Dec every input with a key
output by KeyGen (any word as Dec's ciphertext); for Eval an evaluation key output by KeyGen, a
circuit of depth at most `L` and any input words of at most `4t` bits (L17).
`EfficiencyBounds` also gives the prefix equivalence for any list of input words.

**The IND-CPA interface** (`keyGenWord`, `encWord`): the scheme as cslib-frontier's
`Encryption.NonuniformINDCPAOn` reads it, with the public word `(pk, evk)` (the evaluation key is
public) and the secret word `sk`; encryption reads `pk` back from the public word.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Cslib.Circuits Turing.MultiTapeTM

/-! ### Encodings of the keys -/

/-- **Binary encoding of the public part of a transition key**: `N`, `N'` in binary, the matrices
`𝐀_r` (by `r`, row by row), the vectors `𝐲_r` (by `r`), the `J` units, every number in binary and
every list framed (`enc_structure`, fields in order). -/
enc_structure encTransitionData : TransitionData where
  N : encNat,
  N' : encNat,
  A : (encList (encList (encList encNat))),
  y : (encList (encList encNat)),
  monomials : (encList encNat)

/-- **Binary encoding of an evaluation key of the ordinary branch**: the boundary moduli, the inner
moduli by layer, the encrypted key bits by layer, the transition keys by layer (`enc_structure`). -/
enc_structure encEvalKey : EvalKey where
  boundary : (encList encNat),
  inner : (encList (encList encNat)),
  keyBits : (encList (encList encNat)),
  transitions : (encList (encList encTransitionData))

/-- **Binary encoding of a public key**: a tag, then `M_0` in binary. -/
enc_inductive encPublicKey : PublicKey where
  | empty
  | modulus : encNat

attribute [nolint defsWithUnderscore] encPublicKey_toSum encPublicKey_elim

/-- **Binary encoding of an evaluation key**: a tag (empty, zero, key), then the key. -/
enc_inductive encEvaluationKey : EvaluationKey where
  | empty
  | zero
  | key : encEvalKey

attribute [nolint defsWithUnderscore] encEvaluationKey_toSum encEvaluationKey_elim

/-- **Binary encoding of a secret key**: a tag, then `p` and `q` in binary. -/
enc_inductive encSecretKey : SecretKey where
  | empty
  | factors : encNat, encNat

attribute [nolint defsWithUnderscore] encSecretKey_toSum encSecretKey_elim

/-- **Binary encoding of the output of KeyGen**: `pk`, `evk`, `sk` (`enc_structure`). -/
enc_structure encKeys : Keys where
  pk : encPublicKey,
  evk : encEvaluationKey,
  sk : encSecretKey

/-! ### Encodings of the algorithms' inputs -/

/-- **The input of KeyGen**: `(1^λ, 1^L)`, both in unary. -/
abbrev encKeyGenInput : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary

/-- **The input of Enc**: `(1^λ, pk, b)`: `λ` in unary, framed, then the public key, framed, then
the bit. -/
abbrev encEncInput : ℕ × PublicKey × Bool ↪ List Bool :=
  encProd encUnary (encProd encPublicKey encBool)

/-- **The input of Eval**: `(1^λ, evk, C, (c_1, …, c_ℓ))`: `λ` in unary, the evaluation key, the
circuit (`encNandCircuit`: input count in unary, gates in program order with binary wire numbers,
output wire), and the framed list of ciphertext words. -/
abbrev encEvalInput :
    ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encEvaluationKey (encProd encNandCircuit (encList encBits)))

/-- **The input of Dec**: `(1^λ, sk, c)`: `λ` in unary, the secret key, the ciphertext word. -/
abbrev encDecInput : ℕ × SecretKey × List Bool ↪ List Bool :=
  encProd encUnary (encProd encSecretKey encBits)

/-! ### Running times on supported inputs -/

/-- **`program` runs within `bound i` on the inputs `S i`** (for every index `i`): one fair-coin
multi-tape machine realizes `program` on the encoding `encIn a` of every typed input `a`
(cslib-frontier's `ComputesInTimeOn`: the encoded output law, halting within the schedule), within
one step schedule `T` such that `T a ≤ bound i a` for **every** `i` and every `a ∈ S i` (where the
sets of several indices contain `a`, each of their bounds must dominate `T a`). -/
def TimedOn {ι α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (program : α → ProbComp β) (S : ι → Set α) (bound : ι → α → ℕ) : Prop :=
  ∃ T : α → ℕ, ComputesInTimeOn encIn encOut T program ∧ ∀ i, ∀ a ∈ S i, T a ≤ bound i a

/-- **The deterministic function `f` runs within `bound i` on the inputs `S i`**: one deterministic
multi-tape machine computes `f` on the encoding `encIn a` of every typed input `a`
(`ComputableInTimeAndSpace`) within a time schedule `T` (and some space schedule) such that
`T a ≤ bound i a` for every `i` and every `a ∈ S i`. -/
def DetTimedOn {ι α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : ι → Set α) (bound : ι → α → ℕ) : Prop :=
  ∃ T s : α → ℕ, ComputableInTimeAndSpace f encIn encOut T s ∧ ∀ i, ∀ a ∈ S i, T a ≤ bound i a

/-! ### The parameters as data (`lem:efficiency`, "Parameters and tests") -/

/-- **The setup tests and the parameters except `ν_L` and the dictionary `ℐ`**, as data
(`lem:efficiency`, paper-v2 p1_levelled.tex at f8b6d4a6). The fields give the tests' verdict and
`t`, `N_*`, `K_*`, `𝗒`, `𝒫`, `K`, `Q`, `T`, `𝗒'`, `ℛ`, `n_*`, `n_r`, `d_r`, `log τ_r`,
`w_r`, `V`, `𝔞`, `Λ`, `Γ`, `H`, `B_0`, `Ξ`, `W_r`, `g_r`, `J` and `ν`. The lists `n`, `d`,
`tauLog`, `w`, `W` and `g` follow the order of `ℛ` in `paramTable`. -/
structure ParamTable where
  /-- Whether the ten setup tests pass. -/
  testsPass : Bool
  /-- `t`. -/
  t : ℕ
  /-- `N_* = 2^{2t-2}`. -/
  Nstar : ℕ
  /-- `K_*`. -/
  Kstar : ℕ
  /-- `𝗒`. -/
  y : ℕ
  /-- `𝒫`, increasing. -/
  Plist : List ℕ
  /-- `K = |𝒫|`. -/
  K : ℕ
  /-- `Q = ∏ 𝒫`. -/
  Q : ℕ
  /-- `T`. -/
  T : ℕ
  /-- `𝗒'`. -/
  y' : ℕ
  /-- `ℛ`, increasing. -/
  Rlist : List ℕ
  /-- `n_*`. -/
  nstar : ℕ
  /-- `n_r`, by `r ∈ ℛ`. -/
  n : List ℕ
  /-- `d_r`, by `r ∈ ℛ`. -/
  d : List ℕ
  /-- `log τ_r` (an integer: `τ_r` is an integral power of two), by `r ∈ ℛ`. -/
  tauLog : List ℤ
  /-- `w_r`, by `r ∈ ℛ`. -/
  w : List ℕ
  /-- `V`. -/
  V : ℕ
  /-- `𝔞 = ⌈log(64(t+1))⌉`. -/
  a : ℕ
  /-- `Λ = 16t² + 1`. -/
  Lambda : ℕ
  /-- `Γ`. -/
  Gamma : ℕ
  /-- `H`. -/
  H : ℕ
  /-- `B_0`. -/
  B0 : ℕ
  /-- `Ξ`. -/
  Xi : ℕ
  /-- `W_r`, by `r ∈ ℛ`. -/
  W : List ℕ
  /-- `g_r`, by `r ∈ ℛ`. -/
  g : List ℕ
  /-- `J = |ℐ|`. -/
  J : ℕ
  /-- `ν`. -/
  nu : ℕ

/-- **Binary encoding of the parameter table**: its fields in order, numbers and integers in
binary, lists framed (`enc_structure`). -/
enc_structure encParamTable : ParamTable where
  testsPass : encBool,
  t : encNat,
  Nstar : encNat,
  Kstar : encNat,
  y : encNat,
  Plist : (encList encNat),
  K : encNat,
  Q : encNat,
  T : encNat,
  y' : encNat,
  Rlist : (encList encNat),
  nstar : encNat,
  n : (encList encNat),
  d : (encList encNat),
  tauLog : (encList encIntBin),
  w : (encList encNat),
  V : encNat,
  a : encNat,
  Lambda : encNat,
  Gamma : encNat,
  H : encNat,
  B0 : encNat,
  Xi : encNat,
  W : (encList encNat),
  g : (encList encNat),
  J : encNat,
  nu : encNat

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- **The setup tests and the parameters at `λ`** except `ν_L` and the dictionary `ℐ`, as a
`ParamTable`. The lists indexed by primes follow `ℛ`, and `J` is the size of `ℐ`. -/
noncomputable def paramTable (lam : ℕ) : ParamTable where
  testsPass := decide (S.Tests lam)
  t := (S.prm lam).t
  Nstar := Nstar (S.prm lam).t
  Kstar := (S.prm lam).Kstar
  y := (S.prm lam).y
  Plist := (S.prm lam).Plist
  K := (S.tp lam).K
  Q := (S.tp lam).Q
  T := (S.prm lam).T
  y' := (S.prm lam).y'
  Rlist := (S.prm lam).Rlist
  nstar := (S.prm lam).nstar
  n := (S.prm lam).Rlist.map (S.prm lam).n
  d := (S.prm lam).Rlist.map (S.prm lam).d
  tauLog := (S.prm lam).Rlist.map fun r => Int.log 2 ((S.prm lam).tau r)
  w := (S.prm lam).Rlist.map (S.prm lam).w
  V := numVars (S.tp lam)
  a := Nat.clog 2 (64 * ((S.prm lam).t + 1))
  Lambda := paramΛ (S.prm lam).t
  Gamma := (S.prm lam).Gamma
  H := (S.prm lam).H
  B0 := B0 (S.tp lam)
  Xi := (S.prm lam).Xi
  W := (S.prm lam).Rlist.map (S.prm lam).W
  g := (S.prm lam).Rlist.map (S.tp lam).g
  J := numMonomials (S.tp lam)
  nu := (S.prm lam).nu

/-! ### Supported inputs of the four algorithms (`lem:efficiency`) -/

/-- **Supported inputs of Enc** at depth bound `L`: `(λ, pk, b)` with `pk` the public key of an
output of `KeyGen(1^λ, 1^L)`. -/
def EncSupported (L : ℕ) : Set (ℕ × PublicKey × Bool) :=
  {a | match a with
    | (lam, pk, _) => ∃ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support, keys.pk = pk}

/-- **The tape time domain of Eval** at index `L` (L17). Its evaluation key is from
`KeyGen(1^λ, 1^L)`, its circuit has `ℓ` inputs and depth at most `L`, and its input list has `ℓ`
words of at most `4t` bits each. The prefix equality in `EfficiencyBounds` describes the
evaluator on input words of any length. -/
def EvalSupported (L : ℕ) :
    Set (ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool)) :=
  {a | match a with
    | (lam, evk, C, cs) => ∃ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support,
      keys.evk = evk ∧ C.2.depth ≤ L ∧ cs.length = C.1 ∧
        ∀ c ∈ cs, c.length ≤ 4 * (S.prm lam).t}

/-- **Supported inputs of Dec** at depth bound `L`: `(λ, sk, c)` with `sk` the secret key of an
output of `KeyGen(1^λ, 1^L)` and `c` **any word**: the paper's Dec takes "`sk = (p, q)` and a list of
`ν` integers in `[0, N²)`", and reads at most the first `4tν` bits of its ciphertext word, which is
the last, undelimited component of its input (`encDecInput`; gate 1b pre-pass, group 3, finding 2:
an earlier version took only outputs of Eval, narrower than the paper and too narrow for the wrapper
of `thm:p1-levelled`). -/
def DecSupported (L : ℕ) : Set (ℕ × SecretKey × List Bool) :=
  {a | match a with
    | (lam, sk, _) => ∃ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support, keys.sk = sk}

open Classical in
/-- **The conclusions of `lem:efficiency` for the polynomial `p`** (`π₃` in the paper), with machine
certificates on the supported inputs (paper-v2 p1_levelled.tex at f8b6d4a6).

- From unary `v = ⌈log(λ+2)⌉`, the setup tests and every parameter except `ν_L` and the dictionary
  `ℐ` are computed within `p(v)` steps. The table includes the dictionary size `J`.
- KeyGen runs within `p((L+1)(λ+1))` steps on every `(1^λ, 1^L)` and outputs an evaluation key of at
  most `(L+1) p(λ)` bits.
- Enc and Dec run within `p(λ)` steps on keys output by KeyGen. Dec takes any ciphertext word.
- Eval runs within `p((L+1)² (|C|+1) (λ+1))` steps on an evaluation key output by KeyGen, a circuit
  of depth at most `L` and `ℓ` input words of at most `4t` bits each (L17, L32).
- For every input list, Eval agrees with Eval on words truncated to `4t` bits when the tests pass
  and to one bit on the clear branch. This lets the certificate be used on the prefix encodings
  of arbitrary input words with the prescribed arity, depth and key. The dummy key ignores the
  ciphertext words and yields the same output after truncation.

D5 and L14′ give the polynomial bounds above for `λ`, `L` and `|C|`. The paper gives word-RAM
shapes `(L+1)π₃(λ)` and `(L+1)²|C|π₃(λ)` for KeyGen and Eval. Reading the circuit before the
ciphertexts can take `Θ(|C| log |C|)` tape steps (`deadChain_prefix_superlinear` in
`Sanity/LevelledMachines.lean`). The word-RAM input supplies lengths so each prefix can be reached
without scanning preceding suffixes (paper-v2 prelims.tex at f8b6d4a6). Under L32 (Partial), the
tape bound applies to the L17 domain, and the prefix equality specifies the evaluator on all words.
On the clear branch and when the key is dummy, the certificate must hold for every index `L` for
which the input is supported, including `L = depth C` whenever it is supported there. -/
def EfficiencyBounds (p : Polynomial ℕ) : Prop :=
  (∃ f : ℕ → ParamTable, (∀ lam, f (logLam lam) = S.paramTable lam) ∧
    DetTimedOn encUnary encParamTable f (fun _ : Unit => Set.univ) fun _ v => p.eval v) ∧
  TimedOn encKeyGenInput encKeys (fun a : ℕ × ℕ => (S.keyGen a.1 a.2).run)
    (fun _ : Unit => Set.univ) (fun _ a => p.eval ((a.2 + 1) * (a.1 + 1))) ∧
  (∀ lam L : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support,
    (encEvaluationKey keys.evk).length ≤ (L + 1) * p.eval lam) ∧
  TimedOn encEncInput encBits (fun a : ℕ × PublicKey × Bool => (S.enc a.1 a.2.1 a.2.2).run)
    S.EncSupported (fun _ a => p.eval a.1) ∧
  DetTimedOn encDecInput encBool (fun a : ℕ × SecretKey × List Bool => S.dec a.1 a.2.1 a.2.2)
    S.DecSupported (fun _ a => p.eval a.1) ∧
  TimedOn encEvalInput encBits
    (fun a : ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) =>
      (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
    S.EvalSupported
      (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) ∧
  ∀ (lam : ℕ) (evk : EvaluationKey) (C : Σ ℓ, Circuit nandSignature ℓ 1)
      (cs : List (List Bool)),
    S.eval lam evk C cs =
      S.eval lam evk C (cs.map fun c => c.take (if S.Tests lam then 4 * (S.prm lam).t else 1))

end LevelledSetup

/-! ### One lifted read, one decryption polynomial, one slot (`lem:slot-cost`) -/

/-- The public part of a transition key at the parameters `π` **has the shapes of the scheme**: two
moduli for `t`; for each `r ∈ ℛ` (in the order of `rList`), `4t` rows of `d_r` entries below `r` and
`4t` entries below `r`; and one residue below `N'²` for every set in `monomialSets`. -/
def TransitionData.WellFormed (π : TransitionParams) (d : TransitionData) : Prop :=
  IsModulus π.t d.N ∧ IsModulus π.t d.N' ∧
  List.Forall₂ (fun (A : List (List ℕ)) r =>
    A.length = 4 * π.t ∧ ∀ row ∈ A, row.length = π.d r ∧ ∀ a ∈ row, a < r) d.A (rList π) ∧
  List.Forall₂ (fun (y : List ℕ) r => y.length = 4 * π.t ∧ ∀ a ∈ y, a < r) d.y (rList π) ∧
  d.monomials.length = (monomialSets π).length ∧ ∀ c ∈ d.monomials, c < d.N' ^ 2

/-- The coins of one lifted read at `r`, given as a list in the order of `varTriplesOf π r`
(reduced modulo `r`). -/
noncomputable def readCoinsOf (π : TransitionParams) (r : ℕ) (vals : List ℕ) : ReadCoins π r :=
  fun v => ⟨(vals.getD ((varTriplesOf π r).idxOf v.1) 0) % max r 1,
    Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- The coefficients of `z_I = ∏_{v∈I} z_v` for the monomials in the dictionary, in the order of
`monomialSets`. -/
noncomputable def coeffsOn (π : TransitionParams) (p : MvPolynomial (Var π) ℤ) : List ℤ :=
  (monomialSets π).map fun I => p.coeff (∑ v ∈ I, Finsupp.single v 1)

/-- Binary encoding of a list of lists of integers (sign-magnitude binary, framed). -/
abbrev encIntLists : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

/-- **The input of one lifted read**: `(1^λ, the public part of the key, r, 𝛚, the coins)`, `λ` in
unary, `r` in binary, `𝛚` and the coins as framed lists of binary numbers. -/
abbrev encReadInput : ℕ × TransitionData × ℕ × List ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encNat (encProd (encList encNat)
    (encList encNat))))

/-- **The input of one decryption polynomial**: `(1^λ, the public part of the key, c, the coins)`.
-/
abbrev encDecPolyInput : ℕ × TransitionData × ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encNat (encList encNat)))

/-- **Binary encoding of a slot's gate and operands** (a tag, then the operands in binary or the
constant bit). -/
enc_inductive encSlotGate : SlotGate where
  | nand : encNat, encNat
  | id : encNat
  | const : encBool

attribute [nolint defsWithUnderscore] encSlotGate_toSum encSlotGate_elim

/-- **The input of one slot**: `(1^λ, the public part of the key, the gate and its operands, the
coins of the two decryption polynomials)`. -/
abbrev encSlotInput : ℕ × TransitionData × SlotGate × List ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encSlotGate (encProd (encList encNat)
    (encList encNat))))

/-- The binary output for `lem:slot-cost` with the coefficients of `Ψ` on `ℐ` in dictionary order
and the slot's output residue. -/
abbrev encSlotOutput : List ℚ × ℕ ↪ List Bool := encProd (encList encRat) encNat

namespace LevelledSetup

variable (S : LevelledSetup)

/-- **The residue polynomials of one lifted read** (`lem:slot-cost`): for the lifted read `Y` of
`𝛚 ∈ 𝔽_r^{4t}` at `r` with the given coins, the coefficients on the dictionary of
`β_{r,s}(Y)` for `s = 0, …, r - 1`. -/
noncomputable def readComputation : ℕ × TransitionData × ℕ × List ℕ × List ℕ → List (List ℤ) :=
  fun ⟨lam, d, r, ω, coins⟩ =>
    let Y := liftedRead (d.toPublic (S.tp lam)) r (fun i => ((ω.getD i 0 : ℕ) : ZMod r))
      (readCoinsOf (S.tp lam) r coins)
    (List.range r).map fun s => coeffsOn (S.tp lam) (residuePoly (S.tp lam) r s Y)

/-- **One decryption polynomial** (`lem:slot-cost`): `Φ_c` for the residue `c`, with the coins in
the order of `decCoinKeys`, as its coefficients on the dictionary. -/
noncomputable def decPolyComputation : ℕ × TransitionData × ℕ × List ℕ → List ℤ :=
  fun ⟨lam, d, c, coins⟩ =>
    coeffsOn (S.tp lam) (decPoly (d.toPublic (S.tp lam)) (c : ZMod (d.N ^ 2))
      (decCoinsOf (S.tp lam) coins))

/-- **One slot** (`lem:slot-cost`, `def:slot`): the output residue modulo `N'²` of the slot of the
gate, with the coins of its two decryption polynomials (lists in the order of `decCoinKeys`). -/
noncomputable def slotComputation : ℕ × TransitionData × SlotGate × List ℕ × List ℕ → ℕ :=
  fun ⟨lam, d, gate, coins₀, coins₁⟩ =>
    slotOutput (d.toPublic (S.tp lam)) gate
      ![decCoinsOf (S.tp lam) coins₀, decCoinsOf (S.tp lam) coins₁]

/-- **The coefficients `ψ_I` and the output of a slot** (`lem:slot-cost`). Both use the given
lift coins. The coefficients are listed in dictionary order. -/
noncomputable def slotComputationWithCoefficients :
    ℕ × TransitionData × SlotGate × List ℕ × List ℕ → List ℚ × ℕ :=
  fun ⟨lam, d, gate, coins₀, coins₁⟩ =>
    let π := S.tp lam
    let pub := d.toPublic π
    let coins : SlotCoins π := ![decCoinsOf π coins₀, decCoinsOf π coins₁]
    ((monomialSets π).map (slotCoeff pub gate coins), slotOutput pub gate coins)

/-- Coins for one decryption polynomial in range: one value below `r` for every key `(P, r, v)` of
`decCoinKeys`. -/
def DecCoinsInRange (π : TransitionParams) (coins : List ℕ) : Prop :=
  List.Forall₂ (fun x (k : ℕ × ℕ × (ℕ × ℕ × ℕ)) => x < k.2.1) coins (decCoinKeys π)

/-- **Supported inputs of one lifted read**: the setup tests pass at `λ`, the key has the shapes of
the scheme, `r ∈ ℛ`, `𝛚 ∈ 𝔽_r^{4t}` and one coin below `r` for every variable of `r`. -/
def ReadSupported : Unit → Set (ℕ × TransitionData × ℕ × List ℕ × List ℕ) :=
  fun _ => {a | match a with
    | (lam, d, r, ω, coins) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ r ∈ (S.tp lam).R ∧
      ω.length = 4 * (S.tp lam).t ∧ (∀ x ∈ ω, x < r) ∧
      List.Forall₂ (fun x _ => x < r) coins (varTriplesOf (S.tp lam) r)}

/-- **Supported inputs of one decryption polynomial**: the setup tests pass, the key has the shapes
of the scheme, `c < N²`, and the coins are in range. -/
def DecPolySupported : Unit → Set (ℕ × TransitionData × ℕ × List ℕ) :=
  fun _ => {a | match a with
    | (lam, d, c, coins) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ c < d.N ^ 2 ∧
      DecCoinsInRange (S.tp lam) coins}

/-- The operands of a slot's gate are below `N²` (residues). -/
def SlotGate.OperandsBelow (N : ℕ) : SlotGate → Prop
  | .nand c₁ c₂ => c₁ < N ^ 2 ∧ c₂ < N ^ 2
  | .id c => c < N ^ 2
  | .const _ => True

/-- **Supported inputs of one slot**: the setup tests pass, the key has the shapes of the scheme,
the operands are residues below `N²`, and the coins of both decryption polynomials are in range. -/
def SlotSupported : Unit → Set (ℕ × TransitionData × SlotGate × List ℕ × List ℕ) :=
  fun _ => {a | match a with
    | (lam, d, gate, coins₀, coins₁) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧
      SlotGate.OperandsBelow d.N gate ∧ DecCoinsInRange (S.tp lam) coins₀ ∧
      DecCoinsInRange (S.tp lam) coins₁}

end LevelledSetup

/-! ### The IND-CPA interface (`def:lhe`(iv), `thm:levelled-secure`) -/

/-- **The public word**: the public key and the evaluation key, framed (the evaluation key is
public). -/
abbrev encPublicPart : PublicKey × EvaluationKey ↪ List Bool :=
  encProd encPublicKey encEvaluationKey

open Classical in
/-- The public key read back from a public word (on the words `encPublicPart (pk, evk)` that KeyGen
produces, the key `pk`). -/
noncomputable def pkOfWord (w : List Bool) : PublicKey :=
  if h : ∃ x, encPublicPart x = w then (Classical.choose h).1 else .empty

namespace LevelledSetup

variable (S : LevelledSetup)

/-- **KeyGen on words**, at the depth family `L`: `KeyGen(1^λ, 1^{L(λ)})`, with the public word
`(pk, evk)` and the secret word `sk`. -/
noncomputable def keyGenWord (L : ℕ → ℕ) (lam : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun keys : Keys => (encPublicPart (keys.pk, keys.evk), encSecretKey keys.sk)) <$>
    (S.keyGen lam (L lam)).run

/-- **Enc on words**: `Enc(pk, b)` with `pk` read from the public word. -/
noncomputable def encWord (lam : ℕ) (w : List Bool) (b : Bool) : ProbComp (List Bool) :=
  (S.enc lam (pkOfWord w) b).run

end LevelledSetup

end LevelledHE

end
