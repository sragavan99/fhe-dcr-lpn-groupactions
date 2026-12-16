module

public import LevelledHE.Defs.Samplers
public import LevelledHE.Defs.Params
public import LevelledHE.Defs.Gates
public import LevelledHE.Defs.AppCircuit
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Log

/-!
# The levelled scheme

`cons:levelled`, paper-v2 p1_levelled.tex at f8b6d4a6. `LevelledSetup` stores the template and the
two lane-circuit generators of `lem:dec-circuit`(b) (L10′). KeyGen, Enc and Eval are `DrawComp`
programs, with capped sampler randomness via `DrawComp.run`. Dec is deterministic.

The paper computes the parameters and setup tests from `1^λ`. Its initial parameter computation
includes the dictionary size `J`. KeyGen and Eval enumerate the dictionary itself after the tests
pass. Eval reads the depth bound and uses `ν_L` on the ordinary branch with a non-dummy key. The
definitions give the branch outputs, and `EfficiencyBounds` gives the corresponding machine
certificates.

`keyGen` returns structured keys. Its transition data use increasing prime lists, row lists for
matrices, and the monomial order of `def:dictionary` (paper-v2 p1_read.tex at f8b6d4a6). The clear
branch produces empty keys. A dummy key has public and evaluation components zero and secret
factors `(0, 0)`. Fresh ciphertexts have `4t` bits and evaluated ciphertexts have `4tν`, except
that clear ciphertexts are single bits. Word encoding is least significant bit first.

On the ordinary branch Eval reduces the integer in the first `4t` bits of each word modulo
`M₀²`. At depth zero it copies the selected residue `ν` times. At positive depth `Kept` determines
the output cone, `IsNode` adds the identity chains, and `evalLayers` builds the bundles. Each lane
selects 33 samples with replacement per operand, forms the decoder circuit and runs it through
the transition slots with fresh coins. On the clear branch Eval reads the first bit of each
word, using zero for an empty word, and evaluates the NAND circuit on those bits.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability

/-! ### What fixes the scheme -/

/-- **The data that fix the levelled scheme**: a template `(α, θ, δ')` (`def:params`) and a pair of
lane-circuit generators (L10′), `nandGen (t, N, (𝐜^{(1)}, …, 𝐜^{(66)}))` and
`identGen (t, N, (𝐜^{(1)}, …, 𝐜^{(33)}))`, the circuits of `lem:dec-circuit`(b) when they satisfy
`IsLaneCircuitGenerator`. -/
structure LevelledSetup where
  /-- The exponent `α` of the LPN dimension. -/
  alpha : ℚ
  /-- The exponent `θ` of the Paillier primes. -/
  theta : ℚ
  /-- The exponent `δ'` of the replacement rate. -/
  delta' : ℚ
  /-- The generator of NAND-type lane circuits. -/
  nandGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit
  /-- The generator of identity-type lane circuits. -/
  identGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit

namespace LevelledSetup

variable (S : LevelledSetup)

/-- The parameters of `def:params` at `λ`. -/
noncomputable def prm (lam : ℕ) : SchemeParams := params S.alpha S.theta S.delta' lam

/-- The transition parameters (`def:transition-params`) of the parameters at `λ`. -/
noncomputable def tp (lam : ℕ) : TransitionParams := (S.prm lam).toTransitionParams

/-- The setup tests pass at `λ` (`def:setup-tests`); otherwise the scheme is on its clear branch. -/
def Tests (lam : ℕ) : Prop := SetupTests S.alpha S.theta S.delta' lam

end LevelledSetup

/-! ### Words and numbers -/

/-- **An integer written with exactly `k` bits**, least significant first ("An integer in `[0, N²)`
is written with `4t` bits, since `N² < 2^{4t}`"). Only the low `k` bits are written. -/
def writeBits (k c : ℕ) : List Bool := List.ofFn fun i : Fin k => c.testBit i

/-- The residue of an ordinary Eval input word after reading its first `4t` bits, least
significant bit first, as required by `cons:levelled`. -/
def readInputResidue (t N : ℕ) (word : List Bool) : ℕ :=
  natOfBits (word.take (4 * t)) % N ^ 2

/-- The exponent `k_r` of the replacement rate, `τ_r = 2^{-k_r}` (`def:params`(4): `τ_r` is an
integral power of two; `lem:samplers`(d): the branch of `𝒟_{τ_r}` is drawn from `log(1/τ_r)` fair
bits). Read off `τ_r` by Mathlib's integer logarithm; `0` if `τ_r ≥ 1`. -/
noncomputable def tauExp (P : SchemeParams) (r : ℕ) : ℕ := (-Int.log 2 (P.tau r)).toNat

/-! ### Fixed orders of primes, indicator variables and sets of variables -/

/-- The primes of `ℛ`, in increasing order. -/
noncomputable def rList (π : TransitionParams) : List ℕ := π.R.sort (· ≤ ·)

/-- The primes of `𝒫`, in increasing order. -/
noncomputable def pList (π : TransitionParams) : List ℕ := π.P.sort (· ≤ ·)

/-- The indicator variables `z_{r,j,a}` of the prime `r`, as triples `(r, j, a)` with `j < d_r` and
`1 ≤ a < r`, in increasing order of `j`, then `a`. -/
def varTriplesOf (π : TransitionParams) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (π.d r)).flatMap fun j => (List.range' 1 (r - 1)).map fun a => (r, j, a)

/-- All indicator variables, as triples, by increasing `r ∈ ℛ`. -/
noncomputable def varTriples (π : TransitionParams) : List (ℕ × ℕ × ℕ) :=
  (rList π).flatMap (varTriplesOf π)

/-- A triple as an indicator variable, if it is one. -/
def toVar (π : TransitionParams) (x : ℕ × ℕ × ℕ) : Option (Var π) :=
  if h : x ∈ π.varSet then some ⟨x, h⟩ else none

/-- The evaluation key's monomials `I ∈ ℐ` in the order in `def:dictionary`.
Key generation and evaluation use the same `dictionaryList` to index their monomials. -/
noncomputable def monomialSets (π : TransitionParams) : List (Finset (Var π)) :=
  dictionaryList π

/-! ### Keys -/

/-- **The public part of one transition key, as data** (`def:transition-key`: "Its public part is
`N`, `N'`, the pairs `(𝐀_r, 𝐲_r)` and the `J` units `Enc_{N'}(z_I)`"): the moduli; for each
`r ∈ ℛ` in increasing order, the `4t` rows of `𝐀_r` (each `d_r` entries in `[0, r)`) and the `4t`
entries of `𝐲_r`; the `J` units, as residues modulo `N'²`, in the order of `monomialSets`. -/
structure TransitionData where
  /-- The modulus `N` the key leaves. -/
  N : ℕ
  /-- The modulus `N'` the key enters. -/
  N' : ℕ
  /-- The matrices `𝐀_r`, by `r`, row by row. -/
  A : List (List (List ℕ))
  /-- The masked exponents `𝐲_r`, by `r`. -/
  y : List (List ℕ)
  /-- The units `Enc_{N'}(z_I)`, in the order of `monomialSets`. -/
  monomials : List ℕ
  deriving Inhabited

/-- **The public part of a transition key** (`TransitionPublic`, as the transition and slot
definitions read it) of the data `d`: entries read by position (`r` by its position in `rList`, `I`
by its position in `monomialSets`); `0` (resp. `1` for a unit) outside the data. -/
noncomputable def TransitionData.toPublic (π : TransitionParams) (d : TransitionData) :
    TransitionPublic π where
  N := d.N
  N' := d.N'
  A r := Matrix.of fun i j =>
    ((((d.A.getD ((rList π).idxOf r) []).getD i []).getD j 0 : ℕ) : ZMod r)
  y r i := (((d.y.getD ((rList π).idxOf r) []).getD i 0 : ℕ) : ZMod r)
  monomials I := d.monomials.getD ((monomialSets π).idxOf I) 1

/-- **The evaluation key on the ordinary branch** (KeyGen step 4: "all moduli, the encrypted key
bits and the public parts of the transition keys"): the boundary moduli `M_0, …, M_L`; for each
layer `ι < L` the inner moduli `N_{ι,0}, …, N_{ι,Γ-1}`, the encrypted key bits
`ĉ_{ι,0}, …, ĉ_{ι,4t-1}`, and the public parts of the `Γ` transition keys from `N_{ι,h}` to
`N_{ι,h+1}` (`N_{ι,Γ} = M_{ι+1}`). -/
structure EvalKey where
  /-- `M_0, …, M_L`. -/
  boundary : List ℕ
  /-- For each layer `ι < L`: `N_{ι,0}, …, N_{ι,Γ-1}`. -/
  inner : List (List ℕ)
  /-- For each layer `ι < L`: `ĉ_{ι,0}, …, ĉ_{ι,4t-1}`, residues modulo `N_{ι,0}²`. -/
  keyBits : List (List ℕ)
  /-- For each layer `ι < L` and `h < Γ`: the public part of the transition key from `N_{ι,h}` to
  `N_{ι,h+1}`. -/
  transitions : List (List TransitionData)

/-- **The public key**: empty on the clear branch; otherwise the modulus `M_0` (`0` for a dummy
key). -/
inductive PublicKey where
  /-- The empty key of the clear branch. -/
  | empty
  /-- `pk = M_0` (`0` for a dummy key). -/
  | modulus (M : ℕ)

/-- **The evaluation key**: empty on the clear branch, `0` for a dummy key, and otherwise an
`EvalKey`. -/
inductive EvaluationKey where
  /-- The empty key of the clear branch. -/
  | empty
  /-- `evk = 0`, the evaluation key of a dummy key. -/
  | zero
  /-- The evaluation key of the ordinary branch. -/
  | key (k : EvalKey)

/-- **The secret key** is empty on the clear branch and a pair of numbers below `2^t` on the
ordinary branch. The numbers are the factors of `M_L` or the zeros of a dummy key. The internal
machine codec `encSecretKey` includes a tag and the binary encodings of the numbers. The wrapper
for `thm:p1-levelled` writes the two ordinary factors with exactly `t` bits each. -/
inductive SecretKey where
  /-- The empty key of the clear branch. -/
  | empty
  /-- `sk = (p, q)`. -/
  | factors (p q : ℕ)

/-- **The output of KeyGen**: `(pk, evk, sk)`. -/
structure Keys where
  /-- The public key. -/
  pk : PublicKey
  /-- The evaluation key. -/
  evk : EvaluationKey
  /-- The secret key. -/
  sk : SecretKey

namespace Keys

/-- The empty keys of the clear branch. -/
def clear : Keys := ⟨.empty, .empty, .empty⟩

/-- **A dummy key** (KeyGen step 1): `pk = 0`, `evk = 0` and, as `sk`, the factors `(0, 0)` (the
paper's "`2t` zero bits"; see `SecretKey` for the encoding). -/
def dummy : Keys := ⟨.modulus 0, .zero, .factors 0 0⟩

/-- The keys are a dummy key. -/
def IsDummy (k : Keys) : Prop := k.evk = .zero

end Keys

/-! ### Paillier encryptions with drawn randomizers -/

/-- `Enc_N(μ) = [(1+N)^{[μ]_N} ρ^N]_{N²}` with the randomizer `ρ` drawn by the unit sampler for
`N`, as a residue in `[0, N²)`. -/
noncomputable def drawEncrypt (t N : ℕ) (μ : ℤ) : DrawComp ℕ := do
  let ρ ← drawUnit t N
  pure (encrypt N μ (ρ : ZMod (N ^ 2))).val

/-- The clean bit encryption `Enc_N(⌊N/2⌋ b)` (Preliminaries, "Bits as half turns"). -/
noncomputable def drawCleanBit (t N : ℕ) (b : Bool) : DrawComp ℕ :=
  drawEncrypt t N (if b then ((N / 2 : ℕ) : ℤ) else 0)

/-! ### KeyGen -/

/-- **The encrypted key bits of one layer** (KeyGen step 2): `Enc_N(⌊N/2⌋ x_i)` for `i < 4t`, under
`N = N_{ι,0}`, where `x` are the bits of `D_{M_ι}`. -/
noncomputable def drawKeyBits (t N : ℕ) (x : ℕ → Bool) : DrawComp (List ℕ) :=
  (List.range (4 * t)).mapM fun i => drawCleanBit t N (x i)

/-- The weight cap (KeyGen step 3): the mask `𝐟_r` is replaced by `𝟎` if `wt(𝐟_r) > w_r`. -/
def capMask (w : ℕ) (f : List ℕ) : List ℕ :=
  if w < (f.filter fun a => a ≠ 0).length then List.replicate f.length 0 else f

/-- `𝐲_r = 𝐀_r 𝐟_r + 𝐱` in `𝔽_r^{4t}`, with the bits `x` read in `𝔽_r`, as least residues. -/
def maskedExponent (t r : ℕ) (A : List (List ℕ)) (f : List ℕ) (x : ℕ → Bool) : List ℕ :=
  (List.range (4 * t)).map fun i =>
    (((A.getD i []).zipWith (· * ·) f).sum + (if x i then 1 else 0)) % r

/-- **The matrices, masks and masked exponents of one transition key** (KeyGen step 3): for each
`r ∈ ℛ` in increasing order, `𝐀_r` with entries from the field sampler (`4t` rows of `d_r`), `𝐟_r`
with `d_r` independent coordinates drawn by `drawNoise` (each of law `𝒟_{τ_r}` with exact draws, and
up to the field sampler's exhaustion with capped draws), replaced by `𝟎` if `wt(𝐟_r) > w_r`, and
`𝐲_r = 𝐀_r 𝐟_r + 𝐱`, where `x` are the bits of `D^{(Q)}_N`. Returns the lists `(𝐀_r)_r`, `(𝐟_r)_r`
(the secret mask) and `(𝐲_r)_r`. Two caps are involved: the samplers' caps on the number of draws,
which exact draws remove, and the **weight cap** `w_r` (`capMask`), which is part of the scheme and
stays under exact draws: even with exact draws the mask has the capped law (`cappedMask` of
`Defs/Hybrids.lean`), not `𝒟_{τ_r}^{d_r}` (gate 1b external audit, group 2, finding 1 and note N3). -/
noncomputable def drawMasked (P : SchemeParams) (x : ℕ → Bool) :
    DrawComp (List (List (List ℕ)) × List (List ℕ) × List (List ℕ)) := do
  let π := P.toTransitionParams
  let rows ← (rList π).mapM fun r => do
    let A ← (List.range (4 * π.t)).mapM fun _ => (List.range (π.d r)).mapM fun _ =>
      drawField π.t r
    let f ← (List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)
    let f := capMask (π.w r) f
    pure (A, f, maskedExponent π.t r A f x)
  pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))

/-- `z_I(𝐟)`, the value of the monomial `z_I` at the true point of the mask `𝐟` (given by `r` in
the order of `rList`): `1` if `f_{r,j} = a` for every `z_{r,j,a} ∈ I`, else `0`. -/
noncomputable def monomialValue (π : TransitionParams) (f : List (List ℕ)) (I : Finset (Var π)) :
    ℕ := by
  classical
  exact if ∀ v ∈ I, (f.getD ((rList π).idxOf v.r) []).getD v.j 0 = v.a then 1 else 0

/-- **The monomial encryptions of one transition key** (KeyGen step 3): `Enc_{N'}(z_I(𝐟))` for every
set `I` in the dictionary, in the order of `monomialSets`. -/
noncomputable def drawMonomials (π : TransitionParams) (N' : ℕ) (f : List (List ℕ)) :
    DrawComp (List ℕ) :=
  (monomialSets π).mapM fun I => drawEncrypt π.t N' (monomialValue π f I)

/-- **One transition key from `N` to `N'`** (KeyGen step 3), with `𝐱` the bits of `D^{(Q)}_N`:
its public part and its secret mask. -/
noncomputable def drawTransition (P : SchemeParams) (N N' : ℕ) :
    DrawComp (TransitionData × List (List ℕ)) := do
  let π := P.toTransitionParams
  let m ← drawMasked P fun i => (decExp N π.Q).testBit i
  let mons ← drawMonomials π N' m.2.1
  pure (⟨N, N', m.1, m.2.2, mons⟩, m.2.1)

/-- The modulus of a pair of factors. -/
def modOf (pq : ℕ × ℕ) : ℕ := pq.1 * pq.2

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- **KeyGen** (`cons:levelled`) on `1^λ` and `1^L`. On the clear branch, empty keys. Otherwise:
1. sample the boundary moduli `M_0, …, M_L` and, for each layer `ι < L`, the inner moduli
   `N_{ι,0}, …, N_{ι,Γ-1}` with the prime sampler (`N_{ι,Γ} = M_{ι+1}`); if a prime sampler is
   exhausted, output a dummy key;
2. for each layer `ι < L`, the encrypted key bits `ĉ_{ι,i} = Enc_{N_{ι,0}}(⌊N_{ι,0}/2⌋ x^{(ι)}_i)`,
   `x^{(ι)}` the bits of `D_{M_ι}`;
3. for each layer `ι < L` and `h < Γ`, a transition key from `N_{ι,h}` to `N_{ι,h+1}`. Each
   `drawTransition` has fresh sampler requests, so the transition keys are independent given the
   moduli, under capped and exact draws alike.
4. `pk = M_0`, `evk` (all moduli, the encrypted key bits, the public parts of the transition keys),
   `sk = (p, q)`, the factors of `M_L`.
KeyGen does not use `ν_L`. -/
noncomputable def keyGen (lam L : ℕ) : DrawComp Keys :=
  if S.Tests lam then do
    let P := S.prm lam
    let t := P.t
    let Γ := P.Gamma
    let bnd ← (List.range (L + 1)).mapM fun _ => drawModulus t (logLam lam)
    let inn ← (List.range L).mapM fun _ => (List.range Γ).mapM fun _ => drawModulus t (logLam lam)
    match bnd.mapM id, inn.mapM (·.mapM id) with
    | some bnd, some inn =>
      let M : ℕ → ℕ := fun ι => modOf (bnd.getD ι (0, 0))
      let Nm : ℕ → ℕ → ℕ := fun ι h => if h < Γ then modOf ((inn.getD ι []).getD h (0, 0))
        else M (ι + 1)
      let keyBits ← (List.range L).mapM fun ι =>
        drawKeyBits t (Nm ι 0) fun i => (decExpOne (M ι)).testBit i
      let trans ← (List.range L).mapM fun ι => (List.range Γ).mapM fun h =>
        drawTransition P (Nm ι h) (Nm ι (h + 1))
      pure
        { pk := .modulus (M 0)
          evk := .key
            { boundary := (List.range (L + 1)).map M
              inner := (List.range L).map fun ι => (List.range Γ).map (Nm ι)
              keyBits := keyBits
              transitions := trans.map fun l => l.map Prod.fst }
          sk := .factors (bnd.getD L (0, 0)).1 (bnd.getD L (0, 0)).2 }
    | _, _ => pure Keys.dummy
  else pure Keys.clear

open Classical in
/-- **Enc** (`cons:levelled`) on `pk = M_0` and a bit `b`: the unit `Enc_{M_0}(⌊M_0/2⌋ b)`, written
with `4t` bits; with a dummy key, `4t` zeros; on the clear branch, the bit `b`. -/
noncomputable def enc (lam : ℕ) (pk : PublicKey) (b : Bool) : DrawComp (List Bool) :=
  if S.Tests lam then
    match pk with
    | .modulus M =>
      if M = 0 then pure (List.replicate (4 * (S.prm lam).t) false)
      else writeBits (4 * (S.prm lam).t) <$> drawCleanBit (S.prm lam).t M b
    | .empty => pure (List.replicate (4 * (S.prm lam).t) false)
  else pure [b]

end LevelledSetup

/-! ### The procedure Lane -/

/-- The lift coins of one decryption polynomial, as a list of requests: for each `P ∈ 𝒫`, `r ∈ ℛ`
(increasing) and indicator variable `z_{r,j,a}` of `r` (in the order of `varTriplesOf`), the key
`(P, r, (r, j, a))`. A read at `r` draws `d_r (r - 1)` coins, a decryption polynomial `K V`. -/
noncomputable def decCoinKeys (π : TransitionParams) : List (ℕ × ℕ × (ℕ × ℕ × ℕ)) :=
  (pList π).flatMap fun P => (rList π).flatMap fun r => (varTriplesOf π r).map fun v => (P, r, v)

/-- The all-zero coins of one decryption polynomial (used where no coins are drawn: the second
operand of an identity slot, and constant slots). -/
def zeroDecCoins (π : TransitionParams) : DecCoins π :=
  fun _ _ _ => ⟨0, lt_max_of_lt_right Nat.one_pos⟩

/-- The coins of one decryption polynomial given as a list of values in the order of
`decCoinKeys` (values reduced modulo `r`; `0` where the list has none). -/
noncomputable def decCoinsOf (π : TransitionParams) (vals : List ℕ) : DecCoins π :=
  fun P r v => ⟨(vals.getD ((decCoinKeys π).idxOf (P.1, r.1, v.1)) 0) % max r.1 1,
    Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- **The lift coins of one decryption polynomial**, each drawn by the field sampler for its prime
`r` ("fresh coins at every read"; `lem:samplers`(c)); a coin of a read at `r` is used only for the
variables of `r`. It makes `d_r (r - 1)` field requests per read and `K V` per decryption
polynomial. A levelled lane uses at most `2 H K V` requests, within the `3 H K_* V` count of
test (10). The coins of the variables of the
other primes are `0` (`decCoinsOf`), not uniform: the full table `DecCoins` is not uniform, only its
marginal on the coordinates each read uses is, and that marginal is what the read's law depends on
(`liftedRead` ignores the other coordinates); a proof applying `lem:interval-failure` (stated for
uniform coins) identifies that marginal first (gate 1b external audit, group 1, note G1-6).
**Uniform only with exact draws, or conditioned on success**: that marginal is uniform (independent
coordinates, each uniform on `[0, r)`) with exact field draws (`DrawComp.exactEval`), or under the
capped draws of `DrawComp.run` conditioned on every field draw succeeding. Under the capped draws
themselves an exhausted draw gives the fallback coin `0` (`drawField`), so each coordinate is `0`
with the extra probability of exhaustion (below `2^{-t²}` per draw when `t ≥ 64`,
`lem:samplers`(c)); a proof that invokes a uniform-coin lemma first passes to exact draws
(`lem:samplers`(f)) or conditions on success (gate 1 delta, external audit, group 1, note 7). -/
noncomputable def drawDecCoins (π : TransitionParams) : DrawComp (DecCoins π) := do
  let vals ← (decCoinKeys π).mapM fun k => drawField π.t k.2.1
  pure (decCoinsOf π vals)

/-- The lift coins of one slot: two decryption polynomials for a NAND slot, one for an identity
slot, none for a constant slot. -/
noncomputable def drawSlotCoins (π : TransitionParams) : LevelGate → DrawComp (SlotCoins π)
  | .nand _ _ => do
    let c₀ ← drawDecCoins π
    let c₁ ← drawDecCoins π
    pure ![c₀, c₁]
  | .id _ => do
    let c₀ ← drawDecCoins π
    pure ![c₀, zeroDecCoins π]
  | .const _ => pure fun _ => zeroDecCoins π

/-- **The lift coins of a run** of a circuit with levels, slot by slot: fresh coins for every slot,
indexed by (level `h`, position `k` of the gate at level `h + 1`), as `runSlots` reads them. -/
noncomputable def drawRunCoins (π : TransitionParams) (C : LeveledCircuit) :
    DrawComp (ℕ → ℕ → SlotCoins π) := do
  let raw ← C.layers.mapM fun layer => layer.mapM (drawSlotCoins π)
  pure fun h k => (raw.getD h []).getD k fun _ => zeroDecCoins π

/-- **Running a lane circuit** (Lane step 3; `lem:one-lane`): run `C` slot by slot (`runSlots`)
along the transition keys `keys h` (`h < Γ`) on the input units `inputs`, with lift coins drawn by
the capped field sampler; return the residue of its output wire (position `0` at level `Γ`). -/
noncomputable def laneRun (π : TransitionParams) (Γ : ℕ) (keys : ℕ → TransitionPublic π)
    (C : LeveledCircuit) (inputs : List ℕ) : DrawComp ℕ := do
  let coins ← drawRunCoins π C
  pure ((runSlots keys C inputs coins Γ).getD 0 0)

/-- A uniform lane index of a bundle of `n` lanes, from `⌊log n⌋` fair bits; exact when `n` is a
power of two (`lem:samplers`(d)), as every bundle of the scheme. -/
def selectIndex (n : ℕ) : DrawComp ℕ := drawBits (Nat.log 2 n)

/-- One uniform selection of a lane of the bundle `B` (Lane step 1). -/
def selectLane (B : List ℕ) : DrawComp ℕ := do
  let i ← selectIndex B.length
  pure (B.getD i 0)

/-- The type of a node of the levelized circuit: NAND or identity. -/
inductive NodeType where
  /-- A NAND node: two operands. -/
  | nand
  /-- An identity node: one operand. -/
  | ident
  deriving DecidableEq

namespace LevelledSetup

variable (S : LevelledSetup)

/-- **The procedure Lane** (`cons:levelled`) at layer `ι + 1`, on a type and the operand bundles
under `M_ι` (two for a NAND node, one for an identity node):
1. from each operand bundle, select `33` lanes uniformly and independently, with replacement;
2. for every selected lane `c`, compute `c_i = [c^{2^i}]_{M_ι²}` for `i < 4t`, and form the circuit
   `𝓛` of the generators for `N = M_ι`, the type and these lists (`33` per operand, in order);
3. run `𝓛` slot by slot along the transition keys of layer `ι`, from `N_{ι,0}` to
   `N_{ι,Γ} = M_{ι+1}`, with the encrypted key bits `ĉ_{ι,0}, …, ĉ_{ι,4t-1}` as its input units and
   fresh coins at every read; output the unit modulo `M_{ι+1}²` of its output wire. -/
noncomputable def lane (lam : ℕ) (ek : EvalKey) (ι : ℕ) (ty : NodeType)
    (operands : List (List ℕ)) : DrawComp ℕ := do
  let t := (S.prm lam).t
  let M := ek.boundary.getD ι 0
  let sel ← operands.mapM fun B => (List.range 33).mapM fun _ => selectLane B
  let lists := sel.flatten.map fun c =>
    List.ofFn fun i : Fin (4 * t) => squarings M (c : ZMod (M ^ 2)) i
  let C := match ty with
    | .nand => S.nandGen (t, M, lists)
    | .ident => S.identGen (t, M, lists)
  laneRun (S.tp lam) (S.prm lam).Gamma
    (fun h => ((ek.transitions.getD ι []).getD h default).toPublic (S.tp lam)) C
    (ek.keyBits.getD ι [])

end LevelledSetup

/-! ### Levelization of the circuit given to Eval -/

section Levelize

variable {ℓ : ℕ} (C : Circuit nandSignature ℓ 1)

/-- The output wire of `C`. -/
def outWire : Wire ℓ C.size := C.outputs 0

/-- The gate `g` of `C` reads the wire `w` (one of its two argument wires). -/
def GateReads (g : Fin C.size) (w : Wire ℓ C.size) : Prop :=
  ∃ k, (C.program.lines g).wires k = w

/-- **There is a path from the wire `w` to the output** (Eval, "Levelize": "Delete every gate from
which there is no path to the output of `C`"): `w` is the output wire, or a wire read by a gate from
which there is such a path. -/
def Kept (w : Wire ℓ C.size) : Prop :=
  Relation.ReflTransGen (fun u w' => ∃ g, u = Wire.gate g ∧ GateReads C g w') (outWire C) w

/-- **The layer of a wire**: `0` for an input wire, and for a gate the largest number of gates on a
path from an input wire to it (cslib's gate depth). -/
def layerOf (w : Wire ℓ C.size) : ℕ := C.program.wireDepths w

open Classical in
/-- The largest layer of a remaining (kept) gate that reads `w`, and `0` if none does. -/
noncomputable def topConsumer (w : Wire ℓ C.size) : ℕ :=
  (Finset.univ.filter fun g => Kept C (.gate g) ∧ GateReads C g w).sup
    fun g => layerOf C (.gate g)

/-- **The nodes of the levelized circuit `C'`** with layers `0, …, L` (Eval, "Levelize"): the node
(`w`, `k`) is the input wire or remaining gate `w` at its own layer `k`, or the identity node at
layer `k` of the chain from `w` — added when consumers of `w` lie more than one layer above it, at
every layer strictly between that of `w` and that of its highest consumer — or of the chain that
extends the output up to layer `L`. -/
def IsNode (L : ℕ) (w : Wire ℓ C.size) (k : ℕ) : Prop :=
  k ≤ L ∧ ((∃ i, w = Wire.input i) ∨ Kept C w) ∧
    (k = layerOf C w ∨ (layerOf C w < k ∧ k < topConsumer C w) ∨
      (w = outWire C ∧ layerOf C w < k))

/-- **The operand wires of the node (`w`, `k`)**, `k ≥ 1`: a remaining gate at its own layer is a
NAND node, whose operands are the nodes one layer below of its two argument wires; every other node
of a positive layer is an identity node, whose operand is the node of the same chain one layer
below. (A consumer reads the node of the chain one layer below it.) The function is total; it is
read only at nodes (`IsNode`). -/
def operandWires (w : Wire ℓ C.size) (k : ℕ) : List (Wire ℓ C.size) :=
  match w with
  | .gate g =>
    if layerOf C (.gate g) = k then [(C.program.lines g).wires 0, (C.program.lines g).wires 1]
    else [w]
  | .input _ => [w]

/-- **The type of the node (`w`, `k`)**, `k ≥ 1`: NAND for a remaining gate at its own layer,
identity for the other nodes of the positive layers. The function is total; it is read only at
nodes (`IsNode`). -/
def nodeType (w : Wire ℓ C.size) (k : ℕ) : NodeType :=
  match w with
  | .gate g => if layerOf C (.gate g) = k then .nand else .ident
  | .input _ => .ident

/-- The wires of `C`, inputs then gates, in order. -/
def wireList : List (Wire ℓ C.size) :=
  (List.finRange ℓ).map Wire.input ++ (List.finRange C.size).map Wire.gate

/-- **The value of the wire `w` on the input `μ`** (the value `b_u` of the nodes of its chain). -/
def wireValue (μ : Fin ℓ → Bool) (w : Wire ℓ C.size) : Bool :=
  C.program.trace nandInterpretation μ w

end Levelize

/-! ### Eval and Dec -/

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- **The number of lanes of the node (`w`, `k`)** of a positive layer `1 ≤ k ≤ L` (Eval,
"Bundles"): `ν` for the output node (`w` the output wire and `k = L`), `ν_L` for the other nodes of
the positive layers. It is read only there (`nodeBundle`); the nodes of layer `0`, the input wires,
have one lane each (`evalLayers`). -/
noncomputable def laneCount (lam L : ℕ) {ℓ : ℕ} (C : Circuit nandSignature ℓ 1)
    (w : Wire ℓ C.size) (k : ℕ) : ℕ :=
  if w = outWire C ∧ k = L then (S.prm lam).nu else nuL lam L

/-- **The bundle of the node (`w`, `k + 1`)** (Eval, "Bundles"): `laneCount` lanes, each an
independent run of **Lane** at layer `k + 1` on the type of the node and the bundles of its
operands (`prev`, the bundles of the nodes of layer `k`, by wire), all under `M_k`. -/
noncomputable def nodeBundle (lam : ℕ) (ek : EvalKey) (L : ℕ) {ℓ : ℕ}
    (C : Circuit nandSignature ℓ 1) (k : ℕ) (prev : Wire ℓ C.size → List ℕ)
    (w : Wire ℓ C.size) : DrawComp (List ℕ) :=
  (List.range (S.laneCount lam L C w (k + 1))).mapM fun _ =>
    S.lane lam ek k (nodeType C w (k + 1)) ((operandWires C w (k + 1)).map prev)

open Classical in
/-- **One layer of Eval**: from the bundles `prev` of the nodes of layer `k`, the bundles of the
nodes of layer `k + 1` (empty for a wire with no node there), every node with fresh coins. -/
noncomputable def evalLayer (lam : ℕ) (ek : EvalKey) (L : ℕ) {ℓ : ℕ}
    (C : Circuit nandSignature ℓ 1) (k : ℕ) (prev : Wire ℓ C.size → List ℕ) :
    DrawComp (Wire ℓ C.size → List ℕ) := do
  let bundles ← (wireList C).mapM fun w =>
    if IsNode C L w (k + 1) then S.nodeBundle lam ek L C k prev w else pure []
  pure fun w => bundles.getD ((wireList C).idxOf w) []

/-- **The bundles of the nodes of layer `k`** (Eval, "Bundles"): the input wire `i` has the single
lane obtained by `readInputResidue` from its input word, and layers `1, …, k` are computed in
turn. -/
noncomputable def evalLayers (lam : ℕ) (ek : EvalKey) (L : ℕ) {ℓ : ℕ}
    (C : Circuit nandSignature ℓ 1) (cs : List (List Bool)) : ℕ → DrawComp (Wire ℓ C.size → List ℕ)
  | 0 => pure fun w => match w with
    | .input i => [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])]
    | .gate _ => []
  | k + 1 => do
    let prev ← evalLayers lam ek L C cs k
    S.evalLayer lam ek L C k prev

open Classical in
/-- **Eval**, `cons:levelled`, paper-v2 p1_levelled.tex at f8b6d4a6. If the tests fail, the result
is one bit, `C` applied to the first bit of each input word, with zero for an empty word. If the
tests pass and the key is dummy, the result is `4tν` zeros. Given an ordinary key, Eval derives `L`
from the boundary moduli and returns the output node's `ν` lanes, each written in `4t` bits. At
depth zero it repeats the selected input residue modulo `M₀²`. Positive-depth evaluation uses
`evalLayers`, whose input nodes take the same prefix residues.

For an empty key on a passing setup, or an output above layer `L`, the total Lean extension
returns `4tν` zeros. It reads malformed `EvalKey` data with the defaults of their list lookups. -/
noncomputable def eval (lam : ℕ) (evk : EvaluationKey) (C : Σ ℓ, Circuit nandSignature ℓ 1)
    (cs : List (List Bool)) : DrawComp (List Bool) :=
  if S.Tests lam then
    let t := (S.prm lam).t
    let ν := (S.prm lam).nu
    match evk with
    | .key ek =>
      let L := ek.boundary.length - 1
      if L = 0 then
        pure (match outWire C.2 with
          | .input i =>
            (List.replicate ν (readInputResidue t (ek.boundary.getD 0 0) (cs.getD i []))).flatMap
              (writeBits (4 * t))
          | .gate _ => List.replicate (4 * t * ν) false)
      else do
        let bundles ← S.evalLayers lam ek L C.2 cs L
        let out := bundles (outWire C.2)
        pure ((List.ofFn fun k : Fin ν => out.getD k 0).flatMap (writeBits (4 * t)))
    | _ => pure (List.replicate (4 * t * ν) false)
  else pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0]

end LevelledSetup

/-- `D_N = φ(N) · [φ(N)^{-1}]_N` computed from the factors, with `φ(N) = (p - 1)(q - 1)` (Dec reads
`sk = (p, q)`); for `p ≠ q` primes it is `decExpOne (p q)`. -/
def decExpOfFactors (p q : ℕ) : ℕ :=
  (p - 1) * (q - 1) * ((((p - 1) * (q - 1) : ℕ) : ZMod (p * q))⁻¹).val

/-- **The bit of one lane** in Dec: `0` if `c` is not a unit modulo `N²`; otherwise the decoded bit
of the plaintext `μ` read from `[c^D]_{N²} = 1 + Nμ` (`lem:paillier`(c)), `D = D_N`. -/
def laneBit (N D c : ℕ) : Bool :=
  if Nat.Coprime c N then decodeBit N ((((c : ZMod (N ^ 2)) ^ D).val - 1) / N) else false

/-- The majority of a list of bits, with ties going to `0`. -/
def majorityBit (bits : List Bool) : Bool := decide (bits.length < 2 * bits.count true)

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- **Dec** (`cons:levelled`) on `sk = (p, q)` reads the word as `ν` blocks of `4t` bits, with
implicit zero padding if it ends early. It returns the majority of the decoded bits, counting
non-units and ties as zero. With a dummy key it returns zero. On the clear branch it returns the
first bit, with zero for an empty word. -/
noncomputable def dec (lam : ℕ) (sk : SecretKey) (c : List Bool) : Bool :=
  if S.Tests lam then
    match sk with
    | .factors p q =>
      if p * q = 0 then false
      else majorityBit (List.ofFn fun k : Fin (S.prm lam).nu =>
        laneBit (p * q) (decExpOfFactors p q)
          (natOfBits ((c.drop (4 * (S.prm lam).t * k)).take (4 * (S.prm lam).t))))
    | .empty => false
  else c.headD false

/-! ### Correctness experiment and the IND-CPA view -/

/-- **The correctness experiment** (`def:lhe`(i), `thm:levelled-correct`(i)): `KeyGen(1^λ, 1^L)`,
fresh encryptions of the bits `μ_1, …, μ_ℓ`, `Eval` of `C` on them, `Dec`; `true` when the result
differs from `C(μ)`. Over all the coins of the four algorithms. -/
noncomputable def correctnessError (lam L : ℕ) (C : Σ ℓ, Circuit nandSignature ℓ 1)
    (μ : Fin C.1 → Bool) : Cslib.Crypto.Experiment :=
  DrawComp.run do
    let keys ← S.keyGen lam L
    let cs ← (List.finRange C.1).mapM fun i => S.enc lam keys.pk (μ i)
    let c' ← S.eval lam keys.evk C cs
    pure (S.dec lam keys.sk c' != C.2.eval nandInterpretation μ 0)

end LevelledSetup

/-- **The adversary's view** in IND-CPA with the evaluation key public: `(pk, evk, Enc(pk, b))`. -/
structure View where
  /-- The public key. -/
  pk : PublicKey
  /-- The evaluation key. -/
  evk : EvaluationKey
  /-- The challenge ciphertext. -/
  challenge : List Bool

namespace LevelledSetup

variable (S : LevelledSetup)

/-- **The view** `(pk, evk, Enc(pk, b))` with `(pk, evk, sk) ← KeyGen(1^λ, 1^L)`. -/
noncomputable def view (lam L : ℕ) (b : Bool) : DrawComp View := do
  let keys ← S.keyGen lam L
  let c ← S.enc lam keys.pk b
  pure ⟨keys.pk, keys.evk, c⟩

end LevelledSetup

/-! ### Bundles -/

open Classical in
/-- A bundle under `N` is **good for the bit `b`**: at least `7/8` of its lanes are units modulo
`N²` whose decoded bit is `b` (section "Correctness, compactness and efficiency", before
`lem:lanes`). -/
def GoodBundle (N : ℕ) (B : List ℕ) (b : Bool) : Prop :=
  7 * B.length ≤
    8 * (B.filter fun c => decide (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)).length

end LevelledHE

end
