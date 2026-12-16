module

public import LevelledHE.Defs.Amplifier
public import LevelledHE.Defs.Paillier

/-!
# The two kinds of hybrid step (`lem:mask-hybrid`, `lem:paillier-hybrid`)

`lem:mask-hybrid` and `lem:paillier-hybrid`, paper-v2 p1_security.tex at f8b6d4a6.
At failed setups the statement of the mask hybrid uses the same uniform law on both sides.
Each Paillier challenge law draws its fresh uniform unit independently of the simulator run
conditional on the modulus `N`.

Each hybrid step compares two input laws of an adversary. Both start from the output of a
simulator `𝖲𝗂𝗆_λ`, "a circuit with random coins, of size polynomial in `λ`", whose output `𝖺𝗎𝗑`
stands for the rest of the adversary's view. The definitions below take the simulator's output
law as an argument; the statements take the simulator as a machine with advice (decision L1) and
pass its output law here. The simulator's output is one word encoding a tuple, both components
from one run (one input, one sequence of coins), which is the machine form of the paper's
"auxiliary circuits of reductions whose outputs are tuples" (`prelims.tex`, "Circuits and
classical adversaries"): "such a circuit has a list of output wires, which share its input
and its random coins, and each component of the tuple is written in binary on some of them".

- **One mask hybrid** (`lem:mask-hybrid`): the simulator outputs `(𝖺𝗎𝗑, 𝐱)`, `𝐱 ∈ 𝔽_r^{4t}`
  (as a list of natural numbers, read modulo `r` by `vecOfList`); the two laws are those of
  `(𝖺𝗎𝗑, A_r, A_r f_r + 𝐱)` (`maskRealWord`) and `(𝖺𝗎𝗑, A_r, u)` (`maskRandomWord`), with `A_r`
  uniform in `𝔽_r^{4t×d_r}`, `u` uniform in `𝔽_r^{4t}`, and `f_r` of law `𝒟_{τ_r}^{d_r}` replaced
  by `0` if its weight exceeds `w` (`cappedMask`), all independent of each other and of the
  simulator's output. Encoded by `encMaskInput`.
- **One Paillier hybrid** (`lem:paillier-hybrid`): `N = p q` with `(p, q)` of the law of `asm:dcr`
  (`dcrModulusLaw t`), the simulator outputs `(𝖺𝗎𝗑, μ)` on input `N`, and the two laws are those of
  `(N, 𝖺𝗎𝗑, Enc_N(μ))` (`paillierRealWord`, a fresh uniform randomizer) and `(N, 𝖺𝗎𝗑, υ)`
  (`paillierRandomWord`, `υ` uniform in `ℤ_{N²}^*`). Encoded by `encPaillierInput`.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Matrix

/-! ### One mask hybrid -/

/-- **The law of a capped mask** (`lem:mask-hybrid`, and `cons:levelled`, KeyGen step 3): `f` of law
`𝒟_τ^d`, replaced by `0` if `wt(f) > w`. -/
noncomputable def cappedMask (r : ℕ) [NeZero r] (τ : ℝ) (d w : ℕ) : PMF (Fin d → ZMod r) :=
  (replacementNoiseVec r τ d).map fun f => if hammingNorm f ≤ w then f else 0

/-- **A vector of `𝔽_r^k` from a list of natural numbers**: the `i`-th entry is the `i`-th element
of the list read modulo `r`, and `0` past the end of the list. It reads the simulator's output `𝐱`
in `lem:mask-hybrid`; every vector of `𝔽_r^k` is `vecOfList` of the list of its least
representatives. -/
def vecOfList (r k : ℕ) (xs : List ℕ) : Fin k → ZMod r :=
  fun i => ((xs.getD i 0 : ℕ) : ZMod r)

/-- The encoding of an input `(𝖺𝗎𝗑, A, y)` of the adversary in `lem:mask-hybrid`, with `𝖺𝗎𝗑` a bit
word, `A ∈ 𝔽_r^{k×d}` and `y ∈ 𝔽_r^k`: the word `𝖺𝗎𝗑` (framed), then `(A, y)` in the layout of an
LPN instance (`encLPNInput`: `A` row by row, then `y`, least representatives in binary). -/
abbrev encMaskInput (r k d : ℕ) :
    List Bool × (Matrix (Fin k) (Fin d) (ZMod r) × (Fin k → ZMod r)) ↪ List Bool :=
  encProd encBits (encLPNInput r k d)

/-- **The real law of one mask hybrid** (`lem:mask-hybrid`), encoded: draw `(𝖺𝗎𝗑, 𝐱)` from the
simulator's output law `sim`, `A` uniform in `𝔽_r^{k×d}` and `f` from `cappedMask r τ d w`, all
independent, and output `(𝖺𝗎𝗑, A, A f + 𝐱)`. The lemma takes `k = 4t`, `d = d_r`, `τ = τ_r`. -/
noncomputable def maskRealWord (r k d : ℕ) [NeZero r] (τ : ℝ) (w : ℕ)
    (sim : PMF (List Bool × List ℕ)) : PMF (List Bool) :=
  sim.bind fun out =>
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A =>
      (cappedMask r τ d w).map fun f => encMaskInput r k d (out.1, A, A *ᵥ f + vecOfList r k out.2)

/-- **The uniform law of one mask hybrid** (`lem:mask-hybrid`), encoded: draw `(𝖺𝗎𝗑, 𝐱)` from `sim`,
`A` uniform in `𝔽_r^{k×d}` and `u` uniform in `𝔽_r^k`, all independent, and output `(𝖺𝗎𝗑, A, u)`. -/
noncomputable def maskRandomWord (r k d : ℕ) [NeZero r] (sim : PMF (List Bool × List ℕ)) :
    PMF (List Bool) :=
  sim.bind fun out =>
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A =>
      (PMF.uniformOfFintype (Fin k → ZMod r)).map fun u => encMaskInput r k d (out.1, A, u)

/-! ### One Paillier hybrid -/

/-- The encoding of an input `(N, 𝖺𝗎𝗑, c)` of the adversary in `lem:paillier-hybrid`: the modulus
`N` in binary, the bit word `𝖺𝗎𝗑`, and the unit `c ∈ ℤ_{N²}^*` as its least representative in
binary. -/
abbrev encPaillierInput : ℕ × List Bool × ℕ ↪ List Bool :=
  encProd encNat (encProd encBits encNat)

/-- **The real law of one Paillier hybrid** (`lem:paillier-hybrid`), encoded: `N = p q` with
`(p, q)` of law `dcrModulusLaw t` (`asm:dcr`), `(𝖺𝗎𝗑, μ)` from the simulator's output law `sim N`
on input `N`, and the fresh encryption `Enc_N(μ) = [(1+N)^{[μ]_N} ρ^N]_{N²}` with `ρ` uniform in
`ℤ_{N²}^*`; output `(N, 𝖺𝗎𝗑, Enc_N(μ))`. -/
noncomputable def paillierRealWord (t : ℕ) (sim : ℕ → PMF (List Bool × ℕ)) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun D =>
    (sim D.modulus).bind fun out =>
      (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun ρ : (ZMod (D.modulus ^ 2))ˣ =>
        encPaillierInput (D.modulus, out.1,
          (encrypt D.modulus (out.2 : ℤ) (ρ : ZMod (D.modulus ^ 2))).val)

/-- **The uniform law of one Paillier hybrid** (`lem:paillier-hybrid`), encoded: `N` and `(𝖺𝗎𝗑, μ)`
as in `paillierRealWord`, and `υ` uniform in `ℤ_{N²}^*`; output `(N, 𝖺𝗎𝗑, υ)`. -/
noncomputable def paillierRandomWord (t : ℕ) (sim : ℕ → PMF (List Bool × ℕ)) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun D =>
    (sim D.modulus).bind fun out =>
      (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun υ : (ZMod (D.modulus ^ 2))ˣ =>
        encPaillierInput (D.modulus, out.1, (υ : ZMod (D.modulus ^ 2)).val)

end LevelledHE

end
