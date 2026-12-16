module

public import LevelledHE.Defs.LevelledMachines

/-!
# Slot outputs with given or capped lift coins

`lem:slot-cost`, paper-v2 p1_levelled.tex at f8b6d4a6. The machine interface returns the
dictionary coefficients of the residue polynomials of one read or of a decryption polynomial.
For a slot it returns the dictionary coefficients of `Ψ` together with the output residue.

The given-coin computations are `readComputation`, `decPolyComputation` and
`slotComputationWithCoefficients` in `Defs/LevelledMachines.lean`. Their drawn-coin variants
use the capped field sampler for each requested prime via `DrawComp.run`. One read at `r` needs
`d_r(r-1)` coins in variable order. One decryption polynomial uses the coins indexed by
`decCoinKeys`. A NAND slot draws two independent lists, an identity slot draws one and a
constant slot draws none. The unused lists are filled with zeros. The corresponding supported
input predicates describe the public data and their ranges.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Turing.MultiTapeTM

/-! ### The draws of the lift coins -/

/-- **The lift coins of one lifted read at `r`**, drawn by the capped field sampler for `r`: one coin
for every indicator variable `z_{r,j,a}` of `r`, in the order of `varTriplesOf` (the coin list that
`readComputation` takes). -/
noncomputable def drawReadCoins (π : TransitionParams) (r : ℕ) : DrawComp (List ℕ) :=
  (varTriplesOf π r).mapM fun _ => drawField π.t r

/-- **The lift coins of one decryption polynomial**, as the list in the order of `decCoinKeys` that
`decPolyComputation` takes: the coin of the key `(P, r, z_{r,j,a})` drawn by the capped field sampler
for `r`. These are the draws of the lane's `drawDecCoins`, before `decCoinsOf`. -/
noncomputable def drawDecCoinList (π : TransitionParams) : DrawComp (List ℕ) :=
  (decCoinKeys π).mapM fun k => drawField π.t k.2.1

/-- The zero coins of one decryption polynomial (`zeroDecCoins`) as a coin list: `0` for every key
of `decCoinKeys`. -/
noncomputable def zeroCoinList (π : TransitionParams) : List ℕ := (decCoinKeys π).map fun _ => 0

/-- **The lift coins of one slot**, as the two coin lists that `slotComputation` takes: two
independent decryption polynomials' coins for a NAND gate; one for an identity gate, the second
polynomial getting the zero coins (`zeroCoinList`, read by `decCoinsOf` as `zeroDecCoins`); none for
a constant gate (zero coins for both). As the lane's `drawSlotCoins`. -/
noncomputable def drawSlotCoinLists (π : TransitionParams) : SlotGate → DrawComp (List ℕ × List ℕ)
  | .nand _ _ => do
    let c₀ ← drawDecCoinList π
    let c₁ ← drawDecCoinList π
    pure (c₀, c₁)
  | .id _ => do
    let c₀ ← drawDecCoinList π
    pure (c₀, zeroCoinList π)
  | .const _ => pure (zeroCoinList π, zeroCoinList π)

/-! ### Encodings of the inputs without coins -/

/-- **The input of one lifted read with drawn coins**: `(1^λ, the public part of the key, r, 𝛚)`,
`λ` in unary, `r` in binary, `𝛚` as a framed list of binary numbers. -/
abbrev encReadDrawnInput : ℕ × TransitionData × ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encProd encNat (encList encNat)))

/-- **The input of one decryption polynomial with drawn coins**: `(1^λ, the public part of the key,
c)`. -/
abbrev encDecPolyDrawnInput : ℕ × TransitionData × ℕ ↪ List Bool :=
  encProd encUnary (encProd encTransitionData encNat)

/-- **The input of one slot with drawn coins**: `(1^λ, the public part of the key, the gate and its
operands)`. -/
abbrev encSlotDrawnInput : ℕ × TransitionData × SlotGate ↪ List Bool :=
  encProd encUnary (encProd encTransitionData encSlotGate)

namespace LevelledSetup

variable (S : LevelledSetup)

/-! ### The computations with drawn coins -/

/-- **The residue-polynomial coefficients of one lifted read** with lift coins drawn by the capped
field sampler for `r` (`lem:slot-cost`). -/
noncomputable def readDrawn : ℕ × TransitionData × ℕ × List ℕ → ProbComp (List (List ℤ)) :=
  fun ⟨lam, d, r, ω⟩ => DrawComp.run do
    let coins ← drawReadCoins (S.tp lam) r
    pure (S.readComputation (lam, d, r, ω, coins))

/-- **One decryption polynomial, with the lift coins drawn** by the capped field sampler
(`lem:slot-cost`): `decPolyComputation` on the drawn coins. -/
noncomputable def decPolyDrawn : ℕ × TransitionData × ℕ → ProbComp (List ℤ) :=
  fun ⟨lam, d, c⟩ => DrawComp.run do
    let coins ← drawDecCoinList (S.tp lam)
    pure (S.decPolyComputation (lam, d, c, coins))

/-- **One slot, with the lift coins drawn** by the capped field sampler (`lem:slot-cost`):
`slotComputation` on the coins of `drawSlotCoinLists`. -/
noncomputable def slotDrawn : ℕ × TransitionData × SlotGate → ProbComp ℕ :=
  fun ⟨lam, d, gate⟩ => DrawComp.run do
    let coins ← drawSlotCoinLists (S.tp lam) gate
    pure (S.slotComputation (lam, d, gate, coins.1, coins.2))

/-- **The coefficients and the output of a slot with capped lift draws** (`lem:slot-cost`), using the
same coins for both results. -/
noncomputable def slotDrawnWithCoefficients : ℕ × TransitionData × SlotGate → ProbComp (List ℚ × ℕ) :=
  fun ⟨lam, d, gate⟩ => DrawComp.run do
    let coins ← drawSlotCoinLists (S.tp lam) gate
    pure (S.slotComputationWithCoefficients (lam, d, gate, coins.1, coins.2))

/-! ### Supported inputs (those with given coins, without the clause on the coins) -/

/-- **Supported inputs of one lifted read with drawn coins**: the setup tests pass at `λ`, the key
has the shapes of the scheme, `r ∈ ℛ` and `𝛚 ∈ 𝔽_r^{4t}`. -/
def ReadDrawnSupported : Unit → Set (ℕ × TransitionData × ℕ × List ℕ) :=
  fun _ => {a | match a with
    | (lam, d, r, ω) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ r ∈ (S.tp lam).R ∧
      ω.length = 4 * (S.tp lam).t ∧ ∀ x ∈ ω, x < r}

/-- **Supported inputs of one decryption polynomial with drawn coins**: the setup tests pass, the key
has the shapes of the scheme, and `c < N²`. -/
def DecPolyDrawnSupported : Unit → Set (ℕ × TransitionData × ℕ) :=
  fun _ => {a | match a with
    | (lam, d, c) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ c < d.N ^ 2}

/-- **Supported inputs of one slot with drawn coins**: the setup tests pass, the key has the shapes
of the scheme, and the operands are residues below `N²`. -/
def SlotDrawnSupported : Unit → Set (ℕ × TransitionData × SlotGate) :=
  fun _ => {a | match a with
    | (lam, d, gate) => S.Tests lam ∧ d.WellFormed (S.tp lam) ∧ SlotGate.OperandsBelow d.N gate}

end LevelledSetup

end LevelledHE

end
