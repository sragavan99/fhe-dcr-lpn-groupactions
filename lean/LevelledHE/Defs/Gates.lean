module

public import LevelledHE.Defs.Transition
public import LevelledHE.Defs.Circuits

/-!
# Slots and the error recurrence

`def:slot` and `lem:recurrence` are from paper-v2 p1_gates.tex at f8b6d4a6.

Ciphertexts in a slot are residues modulo `N²` (natural numbers), read in `ZMod (N^2)`.
-/

@[expose] public section

namespace LevelledHE

open MvPolynomial

variable {π : TransitionParams}

/-- The kind of a slot and its operands (`def:slot`): a NAND slot on two units `c₁, c₂` (which may
be equal), an identity slot on one unit `c`, or a constant slot for a bit `b`. Operands are
residues modulo `N²`. -/
inductive SlotGate where
  /-- A NAND slot on `c₁, c₂`. -/
  | nand (c₁ c₂ : ℕ)
  /-- An identity slot on `c`. -/
  | id (c : ℕ)
  /-- A constant slot for the bit `b`. -/
  | const (b : Bool)

/-- The operands of a slot are units of `ℤ_{N²}^*` (`def:slot`: "a NAND slot on units `c₁, c₂`",
"an identity slot on a unit `c`"). -/
def SlotGate.OperandsUnits (N : ℕ) : SlotGate → Prop
  | .nand c₁ c₂ => IsUnit (c₁ : ZMod (N ^ 2)) ∧ IsUnit (c₂ : ZMod (N ^ 2))
  | .id c => IsUnit (c : ZMod (N ^ 2))
  | .const _ => True

/-- The coins of a slot: independent coins for (up to) two decryption polynomials. -/
abbrev SlotCoins (π : TransitionParams) : Type := Fin 2 → DecCoins π

/-- The value of the decryption polynomial `Φ_c` at a point, as a rational number. -/
noncomputable def decValue (pub : TransitionPublic π) (c : ℕ) (coins : DecCoins π)
    (z : Var π → Bool) : ℚ :=
  ((boolEval z (decPoly pub (c : ZMod (pub.N ^ 2)) coins) : ℤ) : ℚ)

/-- **The rational polynomial `Ψ` of a slot**, as a function on `{0,1}^V` (`def:slot`):
`Ψ = 1/2 - 2 Φ_{c₁} Φ_{c₂} / N⁴` for a NAND slot (the two decryption polynomials with independent
coins), `Ψ = Φ_c / N²` for an identity slot, and `Ψ = b/2` for a constant slot. -/
noncomputable def slotPsi (pub : TransitionPublic π) (coins : SlotCoins π) :
    SlotGate → (Var π → Bool) → ℚ
  | .nand c₁ c₂ => fun z =>
      1 / 2 - 2 * decValue pub c₁ (coins 0) z * decValue pub c₂ (coins 1) z / (pub.N : ℚ) ^ 4
  | .id c => fun z => decValue pub c (coins 0) z / (pub.N : ℚ) ^ 2
  | .const b => fun _ => if b then 1 / 2 else 0

/-- The nearest integer `⌊x⌉`, with ties rounded down (paper, "Numbers"): `⌈x - 1/2⌉`. -/
def roundDown (x : ℚ) : ℤ := ⌈x - 1 / 2⌉

/-- The coefficient `ψ_I` of a slot (`def:slot`). Use the Möbius coefficient of `Ψ` on the dictionary,
and zero at every other index set. -/
noncomputable def slotCoeff (pub : TransitionPublic π) (gate : SlotGate) (coins : SlotCoins π)
    (I : Finset (Var π)) : ℚ :=
  if I ∈ dictionary π then mobiusCoeff (slotPsi pub coins gate) I else 0

/-- **The output of a slot** (`def:slot`) is the residue of
`∏_{I∈𝓘} Enc_{N'}(z_I)^{[⌊N' ψ_I⌉]_{N'}}` modulo `N'²`. -/
noncomputable def slotOutput (pub : TransitionPublic π) (gate : SlotGate) (coins : SlotCoins π) :
    ℕ :=
  evalMonomials pub fun I => roundDown ((pub.N' : ℚ) * slotCoeff pub gate coins I)

/-- **Every lifted read of the slot satisfies its interval event**: the `K |ℛ|` reads of each
decryption polynomial the slot computes (two for a NAND slot, one for an identity slot, none for a
constant slot). -/
def SlotReadsInInterval (key : TransitionKey π) (coins : SlotCoins π) : SlotGate → Prop
  | .nand c₁ c₂ =>
      (∀ (P : π.P) (r : π.R), IntervalEvent key r (decRead key.pub (c₁ : ZMod (key.pub.N ^ 2)) P r (coins 0))) ∧
      (∀ (P : π.P) (r : π.R), IntervalEvent key r (decRead key.pub (c₂ : ZMod (key.pub.N ^ 2)) P r (coins 1)))
  | .id c => ∀ (P : π.P) (r : π.R),
      IntervalEvent key r (decRead key.pub (c : ZMod (key.pub.N ^ 2)) P r (coins 0))
  | .const _ => True

/-! ### Running a circuit with levels slot by slot -/

/-- The slot of a gate at level `h + 1`, on the wire values (residues) of level `h`. -/
def LevelGate.toSlot (below : List ℕ) : LevelGate → SlotGate
  | .nand i j => .nand (below.getD i 0) (below.getD j 0)
  | .id i => .id (below.getD i 0)
  | .const b => .const b

/-- **Running a circuit with levels slot by slot** (`def:slot`) along transition keys with public
parts `keys h` (from `N_h` to `N_{h+1}`), on input units under `N_0`: every wire at level `h + 1`
is the output of the slot of its gate with `keys h`, with the coins `coins h k` of its own (for the
`k`-th wire). The wires at level `h` are residues modulo `N_h²`. -/
noncomputable def runSlots (keys : ℕ → TransitionPublic π) (C : LeveledCircuit) (inputs : List ℕ)
    (coins : ℕ → ℕ → SlotCoins π) : ℕ → List ℕ
  | 0 => inputs
  | h + 1 => (C.layers.getD h []).mapIdx fun k g =>
      slotOutput (keys h) (g.toSlot (runSlots keys C inputs coins h)) (coins h k)

/-- **Every lifted read of the run satisfies its interval event.** The reads are those of the run
itself: at level `h + 1` the `k`-th gate's slot, on the operands that the same run produced at level
`h` (same keys, same coins), read with that gate's own coins `coins h k`. -/
def RunReadsInInterval (keys : ℕ → TransitionKey π) (C : LeveledCircuit) (inputs : List ℕ)
    (coins : ℕ → ℕ → SlotCoins π) : Prop :=
  ∀ h < C.levels, ∀ k < (C.layers.getD h []).length,
    SlotReadsInInterval (keys h) (coins h k)
      (((C.layers.getD h []).getD k (.const false)).toSlot
        (runSlots (fun h => (keys h).pub) C inputs coins h))

/-! ### The error recurrence -/

/-- `B₀ = 16 (K_* + 4)`. -/
def B0 (π : TransitionParams) : ℕ := 16 * (π.Kstar + 4)

/-- `E_h = (B₀ + 1)^{h+1} (J + K_*² + 2) / N_*`, with `J = numMonomials π` and `N_* = 2^{2t-2}`. -/
noncomputable def errorBound (π : TransitionParams) (h : ℕ) : ℝ :=
  ((B0 π + 1 : ℕ) : ℝ) ^ (h + 1) * ((numMonomials π + π.Kstar ^ 2 + 2 : ℕ) : ℝ) / (Nstar π.t : ℝ)

end LevelledHE

end
