module

public import LevelledHE.Defs.SE.Transition
public import LevelledHE.Defs.Circuits
public import LevelledHE.Defs.Gates

/-! `def:se-slot`, short-exponent write-up s7_gates.tex at a7d4e8d8. -/

@[expose] public section

namespace LevelledHE.SE

variable {π : TransitionParams}

/-- A NAND, identity or constant slot. The two NAND operands may be equal. -/
inductive SlotGate where
  | nand (c₁ c₂ : Pair)
  | id (c : Pair)
  | const (b : Bool)

/-- The coins of up to two decryption polynomials. -/
abbrev SlotCoins (π : TransitionParams) : Type := Fin 2 → DecCoins π

/-- The slot function `Ψ` on the exponent-bit cube, using a separate read tape for each
NAND operand. -/
noncomputable def slotPsi (pub : TransitionPublic π) (coins : SlotCoins π) :
    SlotGate → (Var π → Bool) → ℚ
  | .nand c₁ c₂ => fun z =>
      1 / 2 - 2 * (decPolyValue pub c₁ (coins 0) z : ℚ) *
        (decPolyValue pub c₂ (coins 1) z : ℚ) / (pub.N : ℚ) ^ 4
  | .id c => fun z => (decPolyValue pub c (coins 0) z : ℚ) / (pub.N : ℚ) ^ 2
  | .const b => fun _ => if b then 1 / 2 else 0

/-- The Möbius coefficient `ψ_I` of `Ψ` on the dictionary, extended by zero. Each value used
for a dictionary index is at another dictionary point, since the dictionary is downward closed. -/
noncomputable def slotCoeff (pub : TransitionPublic π) (gate : SlotGate) (coins : SlotCoins π)
    (I : Finset (Var π)) : ℚ :=
  if I ∈ dictionary π then LevelledHE.mobiusCoeff (slotPsi pub coins gate) I else 0

/-- The slot output, the product of the table pairs raised to the residues of the rounded
coefficients. Both the scaling and the exponent modulus use the table's `N`. -/
noncomputable def slotOutput (pub : TransitionPublic π) (gate : SlotGate) (coins : SlotCoins π) :
    Pair :=
  evalMonomials pub fun I => LevelledHE.roundDown ((pub.N : ℚ) * slotCoeff pub gate coins I)

/-- All reads of the slot meet their interval events at the source exponent. -/
def SlotReadsInInterval (key : TransitionKey π) (coins : SlotCoins π) : SlotGate → Prop
  | .nand c₁ c₂ =>
      (∀ (P : π.P) (r : π.R),
        IntervalEvent (π := π) key.src r (decRead key.pub c₁ P r (coins 0))) ∧
      (∀ (P : π.P) (r : π.R),
        IntervalEvent (π := π) key.src r (decRead key.pub c₂ P r (coins 1)))
  | .id c => ∀ (P : π.P) (r : π.R),
      IntervalEvent (π := π) key.src r (decRead key.pub c P r (coins 0))
  | .const _ => True

/-- Instantiate a level gate with pairs of the previous level. The default `(1,1)` is the
trivial pair for a missing wire. -/
def slotOfGate (below : List Pair) : LevelGate → SlotGate
  | .nand i j => .nand (below.getD i (1, 1)) (below.getD j (1, 1))
  | .id i => .id (below.getD i (1, 1))
  | .const b => .const b

/-- Run the circuit slot by slot. Level `h+1` uses the table `keys h` and the first index `h`
of the coin tape, with the second index selecting the wire in that level. -/
noncomputable def runSlots (keys : ℕ → TransitionPublic π) (C : LeveledCircuit) (inputs : List Pair)
    (coins : ℕ → ℕ → SlotCoins π) : ℕ → List Pair
  | 0 => inputs
  | h + 1 =>
      let below := runSlots keys C inputs coins h
      (C.layers.getD h []).mapIdx fun k gate => slotOutput (keys h) (slotOfGate below gate) (coins h k)

/-- Each interval event refers to the operands and coin tape of the same run. -/
def RunReadsInInterval (keys : ℕ → TransitionKey π) (C : LeveledCircuit) (inputs : List Pair)
    (coins : ℕ → ℕ → SlotCoins π) : Prop :=
  ∀ h < C.levels, ∀ k < (C.layers.getD h []).length,
    SlotReadsInInterval (keys h) (coins h k)
      (slotOfGate (runSlots (fun h => (keys h).pub) C inputs coins h)
        ((C.layers.getD h []).getD k (.const false)))

/-- Fresh capped coins for each decryption polynomial used in the slot. -/
noncomputable def drawSlotCoins (π : TransitionParams) : LevelGate → DrawComp (SlotCoins π)
  | .nand _ _ => do
    let first ← drawDecCoins π
    let second ← drawDecCoins π
    pure ![first, second]
  | .id _ => do
    let first ← drawDecCoins π
    pure ![first, zeroDecCoins π]
  | .const _ => pure fun _ => zeroDecCoins π

/-- Draw the read tape of every slot in order of level, then wire position. -/
noncomputable def drawRunCoins (π : TransitionParams) (C : LeveledCircuit) :
    DrawComp (ℕ → ℕ → SlotCoins π) := do
  let tape ← C.layers.mapM fun layer => layer.mapM (drawSlotCoins π)
  pure fun h k => (tape.getD h []).getD k fun _ => zeroDecCoins π

/-- Run a lane with fresh read coins and return its single top pair. -/
noncomputable def laneRun (π : TransitionParams) (Γ : ℕ) (keys : ℕ → TransitionPublic π)
    (C : LeveledCircuit) (inputs : List Pair) : DrawComp Pair := do
  let coins ← drawRunCoins π C
  pure ((runSlots keys C inputs coins Γ).getD 0 (1, 1))

end LevelledHE.SE

end
