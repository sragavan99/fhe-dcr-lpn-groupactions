module

public import LevelledHE.Defs.SlotCost
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Turing.MultiTapeTM

/-- `lem:slot-cost`, paper-v2 p1_levelled.tex at f8b6d4a6. If the setup tests pass at `λ`,
one polynomial `p` depending on the template bounds all six computations. The outputs are the
coefficients on `ℐ` of every residue polynomial of one lifted read, the coefficients on `ℐ` of one
decryption polynomial, and the coefficients `ψ_I` for `I ∈ ℐ` together with the slot's output
residue. Each uses given coins (`DetTimedOn`) or the capped field sampler (`TimedOn`). The slot
coefficients and residue use the same coins.

D5 gives multi-tape machine certificates. The supported inputs have passing tests, moduli for
`t`, public transition data of the prescribed shapes and entries in range, and correctly sized
coin lists for the given-coin mode. This inherited timing scope includes all well-formed public
data and operands below `N²`. On the paper's valid keys and unit operands the output is a unit
by `lem:one-slot`. Coefficients are in dictionary order and encoded as integers or rationals.
The proof is in paper-v2 app_params.tex at f8b6d4a6. -/
def lem_slot_cost : Prop :=
  ∀ α θ δ' : ℚ, (∃ εD δ εL : ℝ, IsTemplate εD δ εL α θ δ') →
  ∃ p : Polynomial ℕ, ∀ nandGen identGen,
    let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
    DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
      (fun _ a => p.eval a.1) ∧
    DetTimedOn encDecPolyInput (encList encIntBin) S.decPolyComputation S.DecPolySupported
      (fun _ a => p.eval a.1) ∧
    DetTimedOn encSlotInput encSlotOutput S.slotComputationWithCoefficients S.SlotSupported
      (fun _ a => p.eval a.1) ∧
    -- with the lift coins drawn by the capped field sampler
    TimedOn encReadDrawnInput encIntLists S.readDrawn S.ReadDrawnSupported
      (fun _ a => p.eval a.1) ∧
    TimedOn encDecPolyDrawnInput (encList encIntBin) S.decPolyDrawn S.DecPolyDrawnSupported
      (fun _ a => p.eval a.1) ∧
    TimedOn encSlotDrawnInput encSlotOutput S.slotDrawnWithCoefficients S.SlotDrawnSupported
      (fun _ a => p.eval a.1)

end LevelledHE.Statements

end
