module

public import LevelledHE.Defs.Gates

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE

/-- `lem:recurrence` (paper-v2 p1_gates.tex at f8b6d4a6).
Let `Γ ≥ 0` with `E_Γ ≤ 1/32`. Run a circuit with `Γ` levels slot by slot along
transition keys from `N_h` to `N_{h+1}` (`0 ≤ h < Γ`; admissible parameters), on input units under
`N_0` that encrypt the input bits with phase error at most `1/(2N_*)`, and suppose every lifted read
of the run satisfies its interval event. Then for every `h ≤ Γ`, every wire at level `h` is a unit of
`ℤ_{N_h²}^*` that encrypts its value in the circuit with phase error at most `E_h ≤ 1/32`; in
particular, its decoded bit is that value. By `lem:paillier`(e), units with plaintext `⌊N₀/2⌋ b`
satisfy the phase-error premise.

`N_0` is a modulus even at `Γ = 0`. The circuit has one wire at level `Γ`, as in `def:slot`.
The length clause makes explicit that the list represents all `C.width h` wires at level `h`.
`lem:one-lane` projects its singleton output using the length clause at `h = Γ`. -/
def lem_recurrence : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ Γ : ℕ, errorBound π Γ ≤ 1 / 32 →
  ∀ C : LeveledCircuit, C.WellFormed → C.levels = Γ → C.width Γ = 1 →
  ∀ (N : ℕ → ℕ) (keys : ℕ → TransitionKey π), IsModulus π.t (N 0) →
    (∀ h < Γ, (keys h).Valid ∧ (keys h).pub.N = N h ∧ (keys h).pub.N' = N (h + 1)) →
  ∀ (x : List Bool) (inputs : List ℕ), x.length = C.inputs → inputs.length = C.inputs →
    (∀ i < C.inputs, EncryptsBit (N 0) (inputs.getD i 0) (x.getD i false) (1 / (2 * Nstar π.t))) →
  ∀ coins : ℕ → ℕ → SlotCoins π, RunReadsInInterval keys C inputs coins →
  ∀ h ≤ Γ,
    (runSlots (fun h => (keys h).pub) C inputs coins h).length = C.width h ∧
    ∀ k < C.width h,
      EncryptsBit (N h) ((runSlots (fun h => (keys h).pub) C inputs coins h).getD k 0)
          ((C.valuesAt x h).getD k false) (errorBound π h) ∧
        errorBound π h ≤ 1 / 32 ∧
        decodedBit (N h) ((runSlots (fun h => (keys h).pub) C inputs coins h).getD k 0) =
          (C.valuesAt x h).getD k false

end LevelledHE.Statements

end
