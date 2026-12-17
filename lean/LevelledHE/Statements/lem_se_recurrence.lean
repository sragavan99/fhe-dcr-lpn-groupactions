module

public import LevelledHE.Defs.SE.Gates

@[expose] public section

namespace LevelledHE.Statements

/-- `lem:se-recurrence`, short-exponent write-up s7_gates.tex at a7d4e8d8.
The run uses one modulus, and the endpoints of the table at `h` are `x h` and `x (h+1)`.
At every level through `Γ'` the phase bound is `E_h ≤ 1/32`, and the run contains one pair per
circuit wire. Each pair encrypts the wire's value under that level's exponent with error at most
`E_h`. Its plaintext decoder and fast pair test both return that bit. -/
def lem_se_recurrence : Prop :=
  ∀ lam : ℕ, SE.SetupTests lam →
    let π := (SE.params lam).toTransitionParams
    ∀ Γ' : ℕ, SE.errorBound π Γ' ≤ 1 / 32 →
    ∀ C : LevelledHE.LeveledCircuit, C.WellFormed → C.levels = Γ' → C.width Γ' = 1 →
    ∀ (N : ℕ) (x : ℕ → ℕ) (keys : ℕ → SE.TransitionKey π), SE.IsKeyModulus π N →
      (∀ h < Γ', (keys h).Valid ∧ (keys h).pub.N = N ∧
        (keys h).src = x h ∧ (keys h).dst = x (h + 1)) →
    ∀ (bits : List Bool) (inputs : List SE.Pair), bits.length = C.inputs → inputs.length = C.inputs →
      (∀ i < C.inputs, SE.EncryptsBit N (x 0) (inputs.getD i (1, 1)) (bits.getD i false)
        (1 / (2 * (LevelledHE.Nstar π.t : ℝ)))) →
    ∀ coins : ℕ → ℕ → SE.SlotCoins π, SE.RunReadsInInterval keys C inputs coins →
    ∀ h ≤ Γ',
      let wires := SE.runSlots (fun i => (keys i).pub) C inputs coins h
      wires.length = C.width h ∧ SE.errorBound π h ≤ 1 / 32 ∧ ∀ k < C.width h,
        let c := wires.getD k (1, 1)
        let b := (C.valuesAt bits h).getD k false
        SE.EncryptsBit N (x h) c b (SE.errorBound π h) ∧
          SE.bitX N (x h) c = b ∧ SE.decodedBit N (x h) c = b

end LevelledHE.Statements

end
