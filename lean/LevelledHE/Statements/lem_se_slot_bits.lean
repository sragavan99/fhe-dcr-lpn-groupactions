module

public import LevelledHE.Defs.SE.SlotMachines

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Encoding Turing.MultiTapeTM
open LevelledHE.SE

/-- `lem:se-slot-bits`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
The reduced denominator of every slot value at a dictionary point and of every coefficient
divides `2N⁴`. Their signed numerator lengths are bounded by one polynomial in `v`, and
every rounded table exponent is below `N`. -/
def lem_se_slot_bits : Prop :=
  ∃ poly : Polynomial ℕ, ∀ lam : ℕ, SE.SetupTests lam →
    let p := SE.params lam
    let π := p.toTransitionParams
    ∀ key : SE.TransitionKey π, key.Valid →
    ∀ (gate : SE.SlotGate), gate.OperandsInRange key.pub.N →
    ∀ (coins : SE.SlotCoins π), ∀ I ∈ SE.dictionary π,
      let small : ℚ → Prop := fun q =>
        q.den ∣ 2 * key.pub.N ^ 4 ∧ (encIntBin q.num).length ≤ poly.eval p.v
      small (SE.slotPsi key.pub coins gate (indicatorPoint I)) ∧
      small (SE.slotCoeff key.pub gate coins I) ∧
      slotExponent key.pub gate coins I < key.pub.N

end LevelledHE.Statements

end
