module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib.Encoding Turing.MultiTapeTM

open Classical in
/-- `lem:slot-bits`, paper-v2 app_params.tex at f625dadd.
At passing parameters the signed binary lengths of all integer coefficients on the dictionary
are bounded by a polynomial in `v` depending only on the template. The bounds cover the
lifted reads, residue factors, products and sums for each decryption polynomial computed by
the gate, and the operand product for a NAND slot. Every coefficient of `Ψ` on the dictionary
has an integer numerator of the same bounded bit length over the fixed denominator `2N⁴`,
where `N` is the source modulus. The bounds hold for arbitrary lift coins. -/
def lem_slot_bits : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    ∃ p : Polynomial ℕ,
      ∀ lam : ℕ, SetupTests α θ δ' lam →
      let π := (params α θ δ' lam).toTransitionParams
      ∀ (key : TransitionKey π), key.Valid →
      ∀ (gate : SlotGate) (coins : SlotCoins π), gate.OperandsUnits key.pub.N →
      ∀ I ∈ dictionary π,
        let exponent : Var π →₀ ℕ := ∑ x ∈ I, Finsupp.single x 1
        let small := fun z : ℤ => (encIntBin z).length ≤ p.eval (logLam lam)
        let decBounds := fun (c : ℕ) (u : DecCoins π) =>
          let input := (c : ZMod (key.pub.N ^ 2))
          let Y := fun (P : π.P) (r : π.R) => decRead key.pub input P r u
          small ((decPoly key.pub input u).coeff exponent) ∧
          (∀ P r, small ((Y P r).coeff exponent) ∧
            ∀ s < (r : ℕ), small ((residuePoly π r s (Y P r)).coeff exponent)) ∧
          (∀ P, small ((betaP key.pub input P u).coeff exponent) ∧
            ∀ s ≤ π.T, ∀ fields : Finset π.R,
              let prod := ∏ r ∈ fields, residuePoly π r (s % (r : ℕ)) (Y P r)
              small (prod.coeff exponent) ∧
                small ((MvPolynomial.C (tab π key.pub.N P s : ℤ) * prod).coeff exponent))
        (match gate with
        | .nand c₁ c₂ =>
          decBounds c₁ (coins 0) ∧ decBounds c₂ (coins 1) ∧
            small (mobiusCoeff (fun z =>
              boolEval z (decPoly key.pub (c₁ : ZMod (key.pub.N ^ 2)) (coins 0)) *
                boolEval z (decPoly key.pub (c₂ : ZMod (key.pub.N ^ 2)) (coins 1))) I)
        | .id c => decBounds c (coins 0)
        | .const _ => True) ∧
        ∃ numerator : ℤ, small numerator ∧
          slotCoeff key.pub gate coins I = (numerator : ℚ) / (2 * (key.pub.N : ℚ) ^ 4)

end LevelledHE.Statements

end
