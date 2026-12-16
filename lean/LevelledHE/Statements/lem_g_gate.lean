module

public import LevelledHE.Defs.G.GateInput
public import LevelledHE.Defs.LevelledMachines

@[expose] public section

namespace LevelledHE.Statements

open G Cslib.Encoding

/-- `lem:g-gate`, paper-v3 g_read.tex at 42f397fa. The vector gives the coefficients
`ψ_I` of the gate polynomial in dictionary order, with their common denominator and
circular accuracy.
The uniform classical machine certificate uses D5's polynomial simulation convention. -/
def lem_g_gate : Prop :=
  (∀ (p : Grid), 1 ≤ p.b →
    ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      let coefficients := gateCoefficients p F left right
      let common := 2 * p.Q ^ p.kappa (p.c * p.U)
      (gatePolynomial p F left right).Bounded p.b p.g ∧
      (∀ I, 0 ≤ coefficients I ∧ coefficients I < 1 ∧ (coefficients I).den ∣ common) ∧
      ∀ actor : ℕ, actor < 2 ^ p.b →
        distToInt ((dictionaryValue p coefficients actor : ℝ) -
          (P2.bitNat (gateRead F left right actor) : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20) ∧
  ∃ (run : GateInput → List ℚ) (bound : Polynomial ℕ),
    DetTimedOn encGateInput (encList Turing.MultiTapeTM.encRat) run
      (fun p : Grid => {input | 1 ≤ p.b ∧
        ∃ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
          input = gateInput p F left right})
      (fun p _ => bound.eval (2 ^ p.W + p.J + p.b + p.lastPrime + p.U + p.kappa (p.c * p.U))) ∧
    ∀ (p : Grid), 1 ≤ p.b →
      ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
        run (gateInput p F left right) = List.ofFn (gateCoefficients p F left right)

end LevelledHE.Statements
