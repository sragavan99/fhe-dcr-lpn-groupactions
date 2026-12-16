module

public import LevelledHE.Defs.Amend.SamplesToMask
public import LevelledHE.Defs.Params
public import LevelledHE.Defs.Template
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib.Probability
open scoped Matrix

/-- `lem:samples-to-mask`, paper-v2 p1_security.tex at f625dadd.
At a passing template and a prime in `ℛ`, use `d = 4n+1` input samples and keep the first
`4t` rows of the syndrome basis. The LPN input law uses a uniform secret and independent
LPN errors. The random input law uses a uniform sample vector independent of the matrix.
Both output bounds are statistical distances to distributions on successful outputs.
The target mask in (a) uses the untruncated replacement law. -/
def lem_samples_to_mask : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
    ∀ (lam : ℕ) (hTests : SetupTests α θ δ' lam) (r : ℕ) [Fact r.Prime]
      (hr : r ∈ (params α θ δ' lam).Rlist),
    let P := params α θ δ' lam
    let n := P.n r
    let d := 4 * n + 1
    let k := 4 * P.t
    let eta := (n : ℝ) ^ (-δ)
    let tauEta := (r : ℝ) * eta / ((r : ℝ) - 1)
    let tau := P.tau r
    let rows_le : k ≤ 3 * n + 1 :=
      (hTests.four_t_le r hr).trans (Nat.add_le_add_right (Nat.mul_le_mul_right n (by decide)) 1)
    let Syn := samplesToMask r n k rows_le tauEta tau
    let inputMatrix := PMF.uniformOfFintype (Matrix (Fin d) (Fin n) (ZMod r))
    let realInput := inputMatrix.bind fun A =>
      (PMF.uniformOfFintype (Fin n → ZMod r)).bind fun s =>
        (PMF.pi fun _ : Fin d => lpnNoise r eta).map fun e => (A, A *ᵥ s + e)
    let randomInput := inputMatrix.bind fun A =>
      (PMF.uniformOfFintype (Fin d → ZMod r)).map fun u => (A, u)
    let outputMatrix := PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))
    let realOutput := outputMatrix.bind fun A =>
      (replacementNoiseVec r tau d).map fun f => some (A, A *ᵥ f)
    let randomOutput := outputMatrix.bind fun A =>
      (PMF.uniformOfFintype (Fin k → ZMod r)).map fun u => some (A, u)
    let error := ENNReal.ofReal ((r : ℝ) ^ (-(2 * (n : ℤ))))
    tauEta ≤ tau ∧ tau < 1 / 8 ∧
    CloseTo (realInput.bind fun input => Syn input.1 input.2) realOutput error ∧
    CloseTo (randomInput.bind fun input => Syn input.1 input.2) randomOutput error

end LevelledHE.Statements

end
