module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open Cslib.Crypto Cslib.Probability

/-- `rem:implies-kdm`, paper-v2 app_kdm.tex at f625dadd. For the template of `asm:cycle`,
`EXB` exposes fresh Paillier encryptions of the bits of `D^(Q)_N` and a clean-bit challenge.
The two exact CYC games are those used in `lem:cycle-game`.

At each passing parameter the one-call and two-call reductions give, respectively,
`Adv_EXB ≤ Adv_CYC + 2 Δ_kdm` and
`(1 - 8t/Ξ) Adv_EXB² ≤ Adv'_CYC + 2 Δ'_kdm`.
The additive loss is eventually at most `17t/Ξ`. The key-cycle assumption gives negligible
advantage against every strict polynomial-time test with polynomial advice, including for
the digit variant at every admissible width family. At each modulus, grouping the bit
ciphertexts produces the claimed base-`2^width` plaintexts and a jointly uniform vector of
unit randomizers. The exponents in the two cited homomorphic secret-sharing constructions
are congruent to `1` modulo `N` and to `0` modulo `φ(N)`. EXB uses the CRT-adjusted exponent.

**PROPOSED DEVIATION: advice-copy time under L1.** The multitape bounds charge the one or two
invocations at `S` or `2S`, the common template polynomial `π₄(λ)`, and `c * |advice|`
for copying and positioning the framed advice. The coefficient `c` is absolute. For each EXB
machine the two reduction machines are fixed across parameters and advice words. The EXB
step bound is on every word of the game's input width, as in the paper's fixed-input circuit
model. The CYC step bounds are on the two games' supports, as in D3. -/
def rem_implies_kdm : Prop :=
  ∃ adviceCost : ℕ,
    ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), 0 < εD → 0 < εL → 0 < δ → δ < 1 →
      IsTemplate εD δ εL α θ δ' →
      let P := params α θ δ'
      let exb := exbGame α θ δ'
      let cyc := keyCycleGame α θ δ'
      let delta := fun lam => 8 * ((P lam).t : ℝ) / (P lam).Xi + exbSamplingError (P lam) 0
      let delta' := fun lam => exbSamplingError (P lam) 1
      (∃ π₄ : Polynomial ℕ, ∀ A : AdvisedTest, ∃ B B' : AdvisedTest,
        ∀ lam, SetupTests α θ δ' lam → ∀ (a : List Bool) (S : ℝ),
          let t := (P lam).t
          A.SizeAtMostOn lam a {w | w.length = 4 * t * (4 * t + 2)} S →
          let inputs := (cyc lam false).support ∪ (cyc lam true).support
          let overhead : ℝ := ((π₄.eval lam : ℕ) : ℝ) + (adviceCost * a.length : ℕ)
          let adv : ℝ := A.advantage lam a (exb lam false) (exb lam true)
          B.SizeAtMostOn lam a inputs (S + overhead) ∧
          adv ≤ (keyCycleAdvantage α θ δ' lam (B.atSize lam a) : ℝ) + 2 * delta lam ∧
          B'.SizeAtMostOn lam a inputs (2 * S + overhead) ∧
          (1 - 8 * (t : ℝ) / (P lam).Xi) * adv ^ 2 ≤
            (keyCycleAdvantage α θ δ' lam (B'.atSize lam a) : ℝ) + 2 * delta' lam) ∧
      (∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        2 * delta lam ≤ 17 * ((P lam).t : ℝ) / (P lam).Xi ∧
        delta' lam ≤ (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2) / 2)) ∧
      (KeyCycleAssumption α θ δ' →
        NonuniformlyIndistinguishable (fun lam => exb lam false) (fun lam => exb lam true) ∧
        ∀ width : ℕ → ℕ,
          (∀ lam, SetupTests α θ δ' lam → 0 < width lam ∧
            ∀ N, IsModulus (P lam).t N → 2 ^ width lam ≤ N) →
          NonuniformlyIndistinguishable
            (fun lam => exbDigitGame α θ δ' lam (width lam) false)
            (fun lam => exbDigitGame α θ δ' lam (width lam) true)) ∧
      (∀ lam, SetupTests α θ δ' lam →
        let π := (P lam).toTransitionParams
        ∀ (N : ℕ) [NeZero N], IsModulus π.t N →
          (∀ width : ℕ, width ≤ 2 * π.t - 2 → 2 ^ width ≤ N) ∧
          ∀ width : ℕ, 0 < width → 2 ^ width ≤ N →
            let n := 4 * π.t
            let digits := n ⌈/⌉ width
            (∀ (ρ : Fin n → (ZMod (N ^ 2))ˣ) (j : Fin digits),
              let digit := exponentDigit (decExp N π.Q) width j
              let c := exbDigitProduct width j
                (fun i => encrypt N ((exponentBits π N i).toNat : ℤ) (ρ i))
              let digitSum := ∑ i : Fin n with i.val / width = j,
                2 ^ (i.val % width) * (exponentBits π N i).toNat
              IsUnit c ∧ plaintext N c = res digitSum N ∧ plaintext N c = digit ∧
              c = encrypt N digit (Units.val (exbDigitProduct width j ρ))) ∧
            (PMF.uniformOfFintype (Fin n → (ZMod (N ^ 2))ˣ)).map
              (fun ρ (j : Fin digits) => exbDigitProduct width j ρ) =
                PMF.uniformOfFintype (Fin digits → (ZMod (N ^ 2))ˣ))

end LevelledHE.Statements

end
