module

public import LevelledHE.Defs.SE.ClosedCycle
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `lem:se-cycle-game`, short-exponent write-up s11_closed.tex at a7d4e8d8.
At passing tests and a certified prime length the capped and reformatted exact laws differ
by at most `Δ_smp`, including prime collisions. The fixed-bit advantage loses at most twice
that distance. The two format maps are wiring, with polynomial tape-machine certificates
under D1. Fourth-power coverage and negligible sampler bounds give the security equivalence. -/
def lem_se_cycle_game : Prop :=
  (∀ P : SE.PrimeSampler, ∀ lam, SE.KeyCycleDefined P lam →
    let p := SE.params lam
    let phi := SE.keyCycleReformat p.t
    let undo := SE.keyCycleUnformat p.t
    let width := SE.keyCycleViewWidth p.t p.J
    let publicWidth := SE.closedViewWidth p.t p.J
    let err := SE.keyCycleSamplingError P p
    (∀ b, CloseTo (SE.closedINDCPALaw P lam b) ((SE.keyCycleCpaGame P lam b).map phi)
      (ENNReal.ofReal err)) ∧
    (∀ A : List Bool → ProbComp Bool,
      let capped := SE.wordAdvantage (SE.closedINDCPALaw P lam false)
        (SE.closedINDCPALaw P lam true) A
      let exact := SE.keyCycleCpaAdvantage P lam (A ∘ phi)
      |(capped : ℝ) - (exact : ℝ)| ≤ 2 * err) ∧
    (P.IsUniform →
      err = 2 * Real.exp (-8 * (p.v : ℝ) ^ 2) + SE.uniformPrimeAtomBound p.t +
        Real.exp (-2 * (p.t : ℝ) ^ 2) + (p.J + 1 : ℕ) * (2 : ℝ) ^ (-(p.t : ℝ) ^ 2) ∧
      err ≤ (2 : ℝ) ^ (-11 * (p.v : ℝ) ^ 2)) ∧
    (∀ b, ∀ word ∈ (SE.keyCycleCpaGame P lam b).support,
      word.length = width ∧ (phi word).length = publicWidth ∧ undo (phi word) = word) ∧
    SE.IsFixedWiring width publicWidth phi ∧ SE.IsFixedWiring publicWidth width undo) ∧
  ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleReformat a.1 a.2)
    (encProd encUnary encBits) encBits ∧
  ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleUnformat a.1 a.2)
    (encProd encUnary encBits) encBits ∧
  ∀ P : SE.PrimeSampler, (∃ t₁, P.CoversFourthPowersFrom t₁) → P.NegligibleErrors →
    (NonuniformlyIndistinguishable (fun lam => SE.closedINDCPALaw P lam false)
      (fun lam => SE.closedINDCPALaw P lam true) ↔ SE.KeyCycleCpaSecurity P) ∧
    (Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
      (SE.closedScheme P).keyGen (SE.closedScheme P).encrypt ↔ SE.KeyCycleCpaSecurity P)

end LevelledHE.Statements

end
