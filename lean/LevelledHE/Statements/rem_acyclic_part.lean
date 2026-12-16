module

public import LevelledHE.Defs.Amend.Acyclic
public import LevelledHE.Statements.lem_closed_correct
public import LevelledHE.Statements.lem_closed_efficiency
public import LevelledHE.Statements.lem_cycle_game
public import LevelledHE.Statements.lem_multihop
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

open Classical in
/-- `rem:acyclic-part`, paper-v2 p1_cycle.tex at f625dadd. The closed scheme has its per-key
and multi-hop correctness, compactness, and efficiency unconditionally. `lem:cycle-game`
gives the security equivalence with `asm:cycle` and the explicit twice-sampler-error comparison.

The exact game at hybrid zero projects the output of `asm:cycle` to `N`, the matrix and masked
exponent pairs, and the challenge. Under LPN the adjacent mask replacements have a negligible
bound uniform over positions and both challenge bits for each strict-PPT test with polynomially
bounded advice. Under DCR the last step replaces the challenge with its uniform-unit counterpart
and has the bound of `lem:paillier-hybrid`. The two final hybrids have the same law.

The capped PKE scheme omits the monomial draws from KeyGen and uses the closed Enc and Dec.
Its view is within `Δ_smp` of the projection for either bit. Decryption of a fresh encryption
is correct on every non-dummy generated key, and the dummy probability is at most `2 exp(-8v²)`.
Under both assumptions, the exact and capped fixed-bit views are indistinguishable and the
capped scheme satisfies chosen-pair IND-CPA with its full public word. -/
def rem_acyclic_part : Prop :=
  lem_closed_correct ∧ lem_multihop ∧ lem_closed_efficiency ∧ lem_cycle_game ∧
  ∀ (εD εL δ : ℝ), 0 < εD → 0 < εL → 0 < δ → δ < 1 → (1 - δ) / 2 < min εD εL →
    ∀ S : LevelledSetup, 1 ≤ S.theta → 1 / εD < S.theta → (S.theta : ℝ) < 2 / (1 - δ) →
      IsTemplate εD δ εL S.alpha S.theta S.delta' →
      let width := fun lam => if S.Tests lam then 4 * (S.prm lam).t * (S.prm lam).nu else 1
      let fields := fun lam => (rList (S.tp lam)).length
      let generated := fun lam => (ProbComp.eval (S.acyclicKeyGen lam).run).support
      let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun lam => do
        let keys ← (S.acyclicKeyGen lam).run
        pure (keys.1.2, encSecretKey keys.2)
      let encrypt := fun (lam : ℕ) (pk : List Bool) (b : Bool) =>
        (S.closedEnc lam (.modulus (natOfBits (pk.take (4 * (S.prm lam).t)))) b).run
      (∀ lam evk C cs c, c ∈ (S.closedEval lam evk C cs).run.eval.support → c.length = width lam) ∧
      (∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (width lam : ℝ) ≤ 65536 * Real.logb 2 lam ^ ((S.theta : ℝ) + 2)) ∧
      (∀ lam, S.Tests lam → ∀ b,
        S.acyclicGame lam 0 b = (keyCycleView (S.prm lam) b).map fun view =>
          encAcyclicPublicKey (S.tp lam) ⟨view.modulus, view.modulus, view.matrices,
            view.maskedExponents, view.monomials⟩ ++ writeBits (4 * (S.prm lam).t) view.challenge) ∧
      (∀ lam, S.acyclicGame lam (fields lam + 1) false = S.acyclicGame lam (fields lam + 1) true) ∧
      (∀ (A : (ℕ × List Bool) × List Bool → ProbComp Bool), IsPPTOn encAdvisedInput encBool A →
        ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun lam => (advice lam).length) →
        let stepGap := fun lam h b =>
          let test := fun word => A ((lam, advice lam), word)
          Game.advantage (distinguishingGame (S.acyclicGame lam h b) test)
            (distinguishingGame (S.acyclicGame lam (h + 1) b) test)
        (LPNAssumption εL δ → ∃ e : ℕ → ℝ≥0, Negligible e ∧
          ∀ lam, S.Tests lam → ∀ b h, h < fields lam → stepGap lam h b ≤ e lam) ∧
        (DCRAssumption εD → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam → ∀ b,
          (stepGap lam (fields lam) b : ℝ) ≤ (2 : ℝ) ^ (-dcrExponent εD (S.prm lam).t))) ∧
      (∀ lam, S.Tests lam → ∀ b, CloseTo (S.acyclicCappedGame lam b) (S.acyclicGame lam 0 b)
        (ENNReal.ofReal (keyCycleSamplingError (S.prm lam) lam))) ∧
      (∀ lam, Pr[(S.acyclicKeyGen lam).run.eval, {keys | keys.1.1 = PublicKey.modulus 0}] ≤
        2 * Real.exp (-(8 * (logLam lam : ℝ) ^ 2))) ∧
      (∀ lam b keys, keys ∈ generated lam → keys.1.1 ≠ .modulus 0 →
        ∀ c ∈ (S.closedEnc lam keys.1.1 b).run.eval.support, S.closedDec lam keys.2 c = b) ∧
      IsPPTOn encUnary (encProd encBits encBits) keyGen ∧
      IsPPTOn (encKeyedInput encBool) encBits (fun a => encrypt a.1 a.2.1 a.2.2) ∧
      (DCRAssumption εD → LPNAssumption εL δ →
        NonuniformlyIndistinguishable (fun lam => S.acyclicGame lam 0 false)
          (fun lam => S.acyclicGame lam 0 true) ∧
        NonuniformlyIndistinguishable (fun lam => S.acyclicCappedGame lam false)
          (fun lam => S.acyclicCappedGame lam true) ∧
        Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen encrypt)

end LevelledHE.Statements

end
