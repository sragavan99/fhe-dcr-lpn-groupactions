module

public import LevelledHE.Statements.rem_acyclic_part
public import LevelledHE.Proofs.lem_closed_correct
public import LevelledHE.Proofs.lem_closed_efficiency
public import LevelledHE.Proofs.lem_cycle_game
public import LevelledHE.Proofs.lem_multihop
public import LevelledHE.Lib.Evidence.AcyclicMask
import LevelledHE.Lib.Costs.ClosedKeys
import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_dec_circuit
import LevelledHE.Proofs.lem_efficiency
import LevelledHE.Proofs.lem_param_asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import LevelledHE.Proofs.lem_paillier
import LevelledHE.Proofs.lem_paillier_hybrid
import LevelledHE.Proofs.lem_mask_hybrid
import LevelledHE.Proofs.lem_samplers

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.Evidence
open scoped NNReal

private theorem closedKeyGen_ppt_from_template {εD δ εL : ℝ} (S : LevelledSetup)
    (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') (hθ : 1 ≤ S.theta)
    (hεD : 0 < εD) (hεL : 0 < εL) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encUnary encClosedKeys (fun lam => (S.closedKeyGen lam).run) := by
  obtain ⟨nandGen, identGen, hGen⟩ := lem_dec_circuit.2
  let S' : LevelledSetup := ⟨S.alpha, S.theta, S.delta', nandGen, identGen⟩
  obtain ⟨p, hp⟩ := lem_efficiency εD δ εL hδ hδ₁ hεD hεL S' ht hGen
  obtain ⟨q, T, hT, hq⟩ := Lib.Costs.closedKeyGen_timedOn S' htable hθ hp
  apply isPPTOn_iff_exists_polyBounded_computesInTimeOn.mpr
  refine ⟨T, ⟨q.eval, PolynomiallyBounded.polynomial_eval q, fun lam => ?_⟩, hT⟩
  simpa only [encUnary_apply, List.length_replicate] using hq () lam (Set.mem_univ lam)

theorem rem_acyclic_part : Statements.rem_acyclic_part := by
  refine ⟨lem_closed_correct, lem_multihop, lem_closed_efficiency, lem_cycle_game, ?_⟩
  intro εD εL δ hεD hεL hδ hδ₁ _ S hθ _ _ ht
  dsimp only
  have hθ₀ : 0 ≤ S.theta := zero_le_one.trans hθ
  have hα₀ : 0 ≤ S.alpha := hθ₀.trans ht.theta_le_alpha
  have htable := Lib.Efficiency.paramTable_at_lambda S
    (Lib.EfficiencyAlt.paramTable_polyTime S hθ₀ hα₀ ht.delta'_pos.le)
  have hsteps : ∀ D, IsPPTOn encAdvisedInput encBool D → ∀ advice : ℕ → List Bool,
      PolynomiallyBounded (fun lam => (advice lam).length) →
      (LPNAssumption εL δ → ∃ e : ℕ → ℝ≥0, Negligible e ∧
        ∀ lam, S.Tests lam → ∀ b h, h < (rList (S.tp lam)).length →
          acyclicStepGap S D advice lam h b ≤ e lam) ∧
      (DCRAssumption εD → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam → ∀ b,
        (acyclicStepGap S D advice lam (rList (S.tp lam)).length b : ℝ) ≤
          (2 : ℝ) ^ (-dcrExponent εD (S.prm lam).t)) :=
    fun D hD advice hadv => ⟨acyclic_mask_step lem_samplers lem_mask_hybrid S ht D hD advice hadv,
      acyclic_paillier_step lem_samplers lem_paillier_hybrid S ht hεD htable D hD advice hadv⟩
  refine ⟨closedEval_length S, Lib.Main.ciphertextWidth_bound S hθ, acyclicGame_initial S,
    acyclicGame_terminal S, hsteps,
    acyclicCappedGame_closeTo lem_samplers S, acyclicKeyGen_dummy_le lem_samplers S,
    fun lam b keys hk hnd c hc => acyclic_fresh_correct lem_samplers lem_paillier S lam b keys hk hnd hc,
    acyclicKeyWords_ppt S htable (closedKeyGen_ppt_from_template S ht hθ hεD hεL hδ hδ₁ htable),
    acyclicEncryptWord_ppt S htable, ?_⟩
  intro hDCR hLPN
  have hExact := acyclic_exact_secure_of_steps lem_param_asymptotics S ht fun D hD advice hadv =>
    ⟨(hsteps D hD advice hadv).1 hLPN, (hsteps D hD advice hadv).2 hDCR⟩
  have hCapped := acyclic_capped_secure lem_samplers lem_admissible lem_param_asymptotics S ht hExact
  exact ⟨hExact, hCapped, acyclic_indcpa_of_capped_secure S hCapped⟩

end LevelledHE

end
