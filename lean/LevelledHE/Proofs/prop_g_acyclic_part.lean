module

public import LevelledHE.Statements.prop_g_acyclic_part
public import LevelledHE.Lib.GCycle.AcyclicLaw
public import LevelledHE.Lib.GCycle.ActCircuit
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Proofs.lem_g_params
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE

open G Cslib Cslib.Crypto Filter
open scoped NNReal

theorem prop_g_acyclic_part : Statements.prop_g_acyclic_part := by
  intro F εA hddh A hA hw
  obtain ⟨P, B, hB⟩ := Lib.GCycle.acyclicPreprocess_circuits F A hw
  obtain ⟨hε, hddh⟩ := hddh
  have hbudget : ∀ᶠ lam : ℕ in atTop, (((A lam).size + P.eval lam : ℕ) : ℝ) ≤
      2 ^ ddhExponent (G.params lam).b εA := by
    have hp : PolynomiallyBounded (fun lam => P.eval lam) := by
      exact PolynomiallyBounded.polynomial_eval P
    exact Lib.GSecurity.ddhBudget_eventually_ge lem_g_params hε (hA.add hp)
  have hparams := lem_g_params
  have hasym := hparams.2.2.2.1
  have hact := hparams.2.2.2.2.2.2 F
  have hquant : ∀ᶠ lam : ℕ in atTop,
      let p := G.params lam
      let real := ddhReal F p.b
      let random := ddhRandom F p.b
      let adv := (A lam).advantage (closedAcyclicGame F p true) (closedAcyclicGame F p false)
      closedAcyclicGame F p false = real ∧
      (∀ bit, (B lam bit).inputQubits = ddhInputWidth F p.b ∧ (B lam bit).RunsOnce (A lam) ∧
        (B lam bit).size ≤ (A lam).size + P.eval lam ∧
        ∀ word ∈ real.support ∪ random.support,
          (B lam bit).run word = (closedAcyclicPreprocess F p.b bit word).bind (A lam).run) ∧
      (adv : ℝ) ≤ ((B lam false).advantage real random : ℝ) +
        ((B lam true).advantage real random : ℝ) + 4 * actionError p.b ∧
      (adv : ℝ) ≤ 2 * 2 ^ (-ddhExponent p.b εA) + 4 * actionError p.b := by
    filter_upwards [hB, hasym.eventually hddh, hact, hbudget] with lam hB hd hact hbudget
    have hcomp := Lib.GCycle.acyclic_advantage_bound F (G.params lam) (A lam) (B lam)
      hd.1 hact.2.1 (fun bit => (hB bit).2.2.2)
    refine ⟨Lib.GCycle.closedAcyclicGame_false F _ hd.1, hB, hcomp, hcomp.trans ?_⟩
    have hsmall (bit : Bool) : ((B lam bit).size : ℝ) ≤ 2 ^ ddhExponent (G.params lam).b εA := by
      apply le_trans _ hbudget
      exact_mod_cast (hB bit).2.2.1
    have h₀ := hd.2 (B lam false) (hB false).1 (hsmall false)
    have h₁ := hd.2 (B lam true) (hB true).1 (hsmall true)
    linarith only [h₀, h₁]
  refine ⟨⟨P, hquant.mono fun lam h => ⟨h.1, B lam, h.2⟩⟩, ?_⟩
  obtain ⟨hddhNeg, _, hactNeg⟩ := Lib.GSecurity.parameterErrors_negligible lem_g_params hε
  apply negligible_of_eventually_le ((hddhNeg.const_mul 2).add (hactNeg.const_mul 4))
  filter_upwards [hquant] with lam h
  apply NNReal.coe_le_coe.mp
  simpa only [Pi.add_apply, Pi.mul_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (2 : ℝ) ^ (-ddhExponent (G.params lam).b εA)),
    Real.coe_toNNReal _ (Lib.GCycle.actionError_nonneg _)] using h.2.2.2

end LevelledHE

end
