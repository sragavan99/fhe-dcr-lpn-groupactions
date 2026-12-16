module

public import LevelledHE.Statements.rem_g_published_pp
public import LevelledHE.Proofs.lem_g_hybrid
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GSetup.Averaging
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.GSecurity.Coupling

@[expose] public section

namespace LevelledHE

open G Filter Cslib Cslib.Crypto Cslib.Probability Lib
open P2 (QuantumTest)
open scoped ENNReal NNReal

private theorem fixedDescription_secure
    (hp : Statements.lem_g_params) (hh : Statements.lem_g_hybrid)
    (F : ActionFamily) (εA : ℝ) (hddh : PointwiseDDH F εA)
    (published : ℕ → List Bool) (depths : ℕ → ℕ)
    (hv : ∀ᶠ lam in atTop, F.ValidWord (G.params lam).b (published (G.params lam).b))
    (hd : PolynomiallyBounded depths)
    (hsmall : ∀ (p : Params) (L : ℕ) (D : GroupAction p.b), F.ValidDescription D →
      ActBound F.act D → ∀ bit, p.dictionaryList.length = p.J →
        CloseTo (levelledINDCPALawWithDescription F p L D.pp bit) (levelledHybridLaw p L D 0 bit)
          (ENNReal.ofReal (levelledSamplingError p L))) :
    QuantumTest.EnsemblesIndistinguishable
      (fun lam => levelledINDCPALawWithDescription F (G.params lam) (depths lam)
        (published (G.params lam).b) false)
      (fun lam => levelledINDCPALawWithDescription F (G.params lam) (depths lam)
        (published (G.params lam).b) true) := by
  intro A hA hAfit
  obtain ⟨P, hP⟩ := hh F depths hd
  have hbudget : ∀ᶠ lam : ℕ in atTop,
      (((A lam).size + P.eval lam : ℕ) : ℝ) ≤ 2 ^ ddhExponent (G.params lam).b εA :=
    GSecurity.ddhBudget_eventually_ge hp hddh.1
      (show PolynomiallyBounded (fun lam => (A lam).size + P.eval lam) from
        hA.add (PolynomiallyBounded.polynomial_eval P))
  have hhard := hp.2.2.2.1.eventually hddh.2
  have hact := hp.2.2.2.2.2.2 F
  apply negligible_of_eventually_le (GSecurity.securityError_negligible hp hddh.1 hd)
  filter_upwards [hv, hAfit, hP, hbudget, hhard, hact] with lam hv' hf hP' hbudget' hhard' hact'
  let p := G.params lam
  let L := depths lam
  let K := levelledHybridCount p L
  let delta := levelledSamplingError p L
  let d := (2 : ℝ) ^ (-ddhExponent p.b εA)
  let word := published p.b
  obtain ⟨D, hD⟩ := (F.descriptionSupport p.b word).mp hv'
  have hword : D.pp = word := F.descriptionWord p.b word D hD
  have hDvalid : F.ValidDescription D := by
    simpa only [ActionFamily.ValidDescription, hword] using hD
  have hlen : p.dictionaryList.length = p.J := (hp.1 lam).2.2.2.2
  let view := fun bit => levelledINDCPALawWithDescription F p L D.pp bit
  let hyb := fun k bit => levelledHybridLaw p L D k bit
  have hf' (bit : Bool) : QuantumTest.Fits (A lam).inputQubits (view bit) := by
    cases bit
    · simpa only [view, hword, p, L, word] using hf.1
    · simpa only [view, hword, p, L, word] using hf.2
  have hpath (bit : Bool) (k : ℕ) (hk : k < K) :
      (Game.advantage (GSecurity.framedGame (A lam) (hyb k bit))
        (GSecurity.framedGame (A lam) (hyb (k+1) bit)) : ℝ) ≤ d + 2 * delta := by
    have hk' : k ≤ L * p.dictionaryList.length := Nat.lt_succ_iff.mp hk
    obtain ⟨step, hstep⟩ := GSecurity.hybridStep_of_index hk'
    obtain ⟨B, hw, hsz, _, _, hcmp⟩ := hP' bit step (A lam) (fun D' hD' =>
      ⟨GSecurity.fits_hybrid_of_fits_published F p L D D' hDvalid hD' _ bit (hf' bit),
        GSecurity.fits_hybrid_of_fits_published F p L D D' hDvalid hD' _ bit (hf' bit)⟩)
    have hsize' : (B.size : ℝ) ≤ (2 : ℝ) ^ ddhExponent p.b εA :=
      (show (B.size : ℝ) ≤ ((A lam).size + P.eval lam : ℕ) by exact_mod_cast hsz).trans hbudget'
    have hhD := hhard'.2 D hDvalid B hw hsize'
    have hreal := (hcmp D hDvalid).1
    have hrand := (hcmp D hDvalid).2
    rw [hstep] at hreal hrand
    rw [Game.coe_advantage]
    exact GSecurity.hybridHop_le hreal hrand (by
      simpa only [QuantumTest.advantage, Game.coe_advantage, Game.coe_succProbability] using hhD)
  have hbound := GSecurity.twoBitHybrid_bound (A lam) view hyb K
    (GSecurity.samplingError_nonneg p L)
    (fun bit => hsmall p L D hDvalid (hact'.2.1 D hDvalid) bit hlen)
    (GSecurity.finalHybrid_bit_independent p L D) hpath
  have hKn : K = L * p.J + 1 := by rw [show K = L * p.dictionaryList.length + 1 from rfl, hlen]
  apply NNReal.coe_le_coe.mp
  change ((A lam).advantage
      ((levelledINDCPALawWithDescription F p L word false).map _)
      ((levelledINDCPALawWithDescription F p L word true).map _) : ℝ) ≤
    (Real.toNNReal (2 * delta + 2 * (L * p.J + 1) * (d + 2 * delta)) : ℝ)
  rw [← hword, GSecurity.advantage_eq_framedGame, Real.coe_toNNReal]
  · exact hbound.trans_eq (by rw [hKn, add_comm d, Nat.cast_add, Nat.cast_mul, Nat.cast_one])
  · have hd : 0 ≤ d := by positivity
    have hdelta : 0 ≤ delta := GSecurity.samplingError_nonneg p L
    positivity

theorem rem_g_published_pp : Statements.rem_g_published_pp := by
  intro F εA hddh
  refine ⟨GSetup.ddhAssumption_of_pointwise F εA hddh, ?_⟩
  intro published depths hv hd
  exact fixedDescription_secure lem_g_params lem_g_hybrid F εA hddh published depths hv hd
    (GSecurity.publishedView_closeTo_initialHybrid F)

end LevelledHE
end
