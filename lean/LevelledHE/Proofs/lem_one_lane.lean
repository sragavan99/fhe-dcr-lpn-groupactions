module

public import LevelledHE.Statements.lem_one_lane
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_interval_failure
public import LevelledHE.Proofs.lem_recurrence
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Lib.Lanes.LaneBounds
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Lib.Lanes.ExactRun
public import CslibFrontier.Probability.PMF.ToReal

/-! Proof of `lem_one_lane` by the exact read bound, sampler coupling, and slot recurrence. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.Lanes
open scoped ENNReal

theorem lem_one_lane : Statements.lem_one_lane := by
  intro α θ δ' lam tests N keys hkeys C hw hlevels hinputs hwidth hsize x inputs hx hi henc
  let p := params α θ δ' lam
  let π := p.toTransitionParams
  obtain ⟨ha, hP, _, _⟩ := (lem_admissible α θ δ' lam).2 tests
  let prog := laneRun π p.Gamma (fun h => (keys h).pub) C inputs
  let bad : Set ℕ := {c | ¬ (IsUnit (c : ZMod (N p.Gamma ^ 2)) ∧
    decodedBit (N p.Gamma) c = (C.valuesAt x p.Gamma).getD 0 false)}
  change Pr[ProbComp.eval (DrawComp.run prog), bad] < 1 / 2048
  let q := 2 * C.size * π.K * π.R.card
  let β := 2 * Real.exp (-(7 / 10 : ℝ) * (Nat.clog 2 p.Xi : ℝ))
  have hK : π.K ≤ p.Kstar := by
    rw [TransitionParams.K, ← Finset.card_range p.Kstar]
    exact Finset.card_le_card (fun P hPmem => Finset.mem_range.mpr (hP P hPmem))
  have hR : π.R.card = p.Rlist.length := by
    change p.Rlist.toFinset.card = p.Rlist.length
    exact List.toFinset_card_of_nodup ((Sanity.Params.lists_sorted α θ δ' lam).2.imp (ne_of_lt))
  have hq : q ≤ 2 * p.H * p.Kstar * p.Rlist.length := by
    dsimp only [q]
    rw [hR]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsize) hK)
  have hβ (r : ℕ) (hr : r ∈ π.R) : readFailureBound π r ≤ β := by
    obtain ⟨hrPrime, hrOdd⟩ := ha.oddPrime_R r hr
    have hwPos : 0 < p.w r := ha.w_pos r hr
    have he := @read_exponent_le α θ δ' lam r hwPos hrPrime hrOdd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 2)
  have hfieldExact (r : ℕ) (hr : r ∈ π.R) : DrawComp.exactEval (drawField π.t r) =
      (PMF.uniformOfFintype (Fin (max r 1))).map Fin.val := by
    have hprime := (ha.oddPrime_R r hr).1
    obtain ⟨h₀, h₁⟩ := lem_samplers.2.2.2.2.2.2.2.2.2.2.2 π.t r hprime
    exact exactEval_drawField_eq_uniform π.t r hprime.pos h₀ h₁
  have hasm := exact_run_read_failure_le π C inputs keys β
    (mul_nonneg (by norm_num) (Real.exp_pos _).le) hfieldExact (fun h hh r ω =>
      ((lem_interval_failure π ha (keys h) (hkeys h (hlevels ▸ hh)).1).1 r r.2 ω).trans (hβ r r.2))
  have hN0 : IsModulus π.t (N 0) := by
    obtain ⟨h0, hN, _⟩ := hkeys 0 (gamma_pos α θ δ' lam)
    exact hN ▸ h0.modulus
  have hrec := lem_recurrence π ha p.Gamma (errorBound_gamma_le tests) C hw hlevels hwidth N keys hN0 hkeys
    x inputs (hx.trans hinputs.symm) (hi.trans hinputs.symm) (hinputs.symm ▸ henc)
  have hmap : DrawComp.exactEval prog = (DrawComp.exactEval (drawRunCoins π C)).map
      (fun u => (runSlots (fun h => (keys h).pub) C inputs u p.Gamma).getD 0 0) := by
    simp only [prog, laneRun, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
      OracleComp.evalWith_pure, PMF.map, Function.comp_def]
    rfl
  have hexact : Pr[DrawComp.exactEval prog, bad] ≤ 1 / 4096 := by
    rw [hmap, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure_toReal_mono _ (t := {u | ¬ RunReadsInInterval keys C inputs u}) ?_).trans
      (hasm.trans (exact_read_budget α θ δ' lam hq))
    intro u hbad hreads
    have h := (hrec u hreads p.Gamma le_rfl).2 0 (hwidth ▸ Nat.zero_lt_one)
    exact hbad ⟨h.1.1, h.2.2⟩
  let m := C.size * (2 * (decCoinKeys π).length)
  let mCap := 3 * p.H * p.Kstar * numVars π
  let ε := ((2 : ℝ≥0∞) ^ (p.t ^ 2))⁻¹
  have hfield : ∀ r ∈ π.R, (SamplerRequest.field π.t r).sampler.exhaustion ≤ ε := by
    intro r hr
    have hl : r ∈ p.Rlist := List.mem_toFinset.mp hr
    have hlt := lem_samplers.2.2.2.1 α θ δ' lam tests.t_ge r hl
    exact (lem_samplers.2.2.1 p.t r tests.t_ge (ha.oddPrime_R r hr).1 hlt).2.1.le
  have hc := laneRun_drawsAtMost hfield p.Gamma (fun h => (keys h).pub) C inputs
  have hm : m ≤ mCap := by
    dsimp only [m, mCap]
    rw [length_decCoinKeys]
    calc
      C.size * (2 * (π.K * numVars π)) = 2 * C.size * π.K * numVars π := by ring
      _ ≤ 3 * p.H * p.Kstar * numVars π :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hsize) hK)
  have hclose : CloseTo (ProbComp.eval (DrawComp.run prog)) (DrawComp.exactEval prog) (m * ε) :=
    (lem_samplers.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ hc).2
  have hfin : (m : ℝ≥0∞) * ε ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num)))
  have hcap : ((m : ℝ≥0∞) * ε).toReal < 1 / 4096 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, show ε.toReal = ((2 : ℝ) ^ (p.t ^ 2))⁻¹ by
      simp only [ε, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat], ← div_eq_mul_inv]
    have hmR : (m : ℝ) ≤ mCap := by exact_mod_cast hm
    have hcap' : (mCap : ℝ) / 2 ^ (p.t ^ 2) < 1 / 4096 := by
      simpa only [mCap, Nat.cast_mul, Nat.cast_ofNat] using tests.sampler_caps
    exact (div_le_div_of_nonneg_right hmR (pow_nonneg (by norm_num) _)).trans_lt hcap'
  rw [← ENNReal.ofReal_toReal hfin] at hclose
  have hdiff := hclose.abs_toReal_sub_le ENNReal.toReal_nonneg bad
  have hle := (abs_le.mp hdiff).2
  linarith only [hexact, hcap, hle]

end LevelledHE

end
