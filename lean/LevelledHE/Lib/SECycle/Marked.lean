module

public import LevelledHE.Lib.SECycle.AcyclicLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Clock

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

private def adviceDecoder : Decoder (encProd encUnary encBits) := .pair .unary .bits

private theorem adviceReindex_polyTime :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => (adviceDecoder.decode a.1.2, a.2))
      encAdvisedInput encAdvisedInput := by
  obtain ⟨d, e, hD⟩ := adviceDecoder.computable
  have ha : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2) encAdvisedInput encBits := by
    unfold encAdvisedInput encAdvisedInputWith
    polytime
  have hw : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.2) encAdvisedInput encBits := by
    unfold encAdvisedInput encAdvisedInputWith
    polytime
  exact (hD.computableInPolyTime.comp ha).prod hw

private theorem eventually_ell_ge (ell₀ : ℕ) : ∀ᶠ lam in atTop, ell₀ ≤ (SE.params lam).ell := by
  let v₀ := max 2 ⌈(ell₀ : ℝ) ^ (2 / 3 : ℝ)⌉₊
  filter_upwards [Lib.SESecurity.eventually_logLam_ge v₀] with lam hv
  have hInst := lem_se_instance (logLam lam) ((le_max_left _ _).trans hv)
  exact hInst.2.2.2.2.2.2 ell₀ ((le_max_right _ _).trans hv)

theorem keyCycleDefined_eventually_of_markedDDH (P : SE.PrimeSampler) (ε : ℝ)
    (hDDH : SE.SEDDHAssumption P SE.seT ε) : ∀ᶠ lam in atTop, SE.KeyCycleDefined P lam := by
  obtain ⟨D, hD⟩ := Lib.SEInfra.exists_cycleCircuitInterpreter
  obtain ⟨ell₀, hBound⟩ := hDDH.2.2.2 D
  filter_upwards [eventually_ell_ge ell₀, eventually_ge_atTop SE.setupCutoff] with lam hcut hlam
  have ht := lem_se_tests.2.1 lam hlam
  exact ⟨ht, params_seT_of_tests ht ▸ (hBound _ hcut).1⟩

private theorem polynomial_budget_eventually {R : ℕ → ℕ} (hR : PolynomiallyBounded R)
    (hdom : ∀ lam, lam ≤ R lam) {ε : ℝ} (hε : 2 / 3 < ε) (hε' : ε < 1) :
    ∀ᶠ lam in atTop, (R lam : ℝ) ≤ 2 ^ SE.seddhExponent ε (SE.params lam).ell := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hR
  let K : ℝ := (c : ℝ) + 1
  let j : ℝ := d
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hcd' (lam : ℕ) : (R lam : ℝ) ≤ K * ((lam : ℝ) + 2) ^ j := by
    have h := hcd lam
    rw [show j = (d : ℝ) from rfl, Real.rpow_natCast]
    exact (by exact_mod_cast h : (R lam : ℝ) ≤ c * ((lam : ℝ) + 1) ^ d).trans
      (mul_le_mul (by dsimp only [K]; linarith) (by gcongr; norm_num) (by positivity) (by positivity))
  let cD := (max 1 (⌈j⌉ + ⌈Real.logb 2 K⌉) : ℤ).toNat
  have hcD : 1 ≤ cD := by
    exact Int.toNat_le_toNat (le_max_left (1 : ℤ) (⌈j⌉ + ⌈Real.logb 2 K⌉))
  have hExp := Lib.SESecurity.polynomial_R_le_two_pow R hdom hK hcd'
  have hmargin := (Lib.SESecurity.hardness_margin_eventually_iff lem_se_instance ε (by linarith) hε').mpr hε cD hcD
  filter_upwards [hmargin] with lam hmar
  have hle : ((cD * logLam lam : ℕ) : ℝ) ≤ SE.seddhExponent ε (SE.params lam).ell := by
    apply le_trans _ hmar
    exact_mod_cast Nat.mul_le_mul_right (logLam lam) (show cD ≤ 128 * cD by omega)
  have hleR : (R lam : ℝ) ≤ (2 : ℝ) ^ (cD * logLam lam : ℕ) := by exact_mod_cast hExp lam
  rw [← Real.rpow_natCast] at hleR
  exact hleR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)

/-- Reindex an arbitrary PPT test by putting its original unary parameter in the advice.
The marked exponent above two thirds eventually covers the resulting polynomial input budget. -/
theorem tableFreeDDH_of_markedDDH (P : SE.PrimeSampler) {ε : ℝ} (hε : 2 / 3 < ε) (hε' : ε < 1)
    (hDDH : SE.SEDDHAssumption P SE.seT ε) :
    NonuniformlyIndistinguishable (fun lam => SE.tableFreeDDHGame P lam false)
      (fun lam => SE.tableFreeDDHGame P lam true) := by
  intro advice hAdvice A hA
  let Adv lam := encProd encUnary encBits (lam, advice lam)
  let run (a : (ℕ × List Bool) × List Bool) := A (adviceDecoder.decode a.1.2, a.2)
  have hppt : IsPPTOn encAdvisedInput encBool run := hA.preprocess adviceReindex_polyTime
  obtain ⟨k, State, hfinite, machine, c, d, hout, hhalt⟩ := hppt.exists_halting_machine
  let time (a : (ℕ × List Bool) × List Bool) := c * ((encAdvisedInput a).length + 1) ^ d
  let D : AdvisedTest := ⟨run, time, ⟨k, State, hfinite, machine, fun a => ⟨hout a, hhalt _⟩⟩⟩
  obtain ⟨ell₀, hBound⟩ := hDDH.2.2.2 D
  let L lam := 2 * (2 * (4 * (SE.params lam).t) + 1 + (2 * lam + 1 + (advice lam).length)) + 1 +
    20 * (SE.params lam).t
  let R lam := lam + L lam + c * (L lam + 1) ^ d
  have hL : PolynomiallyBounded L := by
    have ht := polynomiallyBounded_params_t
    have hi : PolynomiallyBounded (fun lam : ℕ => lam) := by fun_prop
    have h := (((PolynomiallyBounded.const 2).mul (((PolynomiallyBounded.const 2).mul
        ((PolynomiallyBounded.const 4).mul ht)).add (PolynomiallyBounded.const 1) |>.add
          ((((PolynomiallyBounded.const 2).mul hi).add (PolynomiallyBounded.const 1)).add hAdvice))).add
            (PolynomiallyBounded.const 1)).add ((PolynomiallyBounded.const 20).mul ht)
    exact h
  have hR : PolynomiallyBounded R := by
    have hi : PolynomiallyBounded (fun lam : ℕ => lam) := by fun_prop
    exact (hi.add hL).add ((PolynomiallyBounded.const c).mul ((hL.add (PolynomiallyBounded.const 1)).pow d))
  have hRdom (lam : ℕ) : lam ≤ R lam := by dsimp only [R]; omega
  have hRsize := polynomial_budget_eventually hR hRdom hε hε'
  have hn := negligible_markedDDH_error hε hε'
  apply negligible_of_eventually_le hn
  filter_upwards [hRsize, eventually_ell_ge ell₀] with lam hbudget hcut
  change SE.wordAdvantage (SE.tableFreeDDHGame P lam false) (SE.tableFreeDDHGame P lam true)
    (fun w => A ((lam, advice lam), w)) ≤ _
  by_cases hp : SE.KeyCycleDefined P lam
  · let p := SE.params lam
    have ht : SE.seT p.ell = p.t := params_seT_of_tests hp.1
    let X := SE.seddhReal P SE.seT p.ell
    let Y := SE.seddhRandom P SE.seT p.ell
    have he : 1 ≤ p.ell ∧ p.ell + 1 ≤ 4 * p.t :=
      Lib.SEParams.ell_pos_arity_atV (v := p.v) (params_v_pos lam)
    have ha : (Adv lam).length = 2 * lam + 1 + (advice lam).length := by
      simp only [Adv, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    have hsize : D.SizeAtMostOn p.ell (Adv lam) (X.support ∪ Y.support) ((2 : ℝ) ^ SE.seddhExponent ε p.ell) := by
      refine ⟨?_, ?_⟩
      · apply le_trans _ hbudget
        exact_mod_cast (show (Adv lam).length ≤ R lam by rw [ha]; dsimp only [R, L, p] at *; omega)
      · intro w hw
        have hlen : w.length = 20 * p.t := by rw [← ht]; exact Lib.SESecurity.length_of_mem_seddhSupport hw
        have hinput : (encAdvisedInput ((p.ell, Adv lam), w)).length ≤ L lam := by
          simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
            List.length_replicate, encBits_apply, ha, hlen, L]
          have he' := he.2
          dsimp only [p] at he' ⊢
          omega
        apply le_trans _ hbudget
        apply Nat.cast_le.mpr
        change c * ((encAdvisedInput ((p.ell, Adv lam), w)).length + 1) ^ d ≤ R lam
        exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hinput 1) d)).trans
          (by dsimp only [R]; omega)
    have hddh := (hBound p.ell hcut).2 he.1 (Adv lam) hsize
    have hreindex : D.atSize p.ell (Adv lam) = fun w => A ((lam, advice lam), w) := by
      funext w
      change A (adviceDecoder.decode (encProd encUnary encBits (lam, advice lam)), w) = _
      rw [adviceDecoder.decode_enc]
    have hddh' : (SE.wordAdvantage X Y (fun w => A ((lam, advice lam), w)) : ℝ) ≤
        (2 : ℝ) ^ (-SE.seddhExponent ε p.ell) := by
      change (SE.wordAdvantage X Y (D.atSize p.ell (Adv lam)) : ℝ) ≤ _ at hddh
      rwa [hreindex] at hddh
    simp only [SE.tableFreeDDHGame, ite_eq_left hp, Bool.false_eq_true, ite_false, ite_true]
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hddh'
  · simp only [SE.tableFreeDDHGame, ite_eq_right hp, SE.wordAdvantage, Game.advantage_self]
    exact zero_le

end LevelledHE.Lib.SECycle

end
