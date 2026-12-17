module

public import LevelledHE.Statements.thm_se_security_quant
public import LevelledHE.Lib.SESecurity.Advantage
public import LevelledHE.Lib.SESecurity.Loss
public import LevelledHE.Lib.SESecurity.ReductionSize
public import LevelledHE.Lib.SEInfra.Interpreter
public import LevelledHE.Statements.lem_se_hybrid_step
public import LevelledHE.Statements.lem_se_tests

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Crypto Cslib.Probability SE Lib.SESecurity

set_option exponentiation.threshold 512 in
/-- The quantitative reduction with the fixed interpreter, proving the second
conjunct of `Statements.thm_se_security_quant` independently. -/
theorem exists_quantitative_reduction
    (hIdeal : Statements.lem_se_ideal)
    (hHybrid : Statements.lem_se_hybrid_step)
    (hInstance : Statements.lem_se_instance)
    (hTests : Statements.lem_se_tests)
    (hUniform : Statements.lem_se_uniform_sampler) :
  ∃ A : AdvisedTest,
    (∀ (ell n R : ℕ) (C : BinaryBooleanCircuit n 1), 2 ^ 12 ≤ R →
      1 + ell + booleanCircuitSize C ≤ 2 * R ^ 40 →
      ∃ advice : List Bool,
        A.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
        ∀ word, word.length = n →
          ProbComp.eval (A.atSize ell advice word) = PMF.pure (evalBooleanWord C word 0)) ∧
    ∀ (P : PrimeSampler) (ε : ℝ), 2 / 3 < ε → ε < 1 → SEDDHAssumption P seT ε →
    ∀ ell₀ : ℕ, SEDDHBoundFrom P seT ε A ell₀ →
    ∀ (L : ℕ → ℕ)
      (D : (lam : ℕ) → BinaryBooleanCircuit (levelledViewWidth (SE.params lam) (L lam)) 1),
      let R (lam : ℕ) : ℕ := 2 ^ 12 + lam + L lam + booleanCircuitSize (D lam)
      (∀ (K₀ j : ℝ), 1 ≤ K₀ → (∀ lam, (R lam : ℝ) ≤ K₀ * ((lam : ℝ) + 2) ^ j) →
        let cD := (max 1 (⌈j⌉ + ⌈Real.logb 2 K₀⌉) : ℤ).toNat
        ∀ lam, R lam ≤ 2 ^ (cD * logLam lam)) ∧
      ∀ cD : ℕ, 1 ≤ cD → (∀ lam, R lam ≤ 2 ^ (cD * logLam lam)) →
        let Vsec := max (2 ^ 512) (max ⌈(ell₀ : ℝ) ^ (2 / 3 : ℝ)⌉₊
          ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊)
        ∀ lam : ℕ,
          let v := logLam lam
          (Vsec ≤ v ↔ 2 ^ (Vsec - 1) - 1 ≤ lam) ∧
          (Vsec ≤ v →
            let p := SE.params lam
            let eta := seddhExponent ε p.ell
            let U := p.U (L lam)
            let S_D := booleanCircuitSize (D lam) + simulatorGateBudget p (L lam)
            let statLoss : ℝ := 6 * (U - 1 : ℕ) * rangeDrawError p.t
            let stepLoss : ℝ := (2 : ℝ) ^ (-eta) + statLoss + 1 / (p.Nstar : ℝ)
            let loss : ℝ := 2 * (setupError P p.t + U * rangeDrawError p.t) + 2 * U * stepLoss
            SE.SetupTests lam ∧ ell₀ ≤ p.ell ∧ seT p.ell = p.t ∧ p.t ∈ P.lengths ∧
            ((128 * cD * v : ℕ) : ℝ) ≤ eta ∧
            S_D ≤ R lam ^ 40 ∧ ((R lam ^ 40 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧
            ((R lam ^ 128 : ℕ) : ℝ) ≤ (2 : ℝ) ^ eta ∧
            circuitAdvantage (D lam) (levelledViewLaw P lam (L lam) false)
              (levelledViewLaw P lam (L lam) true) ≤ loss ∧
            loss ≤ 4 * P.delta p.t + 2 * P.epsilon p.t + (2 : ℝ) ^ (-eta / 3) ∧
            (P.IsUniform → loss ≤ (2 : ℝ) ^ (-eta / 3)) ∧
            ∀ (b : Bool) (j : ℕ), 1 ≤ j → j ≤ U →
              let hybrid := levelledHybridLaw P lam (L lam) b
              let gap := circuitAdvantage (D lam) (hybrid j) (hybrid (j - 1))
              gap ≤ stepLoss ∧
              let realLaw := seddhReal P seT p.ell
              let randomLaw := seddhRandom P seT p.ell
              ∃ advice : List Bool,
                A.SizeAtMostOn p.ell advice (realLaw.support ∪ randomLaw.support) (R lam ^ 128 : ℕ) ∧
                gap ≤ (A.advantage p.ell advice realLaw randomLaw : ℝ) + statLoss) := by
  obtain ⟨A, hA⟩ := Lib.SEInfra.exists_booleanCircuitInterpreter
  refine ⟨A, hA, ?_⟩
  intro P ε hε hε' _ ell₀ hFrom L D
  let R (lam : ℕ) := 2 ^ 12 + lam + L lam + booleanCircuitSize (D lam)
  constructor
  · intro K j hK hR
    exact polynomial_R_le_two_pow R (fun lam => by dsimp only [R]; omega) hK hR
  · intro cD hcD hR
    dsimp only
    intro lam
    let Vsec := max (2 ^ 512) (max ⌈(ell₀ : ℝ) ^ (2 / 3 : ℝ)⌉₊
      ⌈(128 * cD : ℝ) ^ (2 / (3 * ε - 2))⌉₊)
    let v := logLam lam
    have hV512 : 2 ^ 512 ≤ Vsec := le_max_left _ _
    have hVpos : 0 < Vsec := (Nat.pow_pos (by decide : 0 < 2)).trans_le hV512
    refine ⟨logLam_cutoff_iff hVpos, ?_⟩
    intro hv
    let p := SE.params lam
    let eta := seddhExponent ε p.ell
    let U := p.U (L lam)
    let statLoss : ℝ := 6 * (U - 1 : ℕ) * rangeDrawError p.t
    let stepLoss : ℝ := (2 : ℝ) ^ (-eta) + statLoss + 1 / (p.Nstar : ℝ)
    have hv₀ : 2 ^ 512 ≤ v := hV512.trans hv
    have hv₅₁₂ : 512 ≤ v := (Nat.lt_pow_self (a := 2) (n := 512) (by decide)).le.trans hv₀
    have hv₂ : 2 ≤ v := by omega
    have ht : SE.SetupTests lam := hTests.2.1 _ ((hTests.1 lam).mpr hv₀)
    have hInst := hInstance v hv₂
    have hT : seT p.ell = p.t := hInst.2.2.2.1
    have hEll₀ : ell₀ ≤ p.ell :=
      hInst.2.2.2.2.2.2 ell₀ ((le_max_left _ _).trans ((le_max_right _ _).trans hv))
    have hEll : 1 ≤ p.ell := by
      have hn : 0 < v ^ 3 := by positivity
      have he : v ^ 3 ≤ p.ell ^ 2 := hInst.1
      by_contra! h
      have hz : p.ell = 0 := by omega
      rw [hz] at he
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.le_zero] at he
      exact hn.ne' he
    have hBound := hFrom p.ell hEll₀
    have htP : p.t ∈ P.lengths := hT ▸ hBound.1
    have hMargin : ((128 * cD * v : ℕ) : ℝ) ≤ eta :=
      interpreter_margin hInstance hε hcD hv₂
        ((le_max_right _ _).trans ((le_max_right _ _).trans hv))
    have hEtaUpp : eta ≤ (v : ℝ) ^ 2 + 1 := hardness_scale_le_square_add_one hε'.le (by omega)
    have hEtaLow : 6 ≤ eta := by
      have hn : 6 ≤ 128 * cD * v := by
        have h := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hcD) hv₂
        omega
      exact (by exact_mod_cast hn : (6 : ℝ) ≤ ((128 * cD * v : ℕ) : ℝ)).trans hMargin
    obtain ⟨hSD, hFraming, hTwoU⟩ := simulator_reduction_sizes hv₅₁₂ ht
      (rfl : R lam = 2 ^ 12 + lam + L lam + booleanCircuitSize (D lam))
    obtain ⟨hSize40, hSize128, hU⟩ := reduction_sizes_le_hardness (hR lam) hTwoU hMargin
    have hR12 : 2 ^ 12 ≤ R lam := by dsimp only [R]; omega
    have hstep (b : Bool) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ U) :
        let H := levelledHybridLaw P lam (L lam) b
        let gap := circuitAdvantage (D lam) (H j) (H (j - 1))
        gap ≤ stepLoss ∧
        let realLaw := seddhReal P seT p.ell
        let randomLaw := seddhRandom P seT p.ell
        ∃ advice : List Bool,
          A.SizeAtMostOn p.ell advice (realLaw.support ∪ randomLaw.support) (R lam ^ 128 : ℕ) ∧
          gap ≤ (A.advantage p.ell advice realLaw randomLaw : ℝ) + statLoss := by
      let realLaw := seddhReal P seT p.ell
      let randomLaw := seddhRandom P seT p.ell
      obtain ⟨_, _, _, _, _, hcompose⟩ := hHybrid P lam (L lam) j b ht htP hj hj'
      obtain ⟨_, _, _, reduction, hred, tape, _, hgap⟩ := hcompose (D lam)
      let C := reduction tape
      have hc : 1 + p.ell + booleanCircuitSize C ≤ 2 * R lam ^ 40 := by
        have hsize := (hred tape).1.trans hSD
        change booleanCircuitSize C ≤ R lam ^ 40 at hsize
        change 1 + p.ell ≤ R lam ^ 40 at hFraming
        omega
      obtain ⟨adv, hb, hEval⟩ := hA p.ell (20 * p.t) (R lam) C hR12 hc
      have hWidth (word : List Bool) (hw : word ∈ realLaw.support ∪ randomLaw.support) :
          word.length = 20 * p.t := by
        rw [← hT]
        exact length_of_mem_seddhSupport hw
      have hb' : A.SizeAtMostOn p.ell adv (realLaw.support ∪ randomLaw.support) (R lam ^ 128 : ℕ) :=
        ⟨hb.1, fun word hw => hb.2 word (hWidth word hw)⟩
      have hDDHSize :
          A.SizeAtMostOn p.ell adv (realLaw.support ∪ randomLaw.support) ((2 : ℝ) ^ eta) :=
        ⟨hb'.1.trans hSize128, fun word hw => (hb'.2 word hw).trans hSize128⟩
      have hDDH := hBound.2 hEll adv hDDHSize
      have hAdv := advisedAdvantage_eq_circuitAdvantage C realLaw randomLaw
        (fun word hw => hEval word (hWidth word hw))
      change circuitAdvantage (D lam) (levelledHybridLaw P lam (L lam) b j)
        (levelledHybridLaw P lam (L lam) b (j - 1)) ≤ circuitAdvantage C realLaw randomLaw + statLoss
        at hgap
      rw [← hAdv] at hgap
      refine ⟨?_, adv, hb', hgap⟩
      have hn : 0 ≤ 1 / (p.Nstar : ℝ) := by positivity
      dsimp only [stepLoss]
      linarith only [hDDH, hgap, hn]
    have hAdvBound := levelledAdvantage_two_paths hIdeal P lam (L lam) ht htP (D lam) stepLoss
      (fun b j hj hj' => (hstep b j hj hj').1)
    have hLoss := security_loss_le hUniform P (show 4 ≤ v by omega)
      hEtaLow hEtaUpp hU
    exact ⟨ht, hEll₀, hT, htP, hMargin, hSD, hSize40, hSize128,
      hAdvBound, hLoss.1, hLoss.2, hstep⟩

end LevelledHE.Lib.SESecurity

end
