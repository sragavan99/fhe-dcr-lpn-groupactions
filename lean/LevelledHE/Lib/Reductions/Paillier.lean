module

public import LevelledHE.Statements.lem_paillier_hybrid
public import LevelledHE.Sanity.Assumptions
public import LevelledHE.Sanity.Width
public import LevelledHE.Sanity.Hybrids
public import LevelledHE.Lib.Reductions.Decay
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.PPT.Extension
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Probability.Uniform
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! The advised DCR test and its two challenge laws. -/

@[expose] public section

namespace LevelledHE.Lib.Reductions

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

/-- The original security parameter and both advice words, read at the DCR size. -/
abbrev encPaillierReductionAdvice : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

private abbrev PaillierReductionInput := (ℕ × (ℕ × List Bool × List Bool)) × (ℕ × ℕ)

private abbrev encPaillierReductionInput : PaillierReductionInput ↪ List Bool :=
  encProd (encProd encUnary encPaillierReductionAdvice) encDCRInput

private abbrev PaillierPrograms := (ℕ × List Bool) × List Bool

private def paillierShift (N μ y : ℕ) : ℕ :=
  (powMod (N * N) (1 + N) (μ % N) * y) % (N * N)

private theorem paillierShift_polyTime :
    ComputableInPolyTime (fun p : PaillierReductionInput × (List Bool × ℕ) =>
      paillierShift p.1.2.1 p.2.2 p.1.2.2)
      (encProd encPaillierReductionInput (encProd encBits encNat)) encNat := by
  unfold paillierShift
  have hpow : ComputableInPolyTime
      (fun p : PaillierReductionInput × (List Bool × ℕ) =>
        powMod (p.1.2.1 * p.1.2.1) (1 + p.1.2.1) (p.2.2 % p.1.2.1))
        (encProd encPaillierReductionInput (encProd encBits encNat)) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  polytime

private def paillierReduction
    (Sim : PaillierPrograms → ProbComp (List Bool × ℕ))
    (A : PaillierPrograms → ProbComp Bool) (p : PaillierReductionInput) : ProbComp Bool := do
  let (aux, μ) ← Sim ((p.1.2.1, p.1.2.2.1), encNat p.2.1)
  A ((p.1.2.1, p.1.2.2.2), encPaillierInput (p.2.1, aux, paillierShift p.2.1 μ p.2.2))

private theorem paillierReduction_ppt
    {Sim : PaillierPrograms → ProbComp (List Bool × ℕ)}
    {A : PaillierPrograms → ProbComp Bool}
    (hSim : IsPPTOn encAdvisedInput (encProd encBits encNat) Sim)
    (hA : IsPPTOn encAdvisedInput encBool A) :
    IsPPTOn encPaillierReductionInput encBool (paillierReduction Sim A) := by
  have hs := hSim.preprocess (input := encPaillierReductionInput) (prepare :=
    fun p : PaillierReductionInput => ((p.1.2.1, p.1.2.2.1), encNat p.2.1))
    (by polytime)
  have hh := paillierShift_polyTime
  have ha := hA.preprocess
    (input := encProd encPaillierReductionInput (encProd encBits encNat)) (prepare :=
      fun p : PaillierReductionInput × (List Bool × ℕ) =>
        ((p.1.1.2.1, p.1.1.2.2.2), encPaillierInput
          (p.1.2.1, p.2.1, paillierShift p.1.2.1 p.2.2 p.1.2.2))) (by polytime)
  exact hs.bind_with (second := fun p out => A ((p.1.2.1, p.1.2.2.2),
    encPaillierInput (p.2.1, out.1, paillierShift p.2.1 out.2 p.2.2))) ha

private theorem paillierShift_val {N : ℕ} [NeZero N] (μ : ℕ) (y : ZMod (N ^ 2)) :
    paillierShift N μ y.val =
      ((1 + (N : ZMod (N ^ 2))) ^ res (μ : ℤ) N * y).val := by
  have hres : res (μ : ℤ) N = μ % N := by simp [res, ← Int.natCast_emod]
  rw [paillierShift, ← pow_two N, hres, ← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_mul, natCast_powMod (pow_ne_zero _ (NeZero.ne N)), Nat.cast_add, Nat.cast_one,
    ZMod.natCast_zmod_val]

private theorem isUnit_paillierBase {N : ℕ} :
    IsUnit (1 + (N : ZMod (N ^ 2))) := by
  refine isUnit_iff_exists_inv.mpr ⟨1 - (N : ZMod (N ^ 2)), ?_⟩
  calc
    (1 + (N : ZMod (N ^ 2))) * (1 - (N : ZMod (N ^ 2))) = 1 - ((N : ℕ) : ZMod (N ^ 2)) ^ 2 := by ring
    _ = 1 := by rw [← Nat.cast_pow, ZMod.natCast_self, sub_zero]

private theorem paillierShift_uniform {N : ℕ} [NeZero N] (μ : ℕ) :
    (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun y : (ZMod (N ^ 2))ˣ => paillierShift N μ (y : ZMod (N ^ 2)).val) =
      (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun y : (ZMod (N ^ 2))ˣ => (y : ZMod (N ^ 2)).val) := by
  obtain ⟨base, hbase⟩ := isUnit_paillierBase (N := N)
  let translate : (ZMod (N ^ 2))ˣ → (ZMod (N ^ 2))ˣ := fun y => base ^ res (μ : ℤ) N * y
  have heq : (fun y : (ZMod (N ^ 2))ˣ => paillierShift N μ (y : ZMod (N ^ 2)).val) =
      (fun y : (ZMod (N ^ 2))ˣ => (y : ZMod (N ^ 2)).val) ∘ translate := by
    funext y
    simp [paillierShift_val, translate, hbase]
  rw [heq, ← PMF.map_comp]
  congr 1
  exact PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (base ^ res (μ : ℤ) N))

private theorem paillierReduction_games
    (Sim : PaillierPrograms → ProbComp (List Bool × ℕ))
    (A : PaillierPrograms → ProbComp Bool)
    (W : PaillierPrograms → ProbComp Bool)
    (hW : ∀ p : PaillierReductionInput, paillierReduction Sim A p =
      W ((p.1.1, encPaillierReductionAdvice p.1.2), encDCRInput p.2))
    (t lam : ℕ) (simAdvice advice : List Bool) :
    let sim := fun N => ProbComp.eval (Sim ((lam, simAdvice), encNat N))
    let adv := fun x => A ((lam, advice), x)
    let red := fun x => W ((t, encPaillierReductionAdvice (lam, simAdvice, advice)), x)
    (distinguishingGame (dcrReal t) red = distinguishingGame (paillierRealWord t sim) adv) ∧
    (distinguishingGame (dcrRandom t) red = distinguishingGame (paillierRandomWord t sim) adv) := by
  dsimp only
  constructor
  · simp only [distinguishingGame_eq_bind, dcrReal, paillierRealWord, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext D
    simp only [← hW ((t, (lam, simAdvice, advice)), (D.modulus, _)), paillierReduction,
      ProbComp.eval_bind]
    rw [PMF.bind_comm]
    congr 1
    funext out
    congr 1
    funext ρ
    rw [paillierShift_val, Units.val_pow_eq_pow_val, encrypt]
  · simp only [distinguishingGame_eq_bind, dcrRandom, paillierRandomWord, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext D
    simp only [← hW ((t, (lam, simAdvice, advice)), (D.modulus, _)), paillierReduction,
      ProbComp.eval_bind]
    rw [PMF.bind_comm]
    congr 1
    funext out
    let run := fun y => ProbComp.eval (A ((lam, advice), encPaillierInput (D.modulus, out.1, y)))
    simpa only [PMF.bind_map, Function.comp_def, run] using
      congrArg (fun p : PMF ℕ => p.bind run)
      (paillierShift_uniform (N := D.modulus) out.2)

private theorem dcrModulus_lt {t : ℕ} (ht : 3 ≤ t) {D : BalancedModulus.Desc}
    (hD : D ∈ (dcrModulusLaw t).support) : D.modulus < 2 ^ (2 * t) := by
  unfold dcrModulusLaw at hD
  split at hD
  · rename_i h
    have hpq := (Sanity.Assumptions.mem_dcrPairs D).mp (by simpa using hD)
    have hp := (Finset.mem_Ico.mp hpq.1).2
    have hq := (Finset.mem_Ico.mp hpq.2).2
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hp hq
  · have heq : D = defaultDesc := by simpa using hD
    subst D
    refine lt_of_lt_of_le (show defaultDesc.modulus < 2 ^ (2 * 3) by decide) ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem dcrWord_length_le {t : ℕ} (ht : 3 ≤ t) {x : List Bool}
    (hx : x ∈ (dcrReal t).support ∪ (dcrRandom t).support) : x.length ≤ 8 * t + 1 := by
  have hlength (D : BalancedModulus.Desc) (hD : D ∈ (dcrModulusLaw t).support)
      (y : ZMod (D.modulus ^ 2)) : (encDCRInput (D.modulus, y.val)).length ≤ 8 * t + 1 := by
    have hN := dcrModulus_lt ht hD
    have hNsize := Nat.size_le.mpr hN
    have hysize : y.val.size ≤ 4 * t := by
      apply Nat.size_le.mpr
      refine y.val_lt.trans ?_
      rw [show 4 * t = (2 * t) * 2 by omega, pow_mul]
      gcongr
    simpa only [length_encProd, encNat_apply, Nat.size_eq_bits_len] using
      (show 2 * D.modulus.size + 1 + y.val.size ≤ 8 * t + 1 by omega)
  rcases hx with hx | hx
  · obtain ⟨D, hD, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨ρ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact hlength D hD _
  · obtain ⟨D, hD, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨ρ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact hlength D hD _

/-- One advised test realizes both Paillier challenge games at all sizes. -/
theorem exists_paillierReduction
    {Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ)}
    {A : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hSim : IsPPTOn encAdvisedInput (encProd encBits encNat) Sim)
    (hA : IsPPTOn encAdvisedInput encBool A) :
    ∃ D : AdvisedTest, PolyBounded (fun p => (encAdvisedInput p).length) D.time ∧
    ∀ (lam t : ℕ) (simAdvice advice : List Bool),
      let sim := fun N => ProbComp.eval (Sim ((lam, simAdvice), encNat N))
      let adv := fun x => A ((lam, advice), x)
      D.advantage t (encPaillierReductionAdvice (lam, simAdvice, advice)) (dcrReal t) (dcrRandom t) =
        Game.advantage (distinguishingGame (paillierRealWord t sim) adv)
          (distinguishingGame (paillierRandomWord t sim) adv) := by
  obtain ⟨W, hW, hgames⟩ :=
    (paillierReduction_ppt hSim hA).exists_bool_factor (words := encAdvisedInput)
      (toWords := fun p => ((p.1.1, encPaillierReductionAdvice p.1.2), encDCRInput p.2)) fun _ => rfl
  obtain ⟨time, htime, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hW
  refine ⟨⟨W, time, hmachine⟩, htime, fun lam t simAdvice advice => ?_⟩
  obtain ⟨hreal, hrand⟩ := paillierReduction_games Sim A W hgames t lam simAdvice advice
  unfold AdvisedTest.advantage AdvisedTest.atSize
  rw [hreal, hrand]

theorem logb_le_logLam {lam : ℕ} (hl : 0 < lam) :
    Real.logb 2 (lam : ℝ) ≤ (logLam lam : ℝ) := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hl)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.le_add_right lam 2).trans (Nat.le_pow_clog (b := 2) (by norm_num) (lam + 2))

private theorem tendsto_logLam : Tendsto (fun lam => (logLam lam : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_logb_two_nat
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact logb_le_logLam hlam

theorem tendsto_paillier_t (α θ δ' : ℚ) (hθ : 0 < (θ : ℝ)) :
    Tendsto (fun lam => (params α θ δ' lam).t) atTop atTop := by
  have h := (tendsto_rpow_atTop hθ).comp tendsto_logLam
  apply tendsto_atTop.2
  intro t
  filter_upwards [h.eventually_ge_atTop (t : ℝ)] with lam hlam
  rw [Sanity.Width.params_t]
  exact_mod_cast hlam.trans (Nat.le_ceil _)

theorem polynomiallyBounded_paillier_t (α θ δ' : ℚ) (hθ : 0 < (θ : ℝ)) :
    PolynomiallyBounded (fun lam => (params α θ δ' lam).t) := by
  obtain ⟨d, hd⟩ := exists_nat_ge (θ : ℝ)
  have hb : PolynomiallyBounded (fun lam : ℕ => (lam + 2) ^ d) := by fun_prop
  apply hb.mono_of_le
  intro lam
  change (params α θ δ' lam).t ≤ (lam + 2) ^ d
  rw [Sanity.Width.params_t, Nat.ceil_le]
  have hlog : logLam lam ≤ lam + 2 := by
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hvl : (logLam lam : ℝ) ≤ (lam + 2 : ℕ) := by exact_mod_cast hlog
  calc
    (logLam lam : ℝ) ^ (θ : ℝ) ≤ ((lam + 2 : ℕ) : ℝ) ^ (θ : ℝ) :=
      Real.rpow_le_rpow (by positivity) hvl hθ.le
    _ ≤ ((lam + 2 : ℕ) : ℝ) ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ lam + 2 by omega)) hd
    _ = (((lam + 2) ^ d : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

private theorem eventually_mul_logb_le_dcrExponent {εD : ℝ} {α θ δ' : ℚ} (hε : 0 < εD)
    (hθε : 1 < (θ : ℝ) * εD) (M : ℝ) :
    ∀ᶠ lam : ℕ in atTop, M * Real.logb 2 (lam : ℝ) ≤ dcrExponent εD (params α θ δ' lam).t := by
  have hθ := Sanity.Hybrids.theta_pos hε hθε
  have hexp : 0 < (θ : ℝ) * εD - 1 := sub_pos.mpr hθε
  have hpow := (tendsto_rpow_atTop hexp).comp tendsto_logb_two_nat
  filter_upwards [hpow.eventually_ge_atTop M, tendsto_logb_two_nat.eventually_gt_atTop 0,
    (tendsto_paillier_t α θ δ' hθ).eventually_ge_atTop 2, eventually_gt_atTop 0]
    with lam hM hlog ht hlam
  have ht' : (2 : ℝ) ≤ (params α θ δ' lam).t := by exact_mod_cast ht
  have hceil : (logLam lam : ℝ) ^ (θ : ℝ) ≤ (params α θ δ' lam).t := by
    rw [Sanity.Width.params_t]
    exact Nat.le_ceil _
  have hmono := Real.rpow_le_rpow hlog.le (logb_le_logLam hlam) hθ.le
  have hbase : (Real.logb 2 (lam : ℝ)) ^ (θ : ℝ) ≤
      2 * ((params α θ δ' lam).t : ℝ) - 2 := by linarith
  calc
    M * Real.logb 2 (lam : ℝ) ≤
        (Real.logb 2 (lam : ℝ)) ^ ((θ : ℝ) * εD - 1) * Real.logb 2 (lam : ℝ) :=
      mul_le_mul_of_nonneg_right hM hlog.le
    _ = (Real.logb 2 (lam : ℝ)) ^ ((θ : ℝ) * εD) := by
      conv_lhs =>
        arg 2
        rw [← Real.rpow_one (Real.logb 2 (lam : ℝ))]
      rw [← Real.rpow_add hlog]
      congr 1
      ring
    _ = ((Real.logb 2 (lam : ℝ)) ^ (θ : ℝ)) ^ εD := Real.rpow_mul hlog.le _ _
    _ ≤ dcrExponent εD (params α θ δ' lam).t := Real.rpow_le_rpow (by positivity) hbase hε.le

/-- Both advice lengths and the clock are within the DCR budget at all large parameters. -/
theorem eventually_paillier_sizeAtMostOn {εD : ℝ} {α θ δ' : ℚ} (hε : 0 < εD)
    (hθε : 1 < (θ : ℝ) * εD) (D : AdvisedTest)
    (hD : PolyBounded (fun p => (encAdvisedInput p).length) D.time)
    {simAdvice advice : ℕ → List Bool}
    (hsim : PolynomiallyBounded (fun lam => (simAdvice lam).length))
    (hadv : PolynomiallyBounded (fun lam => (advice lam).length)) :
    ∀ᶠ lam : ℕ in atTop,
      let t := (params α θ δ' lam).t
      D.SizeAtMostOn t (encPaillierReductionAdvice (lam, simAdvice lam, advice lam))
        ((dcrReal t).support ∪ (dcrRandom t).support) ((2 : ℝ) ^ dcrExponent εD t) := by
  let t := fun lam => (params α θ δ' lam).t
  let a := fun lam => encPaillierReductionAdvice (lam, simAdvice lam, advice lam)
  let L := fun lam => 12 * t lam + 2 * (a lam).length + 4
  have hθ := Sanity.Hybrids.theta_pos hε hθε
  have ht := polynomiallyBounded_paillier_t α θ δ' hθ
  have ha : PolynomiallyBounded (fun lam => (a lam).length) := by
    simp only [a, encPaillierReductionAdvice, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate]
    fun_prop
  obtain ⟨c, d, htime⟩ := hD.exists_le
  have hL : PolynomiallyBounded L := by
    change PolynomiallyBounded (fun lam => 12 * t lam + 2 * (a lam).length + 4)
    fun_prop
  have hp : PolynomiallyBounded (fun lam => (a lam).length + c * (L lam + 1) ^ d) := by fun_prop
  obtain ⟨k, hk⟩ := hp
  filter_upwards [hk, eventually_pow_le_two_rpow (eventually_mul_logb_le_dcrExponent
    (α := α) (θ := θ) (δ' := δ') hε hθε) k,
    (tendsto_paillier_t α θ δ' hθ).eventually_ge_atTop 3] with lam hlam hbudget ht3
  have hb : (( (a lam).length + c * (L lam + 1) ^ d : ℕ) : ℝ) ≤
      (2 : ℝ) ^ dcrExponent εD (t lam) := by
    exact (by exact_mod_cast (show (a lam).length + c * (L lam + 1) ^ d ≤ lam ^ k from hlam) :
      (((a lam).length + c * (L lam + 1) ^ d : ℕ) : ℝ) ≤ (lam : ℝ) ^ k).trans hbudget
  refine ⟨?_, fun x hx => ?_⟩
  · have h := Nat.le_add_right (a lam).length (c * (L lam + 1) ^ d)
    exact (Nat.cast_le.mpr h).trans hb
  · have hlen : x.length ≤ 8 * t lam + 1 := dcrWord_length_le ht3 hx
    have hinput : (encAdvisedInput ((t lam, a lam), x)).length ≤ L lam := by
      simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
        List.length_replicate, encBits_apply, L]
      omega
    have htime := (htime ((t lam, a lam), x)).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hinput) d))
    exact (by exact_mod_cast htime.trans (Nat.le_add_left _ _) :
      (D.time ((t lam, a lam), x) : ℝ) ≤
        (((a lam).length + c * (L lam + 1) ^ d : ℕ) : ℝ)).trans hb

end LevelledHE.Lib.Reductions

end
