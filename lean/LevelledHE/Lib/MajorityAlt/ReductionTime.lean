module

public import LevelledHE.Lib.MajorityAlt.Advice
import LevelledHE.Lib.AmpSize.ClosedTime
import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Lib.Efficiency.ParameterInput
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Polynomial
open EfficiencyAlt
open AmpSize (supportClock supportClock_le le_supportClock)

private noncomputable def phaseBound (c : ℕ) (q p : Polynomial ℕ) : Polynomial ℕ :=
  C c * (C 6 * X + q + p + C 5)

private theorem phaseBound_le (c : ℕ) (q p : Polynomial ℕ) (v : AdviceInput)
    {t : ℕ} (hw : (encCycleRequest (cycleRequestOf v)).length ≤ q.eval v.1.1)
    (ht : t ≤ p.eval v.1.1) :
    c * ((encAdvisedInput v).length + (encAdviceContext v.1).length + t + 1) ≤
      (phaseBound c q p).eval v.1.1 + 3 * c * v.1.2.length := by
  simp only [phaseBound, eval_mul, eval_add, eval_C, eval_X]
  simp only [encAdvisedInput, encAdvisedInputWith, encAdviceContext, Cslib.Encoding.length_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]
  have hlen : v.2.length ≤ q.eval v.1.1 := by
    simp only [cycleRequestOf, encCycleRequest, Cslib.Encoding.length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply] at hw
    omega
  calc
    _ ≤ c * (6 * v.1.1 + q.eval v.1.1 + p.eval v.1.1 + 5 + 3 * v.1.2.length) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private noncomputable def invokePair (A : AdvisedTest) (p : AdviceInput × AdviceInput × Bool) :
    ProbComp Bool := do
  let answer ← A.run p.1
  let guess ← A.run p.2.1
  pure (if guess = p.2.2 then answer else !answer)

/-- The uniform one-call and two-call machines of Appendix KDM, with a common
overhead polynomial and an absolute charge for copying advice. Their evaluated
laws agree with the capped reductions on the cycle supports. -/
theorem kdm_reduction_time (hs : Statements.lem_samplers) (hp : Statements.lem_paillier)
    (ha : Statements.lem_admissible) :
    ∃ adviceCost : ℕ,
      ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
        ∃ π₄ : Polynomial ℕ, ∀ A : AdvisedTest, ∃ B B' : AdvisedTest,
          ∀ lam, SetupTests α θ δ' lam → ∀ (a : List Bool) (S : ℝ),
            let P := params α θ δ' lam
            let π := P.toTransitionParams
            let t := P.t
            A.SizeAtMostOn lam a {w | w.length = 4 * t * (4 * t + 2)} S →
            let inputs := (keyCycleGame α θ δ' lam false).support ∪
              (keyCycleGame α θ δ' lam true).support
            let overhead : ℝ := ((π₄.eval lam : ℕ) : ℝ) + (adviceCost * a.length : ℕ)
            B.SizeAtMostOn lam a inputs (S + overhead) ∧
            B'.SizeAtMostOn lam a inputs (2 * S + overhead) ∧
            ∀ w ∈ inputs,
              (B.atSize lam a w).eval =
                (Lib.KDM.linearTest (π := π) (A.atSize lam a) (Lib.KDM.readCycleInput π w)).eval ∧
              (B'.atSize lam a w).eval =
                (Lib.KDM.quadraticTest (π := π) (A.atSize lam a) (Lib.KDM.readCycleInput π w)).eval := by
  let em := encProd encAdvisedInput (encProd encAdvisedInput encBool)
  have hid : ComputableInDegree id encAdvisedInput encAdvisedInput 1 1 :=
    ComputableInDegree.of_eq (fun _ => rfl)
  obtain ⟨c₁, hprep₁⟩ := exists_prepareWithAdvice_time (em := encBits) (eo := encAdvisedInput) hid
  obtain ⟨c₂, hprep₂⟩ := exists_prepareWithAdvice_time decorateQuadratic_linear
  obtain ⟨c, hpair⟩ := exists_exact_quadratic_call
  let d₁ := 2 * (3 * c₁)
  let d₂ := (2 + c) * (3 * c₂)
  refine ⟨d₁ + d₂, ?_⟩
  intro εD δ εL α θ δ' htemplate
  let L : LevelledSetup := ⟨α, θ, δ', fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
  have hθ : 0 ≤ L.theta := zero_le_one.trans htemplate.one_le_theta
  have htable := Efficiency.paramTable_at_lambda L
    (paramTable_polyTime L hθ (hθ.trans htemplate.theta_le_alpha) htemplate.delta'_pos.le)
  obtain ⟨q, hlen⟩ := cycleRequest_length_le hs hp ha L htable
  obtain ⟨p₁, p₂, hcycle₁, hcycle₂⟩ := cycleInputs_tidy hs hp ha L htable htemplate
  obtain ⟨t₁, hdraw₁, htime₁⟩ := hcycle₁
  obtain ⟨t₂, hdraw₂, htime₂⟩ := hcycle₂
  let pLinear := C 2 * phaseBound c₁ q p₁ + C 4
  let pQuadratic := C (2 + c) * phaseBound c₂ q p₂ + C (4 + c)
  refine ⟨pLinear + pQuadratic, ?_⟩
  intro A
  let first₁ := prepareWithAdvice (β := List Bool) id (cycleLinearInput L)
  let first₂ := prepareWithAdvice decorateQuadratic (cycleQuadraticInputs L)
  let prep₁ (v : AdviceInput) := c₁ * ((encAdvisedInput v).length + (encAdviceContext v.1).length +
    t₁ (cycleRequestOf v) + 1)
  let prep₂ (v : AdviceInput) := c₂ * ((encAdvisedInput v).length + (encAdviceContext v.1).length +
    t₂ (cycleRequestOf v) + 1)
  have hfirst₁ : ComputesInTimeOn encAdvisedInput encAdvisedInput prep₁ first₁ := hprep₁ hdraw₁
  have hfirst₂ : ComputesInTimeOn encAdvisedInput em prep₂ first₂ := hprep₂ hdraw₂
  let timePair (r : AdviceInput × AdviceInput × Bool) :=
    A.time r.1 + A.time r.2.1 + c * ((em r).length + 1)
  have htest₂ : ComputesInTimeOn em encBool timePair (invokePair A) := hpair A.realized
  let clock₁ (v : AdviceInput) := supportClock (first₁ v) A.time
  let clock₂ (v : AdviceInput) := supportClock (first₂ v) timePair
  have hb₁ := bind_with_output_bound hfirst₁ A.realized
    (width := prep₁) (t₂' := clock₁) (fun v _ hr => hfirst₁.length_le v hr)
    (fun _ _ hr => le_supportClock hr)
  have hb₂ := bind_with_output_bound hfirst₂ htest₂
    (width := prep₂) (t₂' := clock₂) (fun v _ hr => hfirst₂.length_le v hr)
    (fun _ _ hr => le_supportClock hr)
  let B : AdvisedTest := ⟨_, _, hb₁⟩
  let B' : AdvisedTest := ⟨_, _, hb₂⟩
  refine ⟨B, B', ?_⟩
  intro lam ht a S
  dsimp only
  intro hA
  let m := ⌊S⌋₊
  have hS : 0 ≤ S := (Nat.cast_nonneg a.length).trans hA.1
  have hmS : (m : ℝ) ≤ S := Nat.floor_le hS
  have hA' (w : List Bool) (hw : w.length = 4 * (L.prm lam).t * (4 * (L.prm lam).t + 2)) :
      A.time ((lam, a), w) ≤ m := Nat.le_floor (hA.2 w hw)
  have hpv (w : List Bool) (hw : CycleRequestSupported L (lam, w)) :
      prep₁ ((lam, a), w) ≤ (phaseBound c₁ q p₁).eval lam + 3 * c₁ * a.length ∧
        prep₂ ((lam, a), w) ≤ (phaseBound c₂ q p₂).eval lam + 3 * c₂ * a.length :=
    ⟨phaseBound_le c₁ q p₁ ((lam, a), w) (hlen _ hw) (htime₁ () _ hw),
      phaseBound_le c₂ q p₂ ((lam, a), w) (hlen _ hw) (htime₂ () _ hw)⟩
  have hclock₁ (w : List Bool) : clock₁ ((lam, a), w) ≤ m := by
    apply supportClock_le
    intro r hr
    simp only [first₁, prepareWithAdvice, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact hA' x (cycleLinearInput_length L (lam, w) hx)
  have hclock₂ (w : List Bool) :
      clock₂ ((lam, a), w) ≤ 2 * m + c * (prep₂ ((lam, a), w) + 1) := by
    apply supportClock_le
    intro r hr
    have hwidth := hfirst₂.length_le ((lam, a), w) hr
    simp only [first₂, prepareWithAdvice, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨hx₁, hx₂⟩ := cycleQuadraticInputs_length L (lam, w) hx
    have ha₁ := hA' x.1 hx₁
    have ha₂ := hA' x.2.1 hx₂
    have hmul := Nat.mul_le_mul_left c (Nat.add_le_add_right hwidth 1)
    dsimp only [timePair, decorateQuadratic] at *
    omega
  have hsize₁ (w : List Bool) (hw : CycleRequestSupported L (lam, w)) :
      B.time ((lam, a), w) ≤ m + pLinear.eval lam + d₁ * a.length := by
    have hpre := Nat.mul_le_mul_left 2 (hpv w hw).1
    have ht := hclock₁ w
    dsimp only [B]
    simp only [pLinear, eval_add, eval_mul, eval_C]
    simp only [Nat.mul_add, Nat.mul_assoc] at hpre
    change prep₁ ((lam, a), w) + (prep₁ ((lam, a), w) + 4 + clock₁ ((lam, a), w)) ≤ _
    dsimp only [d₁]
    simp only [Nat.mul_assoc]
    omega
  have hsize₂ (w : List Bool) (hw : CycleRequestSupported L (lam, w)) :
      B'.time ((lam, a), w) ≤ 2 * m + pQuadratic.eval lam + d₂ * a.length := by
    let W := prep₂ ((lam, a), w)
    have hpre := Nat.mul_le_mul_left (2 + c) (hpv w hw).2
    have hcall := hclock₂ w
    change clock₂ ((lam, a), w) ≤ 2 * m + c * (W + 1) at hcall
    change (2 + c) * W ≤ _ at hpre
    change W + (W + 4 + clock₂ ((lam, a), w)) ≤ _
    simp only [pQuadratic, eval_add, eval_mul, eval_C]
    calc
      _ ≤ W + (W + 4 + (2 * m + c * (W + 1))) := by omega
      _ = 2 * m + ((2 + c) * W + (4 + c)) := by ring
      _ ≤ _ := by
        simp only [Nat.mul_add, Nat.mul_assoc] at hpre
        dsimp only [d₂]
        simp only [Nat.mul_assoc]
        omega
  have hnonneg : (0 : ℝ) ≤ ((pLinear + pQuadratic).eval lam : ℕ) + ((d₁ + d₂) * a.length : ℕ) :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨⟨by linarith only [hA.1, hnonneg], ?_⟩,
    ⟨by linarith only [hA.1, hS, hnonneg], ?_⟩, ?_⟩
  · intro w hw
    have hlo := hsize₁ w ⟨ht, hw⟩
    have hb : B.time ((lam, a), w) ≤ m + (pLinear + pQuadratic).eval lam + (d₁ + d₂) * a.length := by
      simp only [eval_add, Nat.add_mul]
      omega
    have hb' : (B.time ((lam, a), w) : ℝ) ≤
        (m : ℝ) + ((pLinear + pQuadratic).eval lam : ℕ) + ((d₁ + d₂) * a.length : ℕ) := by
      exact_mod_cast hb
    linarith only [hb', hmS]
  · intro w hw
    have hlo := hsize₂ w ⟨ht, hw⟩
    have hb : B'.time ((lam, a), w) ≤ 2 * m + (pLinear + pQuadratic).eval lam +
        (d₁ + d₂) * a.length := by
      simp only [eval_add, Nat.add_mul]
      omega
    have hb' : (B'.time ((lam, a), w) : ℝ) ≤
        2 * (m : ℝ) + ((pLinear + pQuadratic).eval lam : ℕ) + ((d₁ + d₂) * a.length : ℕ) := by
      exact_mod_cast hb
    linarith only [hb', hmS]
  · intro w _
    have hlaw := cycleInputs_eq L (lam, w) ht
    constructor
    · change ((first₁ ((lam, a), w)) >>= A.run).eval = _
      simp only [first₁, prepareWithAdvice, cycleRequestOf, hlaw.1, KDM.linearTest, AdvisedTest.atSize,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, id_eq]
      rfl
    · change ((first₂ ((lam, a), w)) >>= invokePair A).eval = _
      simp only [first₂, prepareWithAdvice, cycleRequestOf, hlaw.2, KDM.quadraticTest, AdvisedTest.atSize,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, decorateQuadratic,
        invokePair]
      rfl

end LevelledHE.Lib.MajorityAlt

end
