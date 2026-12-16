module

public import LevelledHE.Lib.EfficiencyAlt.P1ParamFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! The deterministic parameter table and its twelve setup-test fields are certified using
exact integer arithmetic. Adapted from the first-version `ParametersTests` and `Parameters`
modules for the revised CRT threshold, per-field data and dictionary. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private theorem nat_ratio_lt_one_div (x y z : ℕ) (hy : 0 < y) (hz : 0 < z) :
    ((x : ℝ) / y < 1 / (z : ℝ)) ↔ x * z < y := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr hz), one_mul, ← Nat.cast_mul,
    Nat.cast_lt]

theorem binary_param_Nstar (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => Nstar (S.prm (paramSize v)).t) encUnary encNat :=
  binary_two_pow.comp (unary_sub' (unary_mul' (const 2) (unary_param_t S hθ)) (const 2))

private theorem tau_lt_eighth_iff (S : LevelledSetup) (hδ : 0 ≤ S.delta') (v r : ℕ) :
    (S.prm (paramSize v)).tau r < 1 / 8 ↔ Int.log 2 ((S.prm (paramSize v)).tau r) < -3 := by
  rw [param_tau_eq_zpow_fieldNoiseLog S hδ]
  have he := Int.log_zpow (R := ℝ) (by decide : 1 < (2 : ℕ))
    (fieldNoiseLog S.delta' r ((S.prm (paramSize v)).n r))
  rw [show ((1 : ℝ) / 8) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)]
  simpa only [Nat.cast_ofNat] using (congrArg (fun x : ℤ => x < -3) he).symm.to_iff

private theorem param_Kstar_div_iff (S : LevelledSetup) (v : ℕ) :
    ((S.prm (paramSize v)).Kstar : ℝ) / (Nstar (S.prm (paramSize v)).t : ℝ) ^ 2 < 1 / 8 ↔
      (S.prm (paramSize v)).Kstar * 8 < Nstar (S.prm (paramSize v)).t ^ 2 := by
  rw [← Nat.cast_pow]
  exact nat_ratio_lt_one_div _ _ _ (by unfold Nstar; positivity) (by decide)

private theorem param_sampler_caps_iff (S : LevelledSetup) (v : ℕ) :
    (3 * (S.prm (paramSize v)).H * (S.prm (paramSize v)).Kstar *
      numVars (S.tp (paramSize v)) : ℝ) / 2 ^ (S.prm (paramSize v)).t ^ 2 < 1 / 4096 ↔
      3 * (S.prm (paramSize v)).H * (S.prm (paramSize v)).Kstar *
        numVars (S.tp (paramSize v)) * 4096 < 2 ^ (S.prm (paramSize v)).t ^ 2 := by
  have hn := nat_ratio_lt_one_div
    (3 * (S.prm (paramSize v)).H * (S.prm (paramSize v)).Kstar * numVars (S.tp (paramSize v)))
    (2 ^ (S.prm (paramSize v)).t ^ 2) 4096 (by positivity) (by decide)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn

private noncomputable def checkT (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (64 ≤ p.t)

private noncomputable def checkKstar (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.Kstar < 2 ^ (p.t - 1))

private noncomputable def checkPprod (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (TransitionParams.crtProductBound p.t p.Kstar < p.Plist.prod)

private noncomputable def checkRprod (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.T < p.Rlist.prod)

private noncomputable def checkRcard (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.Rlist.length < p.nstar)

private noncomputable def checkDimensions (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  p.Rlist.all (fun r => decide (4 * p.t ≤ 2 * p.n r + 1))

private noncomputable def checkRates (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  p.Rlist.all (fun r => decide (Int.log 2 (p.tau r) < -3))

private noncomputable def checkDictionaryBudget (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.dictionaryLogBound ≤ max 1 v)

private noncomputable def checkKstarDiv (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.Kstar * 8 < Nstar p.t ^ 2)

private noncomputable def checkKstarNstar (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (p.Kstar < Nstar p.t)

private noncomputable def checkPrecision (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide ((p.Gamma + 1) * Nat.clog 2 (B0 (S.tp (paramSize v)) + 1) +
    Nat.clog 2 (numMonomials (S.tp (paramSize v)) + p.Kstar ^ 2 + 2) + 6 ≤ 2 * p.t - 2)

private noncomputable def checkSamplerCaps (S : LevelledSetup) (v : ℕ) : Bool :=
  let p := S.prm (paramSize v)
  decide (3 * p.H * p.Kstar * numVars (S.tp (paramSize v)) * 4096 < 2 ^ p.t ^ 2)

private noncomputable def paramChecks (S : LevelledSetup) (v : ℕ) : Bool :=
    checkT S v &&
    checkKstar S v &&
    checkPprod S v &&
    checkRprod S v &&
    checkRcard S v &&
    checkDimensions S v &&
    checkRates S v &&
    checkDictionaryBudget S v &&
    checkKstarDiv S v &&
    checkKstarNstar S v &&
    checkPrecision S v &&
    checkSamplerCaps S v

open Classical in
private theorem decide_tests_eq_paramChecks (S : LevelledSetup) (hδ : 0 ≤ S.delta') (v : ℕ) :
    decide (S.Tests (paramSize v)) = paramChecks S v := by
  apply Bool.eq_iff_iff.mpr
  simp only [paramChecks, checkT, checkKstar, checkPprod, checkRprod, checkRcard, checkDimensions,
    checkRates, checkDictionaryBudget, checkKstarDiv, checkKstarNstar, checkPrecision, checkSamplerCaps,
    Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.all_eq_true,
    ← logLam_paramSize, ← tau_lt_eighth_iff S hδ, ← param_Kstar_div_iff S, ← param_sampler_caps_iff S]
  change SetupTests S.alpha S.theta S.delta' (paramSize v) ↔ _
  constructor
  · intro h
    exact ⟨h.t_ge, h.Kstar_lt, h.P_prod, h.R_prod, h.R_card, h.four_t_le, h.tau_lt,
      h.dictionary_budget, h.Kstar_div, h.Kstar_lt_Nstar, h.precision, h.sampler_caps⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem toBinary {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime f encUnary encNat := unary_to_binary.comp hf

private theorem unary_input_list_length {f : ℕ → List ℕ}
    (hf : ComputableInPolyTime f encUnary (encList encUnary)) :
    ComputableInPolyTime (fun v => (f v).length) encUnary encUnary :=
  (length_list encUnary).comp hf

private theorem binary_input_list_prod {f : ℕ → List ℕ}
    (hf : ComputableInPolyTime f encUnary (encList encNat)) :
    ComputableInPolyTime (fun v => (f v).prod) encUnary encNat := binary_prod.comp hf

private theorem unary_input_pow {f : ℕ → ℕ} (k : ℕ) (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun v => f v ^ k) encUnary encUnary := (unary_pow k).comp hf

private theorem binary_input_two_pow {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun v => 2 ^ f v) encUnary encNat := binary_two_pow.comp hf

private theorem unary_input_clog {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun v => Nat.clog 2 (f v)) encUnary encUnary :=
  (unary_clog_const 2).comp hf

private theorem binary_input_clog {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encNat) :
    ComputableInPolyTime (fun v => Nat.clog 2 (f v)) encUnary encUnary :=
  binary_clog_two.comp hf

private theorem paramChecks_polyTime (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (paramChecks S) encUnary encBool := by
  have ht := unary_param_t S hθ
  have htSq := unary_input_pow 2 ht
  have hK := unary_param_Kstar S hθ
  have hKb := toBinary hK
  have hPlist := binary_param_Plist S hθ
  have hRlist := unary_param_Rlist S hθ
  have hRlen := unary_input_list_length hRlist
  have hN := binary_param_Nstar S hθ
  have hV := unary_param_V S hθ hα
  have h1 := unary_le' (const 64) ht
  have h2 := binary_lt' hKb (binary_input_two_pow (unary_sub' ht (const 1)))
  have hwidth := unary_mul' (const 4) ht
  have hcrt := unary_mul' hwidth (unary_add' hwidth (unary_input_clog (unary_add' hK (const 1))))
  have h3 := binary_lt' (binary_input_two_pow hcrt) (binary_input_list_prod hPlist)
  have h4 := binary_lt' (toBinary (unary_param_T S hθ))
    (binary_input_list_prod (binary_param_Rlist S hθ))
  have h5 := unary_lt' hRlen (unary_param_nstar S hα)
  have hleft := (unary_mul' (const 4) ht).comp (fst encUnary encUnary)
  have hright := unary_add' (unary_mul' (const 2) (unary_param_n S hθ hα)) (const 1)
  have h6 := allWith (unary_le' hleft hright) id' hRlist
  have h7 := allWith (intBin_lt' (binary_param_tauLog S hθ hα hδ) (const (-3))) id' hRlist
  have hv := unary_max' (const 1) id'
  have h8 := unary_le' (unary_param_dictionaryLogBound S hθ hα hδ) hv
  have h9 := binary_lt' (binary_mul' hKb (const 8)) (binary_pow' hN (const 2))
  have h10 := binary_lt' hKb hN
  have hcoeff := unary_mul' (unary_add' (unary_param_Gamma S hθ) (const 1))
    (unary_input_clog (unary_add' (unary_param_B0 S hθ) (const 1)))
  have hlogJ := binary_input_clog (binary_add'
    (binary_add' (binary_param_J S hθ hα hδ) (binary_pow' hKb (const 2))) (const 2))
  have h11 := unary_le' (unary_add' (unary_add' hcoeff hlogJ) (const 6))
    (unary_sub' (unary_mul' (const 2) ht) (const 2))
  have hcap := unary_mul' (unary_mul' (unary_mul' (const 3) (unary_param_H S hθ)) hK) hV
  have h12 := binary_lt' (toBinary (unary_mul' hcap (const 4096)))
    (binary_input_two_pow htSq)
  have hc1 : ComputableInPolyTime (fun v => checkT S v) encUnary encBool := by
    simpa only [checkT, Function.comp_def] using h1
  have hc2 : ComputableInPolyTime (fun v => checkKstar S v) encUnary encBool := by
    simpa only [checkKstar, Function.comp_def] using h2
  have hc3 : ComputableInPolyTime (fun v => checkPprod S v) encUnary encBool := by
    refine h3.of_enc_eq fun v => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff]
    unfold checkPprod TransitionParams.crtProductBound
    exact decide_eq_true_iff
  have hc4 : ComputableInPolyTime (fun v => checkRprod S v) encUnary encBool := by
    exact h4
  have hc5 : ComputableInPolyTime (fun v => checkRcard S v) encUnary encBool := by
    exact h5
  have hc6 : ComputableInPolyTime (fun v => checkDimensions S v) encUnary encBool := by
    simpa only [checkDimensions, Function.comp_def] using h6
  have hc7 : ComputableInPolyTime (fun v => checkRates S v) encUnary encBool := by
    simpa only [checkRates, Function.comp_def] using h7
  have hc8 : ComputableInPolyTime (fun v => checkDictionaryBudget S v) encUnary encBool := by
    exact h8
  have hc9 : ComputableInPolyTime (fun v => checkKstarDiv S v) encUnary encBool := by
    simpa only [checkKstarDiv, Function.comp_def] using h9
  have hc10 : ComputableInPolyTime (fun v => checkKstarNstar S v) encUnary encBool := by
    simpa only [checkKstarNstar, Function.comp_def] using h10
  have hc11 : ComputableInPolyTime (fun v => checkPrecision S v) encUnary encBool := by
    simpa only [checkPrecision, Function.comp_def] using h11
  have hc12 : ComputableInPolyTime (fun v => checkSamplerCaps S v) encUnary encBool := by
    exact h12
  change ComputableInPolyTime (fun v => paramChecks S v) encUnary encBool
  unfold paramChecks
  have hFirstTwo := bool_and' hc1 hc2
  have hThroughFive := bool_and' (bool_and' (bool_and' hFirstTwo hc3) hc4) hc5
  have hThroughEight := bool_and' (bool_and' (bool_and' hThroughFive hc6) hc7) hc8
  exact bool_and' (bool_and' (bool_and' (bool_and' hThroughEight hc9) hc10) hc11) hc12

open Classical in
/-- The twelve fields of `SetupTests` are computed by one deterministic polynomial-time machine. -/
theorem param_tests_polyTime (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun v => decide (S.Tests (paramSize v))) encUnary encBool :=
  (paramChecks_polyTime S hθ hα hδ).of_enc_eq fun v =>
    congrArg encBool (decide_tests_eq_paramChecks S hδ v)

private theorem binary_of_unary {I : Type} {enc : I ↪ List Bool} {f : I → ℕ}
    (h : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
  unary_to_binary.comp h

private theorem binary_param_list_map {rs : ℕ → List ℕ} {f : ℕ → ℕ → ℕ}
    (hr : ComputableInPolyTime rs encUnary (encList encUnary))
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2) (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun v => (rs v).map (f v)) encUnary (encList encNat) :=
  reencodeList (mapWithInput (f := f) hr hf) unary_to_binary

/-- Every parameter-table field is assembled by one polynomial-time machine. The input is the
canonical unary logarithm, and the result is the encoded frozen `LevelledSetup.paramTable`. -/
theorem paramTable_polyTime (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun v => S.paramTable (paramSize v)) encUnary encParamTable := by
  have hR := unary_param_Rlist S hθ
  have hn := binary_param_list_map (f := fun v r => (S.prm (paramSize v)).n r) hR (unary_param_n S hθ hα)
  have hd := binary_param_list_map (f := fun v r => (S.prm (paramSize v)).d r) hR (unary_param_d S hθ hα)
  have hW := binary_param_list_map (f := fun v r => (S.prm (paramSize v)).W r) hR (unary_param_W S hθ hα hδ)
  have hw := binary_param_list_map (f := fun v r => (S.prm (paramSize v)).w r) hR (unary_param_w S hθ hα hδ)
  have hg := binary_param_list_map (f := fun v r => (S.tp (paramSize v)).g r) hR (unary_param_g S hθ hα hδ)
  have hlog := mapWithInput (f := fun v r => Int.log 2 ((S.prm (paramSize v)).tau r))
    hR (binary_param_tauLog S hθ hα hδ)
  unfold LevelledSetup.paramTable
  exact encParamTable_mk_polyTime
    (param_tests_polyTime S hθ hα hδ)
    (binary_of_unary (unary_param_t S hθ))
    (binary_param_Nstar S hθ)
    (binary_of_unary (unary_param_Kstar S hθ))
    (binary_of_unary (unary_param_y S hθ))
    (binary_param_Plist S hθ)
    (binary_of_unary (unary_param_K S hθ))
    (binary_param_Q S hθ)
    (binary_of_unary (unary_param_T S hθ))
    (binary_of_unary (unary_param_y' S hθ))
    (binary_param_Rlist S hθ)
    (binary_of_unary (unary_param_nstar S hα))
    hn hd
    hlog
    hw
    (binary_of_unary (unary_param_V S hθ hα))
    (binary_of_unary (unary_param_a S hθ))
    (binary_of_unary (unary_param_Lambda S hθ))
    (binary_of_unary (unary_param_Gamma S hθ))
    (binary_of_unary (unary_param_H S hθ))
    (binary_of_unary (unary_param_B0 S hθ))
    (binary_of_unary (unary_param_Xi S hθ))
    hW
    hg
    (binary_param_J S hθ hα hδ)
    (binary_of_unary (unary_param_nu S))

end LevelledHE.Lib.EfficiencyAlt

end
