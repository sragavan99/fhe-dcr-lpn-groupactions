module

public import LevelledHE.Lib.EfficiencyAlt.ParametersPrimes
public import LevelledHE.Lib.EfficiencyAlt.P1ParamRounding
import LevelledHE.Proofs.lem_dictionary_count
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Polynomial-time certificates for the revised numeric fields of the parameter table. The shared
scalar and list certificates are adapted from the first-version `ParametersFields` module. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable (S : LevelledSetup)

theorem param_tau_eq_zpow_fieldNoiseLog (hδ : 0 ≤ S.delta') (v r : ℕ) :
    (S.prm (paramSize v)).tau r =
      (2 : ℝ) ^ fieldNoiseLog S.delta' r ((S.prm (paramSize v)).n r) := by
  have hn := Sanity.Params.n_pos S.alpha S.theta S.delta' (paramSize v) r
  rw [LevelledSetup.prm, Sanity.Params.tau_eq, fieldNoiseLog_eq _ hδ _ _ hn]

theorem binary_param_tauLog (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun p : ℕ × ℕ => Int.log 2 ((S.prm (paramSize p.1)).tau p.2))
      (encProd encUnary encUnary) encIntBin := by
  have ht := (unary_fieldNoiseLog S.delta').comp ((snd encUnary encUnary).prod (unary_param_n S hθ hα))
  refine ht.of_enc_eq fun p => congrArg encIntBin ?_
  rw [param_tau_eq_zpow_fieldNoiseLog S hδ]
  exact Int.log_zpow (R := ℝ) (by decide) _

theorem unary_param_w (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun p : ℕ × ℕ => (S.prm (paramSize p.1)).w p.2)
      (encProd encUnary encUnary) encUnary := by
  have hw := (unary_fieldNoiseWeight S.delta').comp ((snd encUnary encUnary).prod (unary_param_n S hθ hα))
  refine hw.of_enc_eq fun p => congrArg encUnary ?_
  change (S.prm (paramSize p.1)).w p.2 =
    fieldNoiseWeight S.delta' p.2 ((S.prm (paramSize p.1)).n p.2)
  rw [fieldNoiseWeight_eq, ← param_tau_eq_zpow_fieldNoiseLog S hδ]
  simpa only [LevelledSetup.prm, SchemeParams.d, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using Sanity.Params.w_eq S.alpha S.theta S.delta' (paramSize p.1) p.2

theorem unary_param_a (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => Nat.clog 2 (64 * ((S.prm (paramSize v)).t + 1)))
      encUnary encUnary :=
  (unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' (unary_param_t S hθ) (const 1)))

theorem unary_param_Lambda (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => paramΛ (S.prm (paramSize v)).t) encUnary encUnary :=
  unary_add' (unary_mul' (const 16) ((unary_pow 2).comp (unary_param_t S hθ))) (const 1)

theorem unary_param_Gamma (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Gamma) encUnary encUnary :=
  unary_add' (unary_mul' (const 9) ((unary_pow 3).comp (unary_param_a S hθ))) (const 1)

theorem unary_param_H (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).H) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const 1201) (unary_param_t S hθ))
    ((unary_pow 3).comp (unary_param_Lambda S hθ))) (unary_param_Gamma S hθ)

private theorem unary_Xi_of_fields {H K : ℕ → ℕ} {rs : ℕ → List ℕ}
    (hH : ComputableInPolyTime H encUnary encUnary) (hK : ComputableInPolyTime K encUnary encUnary)
    (hR : ComputableInPolyTime rs encUnary (encList encUnary)) :
    ComputableInPolyTime (fun v => 2 ^ 14 * H v * K v * (rs v).length) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const (2 ^ 14)) hH) hK) ((length_list encUnary).comp hR)

theorem unary_param_Xi (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Xi) encUnary encUnary := by
  have h := unary_Xi_of_fields (unary_param_H S hθ) (unary_param_Kstar S hθ) (unary_param_Rlist S hθ)
  exact h.of_enc_eq fun v => congrArg encUnary
    (Sanity.Params.Xi_eq S.alpha S.theta S.delta' (paramSize v))

theorem unary_param_W (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun p : ℕ × ℕ => (S.prm (paramSize p.1)).W p.2)
      (encProd encUnary encUnary) encUnary := by
  have hv := fst encUnary encUnary
  have hr := snd encUnary encUnary
  have hlog := (unary_clog_const 2).comp ((unary_param_Xi S hθ).comp hv)
  have hfactor := unary_mul' (unary_mul' (const 7) (unary_param_w S hθ hα hδ)) hlog
  have h := unary_add' (unary_div' (unary_sub' hr (const 1)) (const 2))
    (unary_mul' hr (unary_ceil_sqrt_div_twenty.comp hfactor))
  refine h.of_enc_eq fun p => congrArg encUnary ?_
  simp only [Function.comp_apply]
  let a := S.prm (paramSize p.1)
  change a.W p.2 = (p.2 - 1) / 2 + p.2 *
    ⌈Real.sqrt (((7 * a.w p.2 * Nat.clog 2 a.Xi : ℕ) : ℝ) / 20)⌉₊
  rw [show a.W p.2 = (p.2 - 1) / 2 +
      p.2 * ⌈Real.sqrt ((7 : ℝ) / 20 * a.w p.2 * Nat.clog 2 a.Xi)⌉₊ from
    Sanity.Params.W_eq S.alpha S.theta S.delta' _ _]
  have harg (w l : ℕ) :
      (7 : ℝ) / 20 * w * l = ((7 * w * l : ℕ) : ℝ) / 20 := by
    push_cast
    ring
  rw [harg]

theorem unary_param_g (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun p : ℕ × ℕ => (S.tp (paramSize p.1)).g p.2)
      (encProd encUnary encUnary) encUnary :=
  unary_min' (unary_mul' (const 4) (unary_param_W S hθ hα hδ))
    (unary_min' (unary_param_w S hθ hα hδ) (unary_param_d S hθ hα))

private theorem unary_sum_map {rs : ℕ → List ℕ} {f : ℕ → ℕ → ℕ}
    (hr : ComputableInPolyTime rs encUnary (encList encUnary))
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun v => ((rs v).map (f v)).sum) encUnary encUnary :=
  unary_sum.comp (mapWithInput (f := f) hr hf)

theorem unary_param_B0 (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => B0 (S.tp (paramSize v))) encUnary encUnary :=
  unary_mul' (const 16) (unary_add' (unary_param_Kstar S hθ) (const 4))

theorem unary_param_K (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.tp (paramSize v)).K) encUnary encUnary := by
  refine ((length_list encUnary).comp (unary_param_Plist S hθ)).of_enc_eq fun v => congrArg encUnary ?_
  exact List.toFinset_card_of_nodup
    ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' (paramSize v)).1.imp ne_of_lt)

theorem binary_param_Q (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.tp (paramSize v)).Q) encUnary encNat := by
  refine (binary_prod.comp (binary_param_Plist S hθ)).of_enc_eq fun v => congrArg encNat ?_
  simp only [LevelledSetup.tp, LevelledSetup.prm, SchemeParams.toTransitionParams, TransitionParams.Q,
    Function.comp_def]
  rw [List.prod_toFinset _ ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' (paramSize v)).1.imp
    ne_of_lt), List.map_id']

private theorem param_V_eq_sum (v : ℕ) :
    numVars (S.tp (paramSize v)) = ((S.prm (paramSize v)).Rlist.map fun r =>
      (S.prm (paramSize v)).d r * (r - 1)).sum := by
  rw [Sanity.Params.numVars_eq]
  have hr := ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' (paramSize v)).2.imp ne_of_lt)
  exact List.sum_toFinset (fun r => (S.prm (paramSize v)).d r * (r - 1)) hr

theorem unary_param_V (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) :
    ComputableInPolyTime (fun v => numVars (S.tp (paramSize v))) encUnary encUnary := by
  have hterm := unary_mul' (unary_param_d S hθ hα) (unary_sub' (snd encUnary encUnary) (const 1))
  have h := unary_sum_map (f := fun v r => (S.prm (paramSize v)).d r * (r - 1))
    (unary_param_Rlist S hθ) hterm
  exact h.of_enc_eq fun v => congrArg encUnary (param_V_eq_sum S v)

private theorem sum_range_eq_list_sum (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum := by
  rw [← List.toFinset_range]
  exact List.sum_toFinset f List.nodup_range

private theorem binary_param_fieldCount (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun p : ℕ × ℕ =>
      ((List.range ((S.tp (paramSize p.1)).g p.2 + 1)).map fun j =>
        ((S.prm (paramSize p.1)).d p.2).choose j * (p.2 - 1) ^ j).sum)
      (encProd encUnary encUnary) encNat := by
  have hp := fst (encProd encUnary encUnary) encUnary
  have hj := snd (encProd encUnary encUnary) encUnary
  have hbound := unary_add' (unary_param_g S hθ hα hδ) (const 1)
  have hd := (unary_param_d S hθ hα).comp hp
  have hr := (snd encUnary encUnary).comp hp
  have hpow := binary_pow' (unary_to_binary.comp (unary_sub' hr (const 1))) hj
  have hterm : ComputableInPolyTime (fun a : (ℕ × ℕ) × ℕ =>
      ((S.prm (paramSize a.1.1)).d a.1.2).choose a.2 * (a.1.2 - 1) ^ a.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat := by
    simpa only [Function.comp_apply] using binary_mul' (binary_choose' hd hj) hpow
  have hindex : ComputableInPolyTime (fun p : ℕ × ℕ => List.range ((S.tp (paramSize p.1)).g p.2 + 1))
      (encProd encUnary encUnary) (encList encUnary) := range.comp hbound
  have hterms := mapWithInput
    (f := fun (p : ℕ × ℕ) j => ((S.prm (paramSize p.1)).d p.2).choose j * (p.2 - 1) ^ j)
    hindex hterm
  exact binary_sum.comp hterms

theorem binary_param_J (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun v => numMonomials (S.tp (paramSize v))) encUnary encNat := by
  have h := binary_prod.comp (mapWithInput
    (f := fun v r => ((List.range ((S.tp (paramSize v)).g r + 1)).map fun j =>
      ((S.prm (paramSize v)).d r).choose j * (r - 1) ^ j).sum)
    (unary_param_Rlist S hθ) (binary_param_fieldCount S hθ hα hδ))
  refine h.of_enc_eq fun v => congrArg encNat ?_
  rw [lem_dictionary_count]
  let f (r : ℕ) := ∑ j ∈ Finset.range ((S.tp (paramSize v)).g r + 1),
    ((S.prm (paramSize v)).d r).choose j * (r - 1) ^ j
  change ∏ r ∈ (S.prm (paramSize v)).Rlist.toFinset, f r = _
  have hn : (S.prm (paramSize v)).Rlist.Nodup :=
    ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' (paramSize v)).2.imp ne_of_lt)
  rw [List.prod_toFinset f hn]
  unfold f
  simp only [sum_range_eq_list_sum, Function.comp_apply]

theorem unary_param_dictionaryLogBound (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).dictionaryLogBound) encUnary encUnary := by
  have hr := snd encUnary encUnary
  have hd := unary_param_d S hθ hα
  have hg := unary_param_g S hθ hα hδ
  have hnum := unary_mul' (unary_mul' (const 3) hd) (unary_sub' hr (const 1))
  have hlog := (unary_clog_const 2).comp (p1_unary_ceilDiv.comp (hnum.prod hg))
  have h := unary_sum_map (f := fun v r => (S.prm (paramSize v)).g r *
      Nat.clog 2 ((3 * (S.prm (paramSize v)).d r * (r - 1)) ⌈/⌉ (S.prm (paramSize v)).g r))
    (unary_param_Rlist S hθ) (unary_mul' hg hlog)
  refine h.of_enc_eq fun v => congrArg encUnary ?_
  unfold SchemeParams.dictionaryLogBound
  change ∑ r ∈ (S.prm (paramSize v)).Rlist.toFinset, _ = _
  exact List.sum_toFinset _ ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' (paramSize v)).2.imp
    ne_of_lt)

theorem unary_param_nu :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).nu) encUnary encUnary := by
  have hv := unary_max' (const 1) id'
  simpa only [LevelledSetup.prm, Sanity.Params.nu_eq, logLam_paramSize, Function.comp_def] using
    unary_two_pow_clog_two.comp (unary_mul' (const 4096) (unary_add' ((unary_pow 2).comp hv) (const 1)))

end LevelledHE.Lib.EfficiencyAlt

end
