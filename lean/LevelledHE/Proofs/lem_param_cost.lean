module

public import LevelledHE.Statements.lem_param_cost
public import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
public import LevelledHE.Lib.Efficiency.ParameterInput
public import LevelledHE.Lib.Params.Growth
import LevelledHE.Sanity.LevelledMachines
import LevelledHE.Sanity.Params
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Lib.Efficiency Lib.EfficiencyAlt

set_option maxRecDepth 2048
set_option maxHeartbeats 500000

private def globalParams (P : SchemeParams) : List ℕ :=
  [P.t, P.Kstar, P.T, P.y, P.y', P.Rlist.length, P.nstar, numVars P.toTransitionParams,
    P.Gamma, P.H, B0 P.toTransitionParams, P.nu]

private def fieldParams (P : SchemeParams) (r : ℕ) : List ℕ :=
  [r, P.n r, P.d r, P.w r, P.W r]

private theorem unary_sum_map {rs : ℕ → List ℕ} {f : ℕ → ℕ → ℕ}
    (hr : ComputableInPolyTime rs encUnary (encList encUnary))
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun v => ((rs v).map (f v)).sum) encUnary encUnary :=
  unary_sum.comp (mapWithInput (f := f) hr hf)

/-- The number of unary output cells bounds each global and per-field parameter as a number. -/
private theorem unary_param_sizes (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun v =>
      let P := S.prm (paramSize v)
      (globalParams P).sum + (P.Rlist.map fun r => (fieldParams P r).sum).sum)
      encUnary encUnary := by
  have hrs := unary_param_Rlist S hθ
  have hglobal : ComputableInPolyTime
      (fun v => (globalParams (S.prm (paramSize v))).sum) encUnary encUnary := by
    unfold globalParams
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have hlen := (length_list encUnary).comp hrs
    have htail₁ := unary_add' (unary_param_B0 S hθ) (unary_param_nu S)
    have htail₂ := unary_add' (unary_param_H S hθ) htail₁
    have htail₃ := unary_add' (unary_param_Gamma S hθ) htail₂
    have htail₄ := unary_add' (unary_param_V S hθ hα) htail₃
    have htail₅ := unary_add' (unary_param_nstar S hα) htail₄
    have htail₆ := unary_add' hlen htail₅
    have htail₇ := unary_add' (unary_param_y' S hθ) htail₆
    have htail₈ := unary_add' (unary_param_y S hθ) htail₇
    have htail₉ := unary_add' (unary_param_T S hθ) htail₈
    have htail₁₀ := unary_add' (unary_param_Kstar S hθ) htail₉
    have htotal := unary_add' (unary_param_t S hθ) htail₁₀
    refine htotal.of_enc_eq (fun v => ?_)
    simp only [Function.comp_apply]
    rfl
  have hfield : ComputableInPolyTime (fun a : ℕ × ℕ =>
      (fieldParams (S.prm (paramSize a.1)) a.2).sum) (encProd encUnary encUnary) encUnary := by
    unfold fieldParams
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    exact unary_add' (snd encUnary encUnary)
      (unary_add' (unary_param_n S hθ hα) (unary_add' (unary_param_d S hθ hα)
        (unary_add' (unary_param_w S hθ hα hδ) (unary_param_W S hθ hα hδ))))
  have hmap : ComputableInPolyTime (fun v =>
      ((S.prm (paramSize v)).Rlist.map fun r => (fieldParams (S.prm (paramSize v)) r).sum).sum)
      encUnary encUnary :=
    @unary_sum_map (fun v => (S.prm (paramSize v)).Rlist)
      (fun v r => (fieldParams (S.prm (paramSize v)) r).sum) hrs hfield
  exact unary_add' hglobal hmap

theorem lem_param_cost : Statements.lem_param_cost := by
  intro εD δ εL α θ δ' htemplate
  let S : LevelledSetup := ⟨α, θ, δ', fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
  have hθ : 0 ≤ θ := zero_le_one.trans htemplate.one_le_theta
  have hα : 0 ≤ α := hθ.trans htemplate.theta_le_alpha
  have hδ : 0 ≤ δ' := htemplate.delta'_pos.le
  have hsize := (unary_param_sizes S hθ hα hδ).polyBounded_length
  obtain ⟨q, hq⟩ := hsize.exists_polynomial
  have htable := paramTable_polyTime S hθ hα hδ
  obtain ⟨t, ht⟩ := detTimedOn_of_polyTime (size := fun (_ : Unit) (v : ℕ) => v) htable
    ⟨Polynomial.X, fun _ v _ => by simp [encUnary_apply]⟩
  refine ⟨q + t, ?_, ?_⟩
  · intro lam
    have hl := Sanity.Params.logLam_two_pow_sub_two (logLam lam) (logLam_pos lam)
    have hp := Sanity.LevelledMachines.params_eq_of_logLam α θ δ' hl
    have h := hq (logLam lam)
    simp only [encUnary_apply, List.length_replicate, LevelledSetup.prm, S, paramSize, hp] at h
    let P := params α θ δ' lam
    change (globalParams P).sum + (P.Rlist.map fun r => (fieldParams P r).sum).sum ≤
      q.eval (logLam lam) at h
    have hbound := h.trans (by simp only [Polynomial.eval_add]; omega :
      q.eval (logLam lam) ≤ (q + t).eval (logLam lam))
    change (∀ x ∈ globalParams P, x ≤ _) ∧
      (∀ r ∈ P.Rlist, ∀ x ∈ fieldParams P r, x ≤ _) ∧ _
    refine ⟨fun x hx => ?_, fun r hr x hx => ?_, fun L => ?_⟩
    · have hx' := List.le_sum_of_mem hx
      omega
    · have hx' := List.le_sum_of_mem hx
      have hr' : (fieldParams P r).sum ∈ P.Rlist.map (fun r => (fieldParams P r).sum) :=
        List.mem_map_of_mem hr
      have hr'' := List.le_sum_of_mem hr'
      omega
    · have hpos : 0 < 4096 * (L + logLam lam ^ 2 + 1) :=
        Nat.mul_pos (by decide) (Nat.succ_pos _)
      simpa only [nuL, ← Nat.mul_assoc] using Lib.Params.pow_clog_le_two_mul hpos
  · intro nandGen identGen
    let S' : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
    refine ⟨fun v => S'.paramTable (paramSize v), paramTable_retract S', ?_⟩
    exact detTimedOn_mono (q := fun _ v => (q + t).eval v) ht (fun _ v => by
      simp only [Polynomial.eval_add]
      omega)

end LevelledHE

end
