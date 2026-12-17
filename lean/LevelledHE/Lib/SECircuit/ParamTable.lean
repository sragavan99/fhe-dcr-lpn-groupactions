module

public import LevelledHE.Lib.SECircuit.ParamPrimes
import LevelledHE.Lib.Arith.Encoding
import LevelledHE.Lib.EfficiencyAlt.ParametersRounding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

private theorem toBinary {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (h : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
  unary_to_binary.comp h

theorem paramNstar_binary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Nstar) encUnary encNat :=
  binary_two_pow.comp (unary_sub' (unary_mul' (const 2) paramT_unary) (const 2))

theorem paramF_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).f) encUnary encUnary :=
  (unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' paramT_unary (const 1)))

theorem paramLambda_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Lambda) encUnary encUnary :=
  unary_add' (unary_mul' (const 16) ((unary_pow 2).comp paramT_unary)) (const 1)

theorem paramGamma_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Gamma) encUnary encUnary :=
  unary_add' (unary_mul' (const 9) ((unary_pow 3).comp paramF_unary)) (const 1)

theorem paramH_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).H) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const 1201) paramT_unary)
    ((unary_pow 3).comp paramLambda_unary)) paramGamma_unary

theorem paramB0_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).B0) encUnary encUnary :=
  unary_mul' (const 16) (unary_add' paramKstar_unary (const 4))

private theorem paramRlength_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Rlist.length) encUnary encUnary :=
  length_list' paramRlist_unary

theorem paramXi_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Xi) encUnary encUnary :=
  unary_mul' (unary_mul' (unary_mul' (const (2 ^ 18)) paramH_unary) paramKstar_unary)
    paramRlength_unary

theorem paramA_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).A) encUnary encUnary := by
  refine ((unary_clog_const 2).comp paramXi_unary).of_enc_eq fun v => congrArg encUnary ?_
  simp only [Function.comp_apply, SE.paramsAtV]

theorem paramW_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => (SE.paramsAtV p.1).W p.2)
      (encProd encUnary encUnary) encUnary := by
  have hv := fst encUnary encUnary
  have hr := snd encUnary encUnary
  have hs := ceilSqrt_unary.comp (unary_mul' (paramEll_unary.comp hv) (paramA_unary.comp hv))
  have h := unary_add' ((unary_div_const 2).comp (unary_sub' hr (const 1))) (unary_mul' hr hs)
  refine h.of_enc_eq fun p => congrArg encUnary ?_
  simp only [Function.comp_apply, SE.paramsAtV]

theorem paramWlist_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).Rlist.map (SE.paramsAtV v).W)
      encUnary (encList encUnary) :=
  mapWith (f := fun q : ℕ × ℕ => (SE.paramsAtV q.1).W q.2) paramW_unary id' paramRlist_unary

private theorem unary_sum_list {f : ℕ → List ℕ}
    (hf : ComputableInPolyTime f encUnary (encList encUnary)) :
    ComputableInPolyTime (fun v => (f v).sum) encUnary encUnary :=
  unary_sum.comp hf

theorem paramD_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).d) encUnary encUnary := by
  change ComputableInPolyTime
    (fun v => 4 * ((SE.paramsAtV v).Rlist.map (SE.paramsAtV v).W).sum) encUnary encUnary
  exact unary_mul' (const 4) (unary_sum_list paramWlist_unary)

theorem paramNu_unary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).nu) encUnary encUnary :=
  EfficiencyAlt.unary_two_pow_clog_two.comp
    (unary_mul' (const 4096) (unary_add' (unary_pow 2) (const 1)))

/-- The dictionary count is computed by binomial sums at unary degree bounds,
following the parameter computation in s9_levelled.tex. -/
theorem paramJ_binary :
    ComputableInPolyTime (fun v => (SE.paramsAtV v).J) encUnary encNat := by
  have hcount := unary_add' (unary_min' paramEll_unary paramD_unary) (const 1)
  have hsum := binary_sum.comp (mapWith binary_choose paramEll_unary (range.comp hcount))
  refine hsum.of_enc_eq fun v => congrArg encNat ?_
  simp only [SE.SchemeParams.J, SE.numMonomials, Function.comp_apply,
    SE.SchemeParams.toTransitionParams]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The actual setup verdict runs the nine numeric tests at the same unary scale
used by `paramTableAtV`. -/
theorem paramTests_polytime :
    ComputableInPolyTime (fun v => decide (SE.SetupTestsOn (SE.paramsAtV v))) encUnary encBool := by
  have ht := paramT_unary
  have hfourT := unary_mul' (const 4) ht
  have htwoTminus := unary_sub' (unary_mul' (const 2) ht) (const 2)
  have hK := toBinary paramKstar_unary
  have hN := paramNstar_binary
  have h1 := Arith.unary_le' (const 64) ht
  have h2 := binary_lt' hK (binary_two_pow.comp (unary_sub' ht (const 1)))
  have h3 := binary_lt' (binary_two_pow.comp paramB_unary)
    (binary_prod.comp (reencodeList paramPlist_unary unary_to_binary))
  have h4 := binary_lt' (toBinary paramThreshold_unary)
    (binary_prod.comp (reencodeList paramRlist_unary unary_to_binary))
  have h5 := Arith.unary_le' (unary_add' paramEll_unary (const 1)) hfourT
  have h6 := binary_le' paramJ_binary (binary_two_pow.comp id')
  have h7 := bool_and' (binary_lt' hK hN)
    (binary_lt' (binary_mul' (const 8) hK) (binary_pow' hN (const 2)))
  have hcoef := unary_mul' (unary_add' paramGamma_unary (const 1))
    ((unary_clog_const 2).comp (unary_add' paramB0_unary (const 1)))
  have hlogJ := binary_clog_two.comp (binary_add'
    (binary_add' paramJ_binary (binary_pow' hK (const 2))) (const 2))
  have h8 := Arith.unary_le' (unary_add' (unary_add' hcoef hlogJ) (const 6)) htwoTminus
  have hcap := unary_mul' (unary_mul' (unary_mul'
    (unary_mul' (const 3) paramH_unary) paramKstar_unary) paramRlength_unary) paramEll_unary
  have h9 := binary_lt' (toBinary (unary_mul' (const 4096) hcap))
    (binary_two_pow.comp ((unary_pow 2).comp ht))
  refine (bool_and' h1 (bool_and' h2 (bool_and' h3 (bool_and' h4
    (bool_and' h5 (bool_and' h6 (bool_and' h7 (bool_and' h8 h9)))))))).of_enc_eq fun v => ?_
  congr 1

/-- The total parameter machine assembles the frozen fields in their public encoding,
following Part I's `paramTable_polyTime`. -/
theorem paramTable_polytime :
    ComputableInPolyTime SE.paramTableAtV encUnary SE.encSEParamTable := by
  unfold SE.paramTableAtV
  exact SE.encSEParamTable_mk_polyTime paramTests_polytime unary_to_binary
    (toBinary paramT_unary) (toBinary paramEll_unary) paramNstar_binary
    (toBinary paramY_unary) (toBinary paramKstar_unary) (toBinary paramB_unary)
    (reencodeList paramPlist_unary unary_to_binary) (toBinary paramK_unary) paramQ_binary
    (toBinary paramThreshold_unary) (toBinary paramYprime_unary)
    (reencodeList paramRlist_unary unary_to_binary) (toBinary paramF_unary)
    (toBinary paramLambda_unary) (toBinary paramGamma_unary) (toBinary paramH_unary)
    (toBinary paramB0_unary) (toBinary paramXi_unary) (toBinary paramA_unary)
    (reencodeList paramWlist_unary unary_to_binary) (toBinary paramD_unary) paramJ_binary
    (toBinary paramNu_unary)

/-- Scalar quantities whose numerical values, rather than only their binary lengths,
are bounded by a polynomial in the unary scale. -/
def paramMagnitudes (p : SE.SchemeParams) : List ℕ :=
  [p.t, p.ell, p.y, p.Kstar, p.B, p.K, p.T, p.y', p.Rlist.length,
    p.f, p.Lambda, p.Gamma, p.H, p.B0, p.Xi, p.A, p.d, p.nu]

private theorem paramMagnitudes_polytime :
    ComputableInPolyTime (fun v => paramMagnitudes (SE.paramsAtV v)) encUnary (encList encUnary) := by
  unfold paramMagnitudes
  exact cons' paramT_unary (cons' paramEll_unary (cons' paramY_unary (cons' paramKstar_unary
    (cons' paramB_unary (cons' paramK_unary (cons' paramThreshold_unary (cons' paramYprime_unary
    (cons' paramRlength_unary (cons' paramF_unary (cons' paramLambda_unary (cons' paramGamma_unary
    (cons' paramH_unary (cons' paramB0_unary (cons' paramXi_unary (cons' paramA_unary
    (cons' paramD_unary (cons' paramNu_unary (const []))))))))))))))))))

private theorem unaryBounds_of_polytime (f : ℕ → List ℕ)
    (hf : ComputableInPolyTime f encUnary (encList encUnary)) :
    ∃ p : Polynomial ℕ, ∀ v n, n ∈ f v → n ≤ p.eval v := by
  obtain ⟨p, hp⟩ := hf.exists_polynomial_eval_length_le Polynomial.X
  refine ⟨p, fun v n hn => ?_⟩
  have hlen : n ≤ (encList encUnary (f v)).length := by
    have hmem : n ∈ (f v).map (fun x => (encUnary x).length) :=
      List.mem_map.mpr ⟨n, hn, by simp⟩
    exact (List.le_sum_of_mem hmem).trans (sum_length_le_length_encList encUnary (f v))
  exact hlen.trans (by simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hp v)

/-- The size of a unary output bounds each scalar, prime and half-width, and the
same output includes the binary length bound of the CRT product. -/
theorem parameterMagnitudes_bounded :
    ∃ q : Polynomial ℕ, ∀ v,
      let p := SE.paramsAtV v
      (∀ n ∈ paramMagnitudes p, n ≤ q.eval v) ∧
      (∀ r ∈ p.Rlist, r ≤ q.eval v ∧ p.W r ≤ q.eval v) ∧ Nat.log 2 p.Q + 1 ≤ q.eval v := by
  let f := fun v =>
    let p := SE.paramsAtV v
    (Nat.log 2 p.Q + 1) :: (paramMagnitudes p ++ p.Rlist ++ p.Rlist.map p.W)
  have hf : ComputableInPolyTime f encUnary (encList encUnary) := by
    refine cons' (unary_add' (binary_log_two.comp paramQ_binary) (const 1)) ?_
    exact (paramMagnitudes_polytime.listAppend' paramRlist_unary).listAppend' paramWlist_unary
  obtain ⟨q, hq⟩ := unaryBounds_of_polytime f hf
  refine ⟨q, fun v => ⟨?_, ?_, ?_⟩⟩
  · intro n hn
    exact hq v n (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  · intro r hr
    exact ⟨hq v r (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hr))),
      hq v _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr)))⟩
  · exact hq v _ (List.mem_cons_self)

end LevelledHE.Lib.SECircuit

end
