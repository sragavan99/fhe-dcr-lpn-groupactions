module

public import LevelledHE.Lib.SELevelled.RawCorrect
public import LevelledHE.Lib.SELevelled.Translation
import LevelledHE.Lib.SEClosed.Translation
import LevelledHE.Lib.FHE.CycleDecay
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Languages.Probabilistic.Traverse
import Cslib.Foundations.Control.Monad.IsMonadHom.List

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Encoding Cslib.Probability Filter
open scoped NNReal

/-- Every supported fresh word fills exactly the prefix read by the wrapper. -/
theorem fresh_width (lam : ℕ) (pk : List Bool) (b : Bool) {c : List Bool}
    (hc : c ∈ (SE.freshEnc lam pk b).run.eval.support) :
    c.length = SE.levelledPrefixWidth lam := by
  unfold SE.freshEnc at hc
  unfold SE.levelledPrefixWidth
  by_cases hp : SE.paramsTestsPass lam = true
  · rw [ite_eq_left hp] at hc ⊢
    unfold SE.freshEncAt at hc
    split at hc
    · rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
      rw [hc, List.length_replicate]
      rfl
    · rw [eval_draw_map, PMF.mem_support_map_iff] at hc
      obtain ⟨pair, _, rfl⟩ := hc
      exact SEClosed.length_pairWord _ _
  · rw [ite_eq_right hp] at hc ⊢
    rw [eval_draw_pure, PMF.mem_support_pure_iff] at hc
    rw [hc]
    rfl

private theorem prefix_le_ciphertextWidth (lam : ℕ) :
    SE.levelledPrefixWidth lam ≤ SE.levelledCiphertextWidth lam := by
  unfold SE.levelledPrefixWidth SE.levelledCiphertextWidth
  split
  · exact Nat.le_mul_of_pos_right _ (nu_pos lam)
  · exact le_rfl

private theorem unpad_fresh_batch (lam : ℕ) (pk : List Bool) {m : ℕ} (μ : Fin m → Bool)
    {cs : List (List Bool)}
    (hc : cs ∈ (SE.DrawComp.run ((List.finRange m).mapM fun i => SE.freshEnc lam pk (μ i))).eval.support) :
    (cs.map (Main.padWord (SE.levelledCiphertextWidth lam))).map
      (List.take (SE.levelledPrefixWidth lam)) = cs := by
  obtain ⟨hlen, hfresh⟩ := fresh_batch_support lam pk μ hc
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun c hmem => ?_).trans (List.map_id _)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  let j : Fin m := ⟨i, hlen ▸ hi⟩
  have hj := hfresh j
  rw [List.getD_eq_getElem _ _ hi] at hj
  have hw := fresh_width lam pk (μ j) hj
  change (Main.padWord (SE.levelledCiphertextWidth lam) cs[i]).take
    (SE.levelledPrefixWidth lam) = cs[i]
  rw [← hw, Main.take_padWord _ _ (hw ▸ prefix_le_ciphertextWidth lam)]

private theorem decrypt_padSecret (P : SE.PrimeSampler) (lam L : ℕ) (keys : SE.LevelledKeys)
    (hk : keys ∈ (SE.keyGen P lam L).eval.support) (c : List Bool) :
    SE.levelledDec lam (Main.padWord (SE.levelledSecretWidth lam) keys.sk) c =
      SE.levelledDec lam keys.sk c := by
  by_cases ht : SE.SetupTests lam
  · have hp := (pass_iff lam).mpr ht
    rcases (raw_secret_shape P lam L keys hk).2 ht with ⟨rfl, _⟩ | ⟨_, hlen⟩
    · have hw : SE.levelledSecretWidth lam = (4 * (SE.params lam).t + (SE.params lam).ell) + 1 := by
        simp only [SE.levelledSecretWidth, hp, ite_true]
        omega
      simp only [SE.levelledDec, hp, ite_true, SE.levelledDecAt, SE.LevelledKeys.dummy,
        SE.readSecretKey, SE.ordinaryKeyHeader, Main.padWord, hw, List.take_succ_cons,
        List.take_nil, List.cons_append, List.headD_cons, Bool.false_and, Bool.false_eq_true,
        ite_false]
    · have hw : SE.levelledSecretWidth lam = keys.sk.length := by
        simp only [SE.levelledSecretWidth, hp, ite_true, hlen]
      rw [hw, show Main.padWord keys.sk.length keys.sk = keys.sk by simp [Main.padWord]]
  · simp only [SE.levelledDec, ite_eq_right (fun hp => ht ((pass_iff lam).mp hp))]

private theorem eval_draw_mapM {α β : Type} (xs : List α) (f : α → SE.DrawComp β) :
    (SE.DrawComp.run (xs.mapM f)).eval = xs.mapM (fun a => (f a).run.eval) := by
  simp only [eval_draw]
  exact (OracleComp.isMonadHom_evalWith _).map_listMapM f xs

private theorem wrapped_batch (P : SE.PrimeSampler) (lam : ℕ) (keys : SE.LevelledKeys)
    {m : ℕ} (bits : List Bool) (hb : bits.length = m) :
    (bits.mapM ((SE.levelledScheme P).encrypt lam (SE.levelledPublicWord (keys.pk, keys.evk)))).eval =
      (SE.DrawComp.run ((List.finRange m).mapM fun i =>
        SE.freshEnc lam keys.pk (BitString.ofList m bits i))).eval.map
          (List.map (Main.padWord (SE.levelledCiphertextWidth lam))) := by
  have hbits : (List.finRange m).map (BitString.ofList m bits) = bits := by
    rw [← List.ofFn_eq_map, BitString.ofFn_ofList_eq_take, ← hb, List.take_left]
  rw [eval_draw_mapM]
  conv_lhs => rw [← hbits, List.mapM_map]
  simp only [SE.levelledScheme, SE.levelledEncWord, SE.levelledRawEncWord,
    encProd_apply, encBits_apply, undelimit_delimit_append, ProbComp.eval_mapM,
    Function.comp_def, ProbComp.eval_map]
  exact (List.map_mapM _ _ _).symm

/-- The wrapper and the compiled raw evaluator have the same error law on matching inputs.
This is the SE version of Part I's wrapped_error_le. -/
theorem wrapped_error_eval (P : SE.PrimeSampler) (lam : ℕ) (L : ℕ → ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (hb : bits.length = C.1) :
    (LevelledHE.correctnessError ((SE.levelledScheme P).atDepth L) lam C bits).eval =
      (SE.levelledCorrectnessError P lam (2 * L lam) ⟨C.1, SE.schemeOfBoolean C.2⟩
        (BitString.ofList C.1 bits)).eval := by
  have hkey : (SE.levelledScheme P).keyGen lam (L lam) = SE.levelledKeyGenWord P lam (L lam) := rfl
  simp only [LevelledHE.correctnessError, LevelledScheme.atDepth, Homomorphic.Scheme.encryptBits,
    SE.levelledCorrectnessError, hkey, SE.levelledKeyGenWord, SE.levelledRawKeyGenWord, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
  apply PMF.bind_congr_on_support
  intro keys hk
  rw [wrapped_batch P lam keys bits hb, PMF.bind_map, eval_draw_bind]
  apply PMF.bind_congr_on_support
  intro cs hc
  simp only [Function.comp_apply, SE.levelledScheme, encProd_apply, encBits_apply,
    dropDelimited_delimit_append, id_eq, unpad_fresh_batch lam keys.pk (BitString.ofList C.1 bits) hc,
    eval_draw_bind, ProbComp.eval_pure, eval_draw_pure,
    decrypt_padSecret P lam (2 * L lam) keys hk, SEClosed.schemeOfBoolean_eval]

private theorem lane_error_negligible :
    Negligible (fun lam => Real.toNNReal (Real.exp (-81 * ((SE.params lam).v : ℝ) ^ 2))) := by
  apply negligible_of_eventually_le FHE.negligible_two_rpow_cycle_logSquare
  filter_upwards [Params.logLam_bounds, Params.tendsto_logSize.eventually_ge_atTop 0] with lam hv hlog
  apply Real.toNNReal_le_toNNReal
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have hsquare : Real.logb 2 (lam : ℝ) ^ 2 ≤ ((SE.params lam).v : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlog hv.1 2
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hlog2 (sq_nonneg (Real.logb 2 (lam : ℝ)))
  nlinarith only [hsquare, hm, sq_nonneg ((SE.params lam).v : ℝ)]

/-- The sampler covers the raw bit lengths for all sufficiently large security parameters. -/
private theorem eventually_covered (P : SE.PrimeSampler)
    (coverage : ∃ t₁, P.CoversFourthPowersFrom t₁) :
    ∀ᶠ lam in atTop, (SE.params lam).t ∈ P.lengths := by
  obtain ⟨t₁, ht₁⟩ := coverage
  filter_upwards [Params.logLam_bounds, Params.tendsto_logSize.eventually_ge_atTop (t₁ : ℝ)]
    with lam hv hlarge
  have hlt : t₁ ≤ (SE.params lam).v := by
    exact_mod_cast hlarge.trans hv.1
  exact ht₁ _ (hlt.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))

/-- At the physical depth used by the D6 wrapper, the all-coins raw bound transfers to
arbitrary-arity Boolean circuits. The sum of the sampler and lane errors is negligible. -/
theorem wrapper_anyArityCorrect (P : SE.PrimeSampler)
    (coverage : ∃ t₁, P.CoversFourthPowersFrom t₁) (hnegl : P.NegligibleErrors) :
    (SE.levelledScheme P).AnyArityCorrect := by
  intro L _ C bits hd hb
  have hsum := ((hnegl.1.const_mul 2).add hnegl.2).add lane_error_negligible
  apply negligible_of_eventually_le hsum
  filter_upwards [eventually_covered P coverage] with lam ht
  have hdepth := (schemeOfBoolean_depth (C lam).2).trans (Nat.mul_le_mul_left 2 (hd lam))
  have hraw := (raw_correctness_bounds P lam (2 * L lam) ⟨(C lam).1, SE.schemeOfBoolean (C lam).2⟩
    (BitString.ofList (C lam).1 (bits lam)) hdepth).1 ht
  change (ProbComp.eval _ true).toNNReal ≤ _
  rw [wrapped_error_eval P lam L (C lam) (bits lam) (hb lam)]
  apply NNReal.coe_le_coe.mp
  refine hraw.trans ?_
  rw [SE.PrimeSampler.dummyBound]
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) (by norm_num))
      (Real.le_coe_toNNReal _)) (Real.le_coe_toNNReal _)

end LevelledHE.Lib.SELevelled

end
