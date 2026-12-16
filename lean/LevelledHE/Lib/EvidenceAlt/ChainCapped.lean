module

public import LevelledHE.Lib.Security.PaillierStepCapped
import LevelledHE.Lib.Params.Scale
import LevelledHE.Lib.Lanes.DrawCount
import LevelledHE.Sanity.Params

@[expose] public section

namespace LevelledHE.Lib.EvidenceAlt

open Cslib Cslib.Probability Lib.Secure Lib.Security
open scoped ENNReal

private theorem drawsAtMost_ordinaryCipherRule (P : SchemeParams) (cut : ℕ)
    (loc : PaillierSlot) (N m : ℕ) {ε : ℝ≥0∞}
    (hu : (SamplerRequest.unit P.t N).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (ordinaryCipherRule P cut loc N m) 1 := by
  unfold ordinaryCipherRule drawHybridEncrypt
  split
  · exact drawsAtMost_drawEncrypt (m : ℤ) hu
  · exact .queryBind _ _ 0 hu fun o _ => .pure (o.getD 1) 0

private theorem drawsAtMost_ordinaryBody (P : SchemeParams) (L : ℕ) (b : Bool)
    (cut : ℕ) (pub priv : ModulusPlace → ℕ) {ε : ℝ≥0∞}
    (ht : ∀ r ∈ rList P.toTransitionParams, 4 * P.t ≤ P.d r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε)
    (hu : ∀ place, place.Valid L P.Gamma → (SamplerRequest.unit P.t (pub place)).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε
      (drawPaillierBody P L b cut pub priv (ordinaryCipherRule P cut))
      (chainBodyDrawBudget P L) := by
  let cipher := ordinaryCipherRule P cut
  let Nm := fun i h => pub (transitionModulusPlace P i h)
  let J := (monomialSets P.toTransitionParams).length
  have hb i (hi : i < L) :
      DrawsAtMost SamplerRequest.sampler ε
        (drawBodyKeyBits P i (Nm i 0) (decExpOne (priv (.boundary i))).testBit cipher) (4 * P.t) := by
    unfold drawBodyKeyBits
    simpa only [List.length_range, Nat.mul_one] using
      drawsAtMost_mapM_const (List.range (4 * P.t))
        (fun j => cipher (.keyBit i j) (Nm i 0)
          (halfTurn (Nm i 0) ((decExpOne (priv (.boundary i))).testBit j))) 1
        (fun j _ => drawsAtMost_ordinaryCipherRule P cut (.keyBit i j) _ _
          (hu _ (transitionModulusPlace_valid P hi 0)))
  have hmons i (hi : i < L) h f :
      DrawsAtMost SamplerRequest.sampler ε (drawBodyMonomials P i h (Nm i (h + 1)) f cipher) J := by
    unfold drawBodyMonomials
    simpa only [J, List.length_zipIdx, Nat.mul_one] using
      drawsAtMost_mapM_const (monomialSets P.toTransitionParams).zipIdx
        (fun j => cipher (.monomial i h j.2) (Nm i (h + 1))
          (monomialValue P.toTransitionParams f j.1)) 1
        (fun j _ => drawsAtMost_ordinaryCipherRule P cut (.monomial i h j.2) _ _
          (hu _ (transitionModulusPlace_valid P hi (h + 1))))
  have htrans i (hi : i < L) h :
      DrawsAtMost SamplerRequest.sampler ε
        (drawBodyTransition P i h cut (Nm i h) (Nm i (h + 1))
          (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit cipher) (maskedDrawBudget P + J) := by
    unfold drawBodyTransition
    apply Lanes.drawsAtMost_bind (drawsAtMost_drawHybridMasked P i h _ _ ht hf)
    intro m
    simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind (hmons i hi h m.2.1)
      (fun mons => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (⟨Nm i h, Nm i (h + 1), m.1, m.2.2, mons⟩ : TransitionData) 0)
  have hlayer i (hi : i < L) :
      DrawsAtMost SamplerRequest.sampler ε (drawBodyLayer P i cut pub priv cipher)
        (4 * P.t + P.Gamma * (maskedDrawBudget P + J)) := by
    have htr : DrawsAtMost SamplerRequest.sampler ε
        ((List.range P.Gamma).mapM fun h =>
          drawBodyTransition P i h cut (Nm i h) (Nm i (h + 1))
            (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit cipher)
        (P.Gamma * (maskedDrawBudget P + J)) := by
      simpa only [List.length_range] using drawsAtMost_mapM_const (List.range P.Gamma) _
        (maskedDrawBudget P + J) (fun h _ => htrans i hi h)
    unfold drawBodyLayer
    apply Lanes.drawsAtMost_bind (hb i hi)
    intro k
    simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind htr
      (fun trans => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) (k, trans) 0)
  have hlayers : DrawsAtMost SamplerRequest.sampler ε
      ((List.range L).mapM fun i => drawBodyLayer P i cut pub priv cipher)
      (L * (4 * P.t + P.Gamma * (maskedDrawBudget P + J))) := by
    simpa only [List.length_range] using
      drawsAtMost_mapM_const (List.range L) _ _ (fun i hi => hlayer i (List.mem_range.mp hi))
  unfold drawPaillierBody chainBodyDrawBudget
  dsimp only
  apply Lanes.drawsAtMost_bind (drawsAtMost_ordinaryCipherRule P cut .challenge _ _
    (hu (.boundary 0) (Nat.zero_le L)))
  intro c
  simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind hlayers fun layers =>
    DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
      ({ pk := .modulus (pub (.boundary 0))
         evk := .key
           { boundary := (List.range (L + 1)).map fun i => pub (.boundary i)
             inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
             keyBits := layers.map Prod.fst
             transitions := layers.map Prod.snd }
         challenge := writeBits (4 * P.t) c } : View) 0

/-- Replacing any suffix preserves the draw budget of the original chain. -/
theorem drawsAtMost_chainHybrid (S : LevelledSetup) (n L : ℕ) (b : Bool) (cut : ℕ)
    (ht : 1 ≤ (S.prm n).t) {ε : ℝ≥0∞}
    (hp : ∀ avoid, (SamplerRequest.prime (S.prm n).t (logLam n) avoid).sampler.exhaustion ≤ ε)
    (hu : ∀ N, IsModulus (S.prm n).t N → (SamplerRequest.unit (S.prm n).t N).sampler.exhaustion ≤ ε)
    (hwidth : ∀ r ∈ rList (S.tp n), 4 * (S.prm n).t ≤ (S.prm n).d r)
    (hf : ∀ r ∈ rList (S.tp n), (SamplerRequest.field (S.prm n).t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (chainHybrid S n L b cut) (chainDrawBudget (S.prm n) L) := by
  classical
  let P := S.prm n
  let sampleRow k := (List.range k).mapM fun _ => drawModulus P.t (logLam n)
  have hrow k : DrawsAtMost SamplerRequest.sampler ε (sampleRow k) (k * 2) := by
    simpa only [sampleRow, List.length_range] using drawsAtMost_mapM_const (List.range k)
      (fun _ => drawModulus P.t (logLam n)) 2 (fun _ _ => drawsAtMost_drawModulus hp)
  have hinn : DrawsAtMost SamplerRequest.sampler ε
      ((List.range L).mapM fun _ => sampleRow P.Gamma) (L * (P.Gamma * 2)) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range L)
      (fun _ => sampleRow P.Gamma) (P.Gamma * 2) (fun _ _ => hrow _)
  rw [chainHybrid_eq_drawPaillierBody]
  by_cases hs : S.Tests n
  · simp only [ite_eq_left hs, drawModulusTable_same, bind_assoc, pure_bind]
    unfold chainDrawBudget
    rw [Nat.add_assoc]
    refine drawsAtMost_bind_on (hrow (L + 1)) fun bnd hb => ?_
    refine drawsAtMost_bind_on hinn fun inn hi => ?_
    split
    · next bs ins ebs eis =>
      apply drawsAtMost_ordinaryBody P L b cut _ _ hwidth hf
      intro place hplace
      apply hu
      cases place with
      | boundary i =>
        exact (isModulus_of_mem_modulusRow ht hb ebs).2 i (Nat.lt_succ_of_le hplace)
      | inner i j =>
        exact isModulus_of_mem_modulusRows ht hi eis i hplace.1 j hplace.2
    · exact .pure _ _
  · rw [ite_eq_right hs]
    exact .pure _ _

/-- At a passing setup the capped and exact laws at any cut differ by at most the original
chain draw budget times the common per-request error. -/
theorem closeTo_chainHybrid_capped_exact (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (hθ : 1 ≤ S.theta) (n L : ℕ) (b : Bool) (cut : ℕ) (hTests : S.Tests n) :
    let p := chainHybrid S n L b cut
    CloseTo p.run.eval p.exactEval ((chainDrawBudget (S.prm n) L : ℝ≥0∞) * chainRequestError n) := by
  let P := S.prm n
  let t := P.t
  have ht : 64 ≤ t := hTests.t_ge
  have hv : logLam n ≤ t := Lib.Params.logLam_le_t hθ S.alpha S.delta' n
  have hp avoid : (SamplerRequest.prime t (logLam n) avoid).sampler.exhaustion ≤
      (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.1 t (logLam n) ht).2.2.1 avoid).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    nlinarith only [sq_nonneg (logLam n : ℝ)]
  have hu M (hM : IsModulus t M) :
      (SamplerRequest.unit t M).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.2.1 t M ht hM).2.1).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    have h : (logLam n : ℝ) ≤ t := by exact_mod_cast hv
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (logLam n)) h 2
    nlinarith only [hs, sq_nonneg (t : ℝ)]
  have hwidth r (hr : r ∈ rList (S.tp n)) : 4 * t ≤ P.d r := by
    have h := hTests.four_t_le r ((mem_parameter_Rlist_iff S n r).mp hr)
    change 4 * t ≤ 2 * P.n r + 1 at h
    simp only [SchemeParams.d]
    omega
  have hf r (hr : r ∈ rList (S.tp n)) :
      (SamplerRequest.field t r).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    rw [coe_chainRequestError]
    have hr' := (mem_parameter_Rlist_iff S n r).mp hr
    have hl := Sanity.Params.Rlist_lt_two_pow_t S.alpha S.theta S.delta' n ht r hr'
    refine ((hSamplers.2.2.1 t r ht (prime_of_mem_transition_rList S n r hr) hl).2.1.le).trans ?_
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hv 2))
  exact (hSamplers.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _
    (drawsAtMost_chainHybrid S n L b cut (show 1 ≤ t by omega) hp hu hwidth hf)).2

end LevelledHE.Lib.EvidenceAlt

end
