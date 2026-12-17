module

public import LevelledHE.Lib.SEParams.Range
public import LevelledHE.Lib.SEParams.PrimePair
public import LevelledHE.Defs.SE.Params

@[expose] public section

namespace LevelledHE.Lib.SEParams

open Cslib Cslib.Probability
open scoped ENNReal

/-- The exact unit law in option form, following Part I's exact_unit_option. -/
theorem exact_unit_option (t N : ℕ) [NeZero (N ^ 2)]
    (hN : IsModulus t N) :
    (SE.SamplerRequest.unit t N).sampler.exact =
      (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) := by
  change (SamplerRequest.unit t N).sampler.exact = _
  obtain ⟨hn, hm⟩ := Lib.Samplers.exact_unit_sampler t N hN
  let μ := PMF.uniformOfFintype (ZMod (N ^ 2))ˣ
  refine PMF.ext fun o => ?_
  cases o with
  | none =>
    rw [hn]
    symm
    exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ (fun _ _ => Option.some_ne_none _)
  | some c =>
    rw [hm]
    change (if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0) =
      μ.map (fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) (some c)
    by_cases hc : c < N ^ 2 ∧ Nat.Coprime c N
    · let u : (ZMod (N ^ 2))ˣ := ZMod.unitOfCoprime c (hc.2.pow_right 2)
      have hu' : (u : ZMod (N ^ 2)).val = c := by
        rw [show (u : ZMod (N ^ 2)) = (c : ZMod (N ^ 2)) from ZMod.coe_unitOfCoprime _ _,
          ZMod.val_natCast_of_lt hc.1]
      rw [ite_eq_left hc,
        Cslib.Probability.PMF.map_apply_eq_of_unique μ
          (f := fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) (a₀ := u) (congrArg some hu')]
      · dsimp only [μ]
        rw [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]
      · intro v _ hv
        exact Units.ext (ZMod.val_injective _ ((Option.some.inj hv).trans hu'.symm))
    · rw [ite_eq_right hc]
      symm
      apply Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne
      intro u _ he
      have hv : (u : ZMod (N ^ 2)).val = c := Option.some.inj he
      apply hc
      rw [← hv]
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) _ _).mp
        (ZMod.val_coe_unit_coprime u)

private theorem eval_setupAt (t : ℕ) (pq : Option (ℕ × ℕ)) :
    ProbComp.eval (SE.drawSetupSampleAt t pq).run =
      match pq with
      | none => PMF.pure none
      | some (p, q) =>
        (ProbComp.eval (SE.SamplerRequest.unit t (p * q)).sampler.run).map
          (fun o => some (p * q, o)) := by
  cases pq with
  | none => rfl
  | some pq =>
    obtain ⟨p, q⟩ := pq
    unfold SE.drawSetupSampleAt SE.DrawComp.run
    rw [Lib.Samplers.eval_cappedRun, OracleComp.evalWith_bind, OracleComp.evalWith_query]
    rfl

/-- Prime rejection and unit exhaustion compose, irrespective of the response to unit exhaustion. -/
theorem setup_proximity (P : SE.PrimeSampler) (t : ℕ) (ht : 64 ≤ t) (htP : t ∈ P.lengths)
    (finish : ℕ → Option ℕ → Option (ℕ × ℕ))
    (hfinish : ∀ N c, finish N (some c) = some (N, c)) :
    CloseTo ((ProbComp.eval (SE.drawSetupSample P t)).map
      (fun o => o.bind fun (N, seed) => finish N seed))
      ((SE.exactSetupLaw P t).map some) (ENNReal.ofReal (SE.setupError P t)) := by
  let finishSample (o : Option (ℕ × Option ℕ)) :=
    o.bind fun (N, seed) => finish N seed
  let f (pq : Option (ℕ × ℕ)) :=
    (ProbComp.eval (SE.drawSetupSampleAt t pq).run).map finishSample
  let g (pq : Option (ℕ × ℕ)) :=
    (match pq with
    | none => PMF.pure (0, 1)
    | some (p, q) =>
      let N := p * q
      if h : 0 < N then
        letI : NeZero (N ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt h)⟩
        (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map fun γ : (ZMod (N ^ 2))ˣ =>
          (N, (γ : ZMod (N ^ 2)).val)
      else PMF.pure (0, 1)).map some
  have hpqnone := (modulusLaw_factorization P htP).1
  have hstep (pq : Option (ℕ × ℕ)) (hpq : pq ∈ (P.modulusLaw t).support) :
      CloseTo (f pq) (g pq) (ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2))) := by
    cases pq with
    | none => exact False.elim ((PMF.mem_support_iff _ _).mp hpq hpqnone)
    | some pq =>
      obtain ⟨p, q⟩ := pq
      have hcapped : some (p, q) ∈ (ProbComp.eval (SE.drawModulus P t)).support := by
        rw [PMF.mem_support_iff, (modulusLaw_factorization P htP).2]
        exact mul_ne_zero (tsub_pos_of_lt (drawModulus_none_lt_one P htP)).ne'
          ((PMF.mem_support_iff _ _).mp hpq)
      have hN := (drawModulus_support (by omega) hcapped).2.2.2
      have hpos : 0 < p * q := by
        obtain ⟨hp, hq, _⟩ := drawModulus_support (by omega) hcapped
        exact Nat.mul_pos hp.1.pos hq.1.pos
      let s := (SE.SamplerRequest.unit t (p * q)).sampler
      have hex : s.exhaustion ≤ ENNReal.ofReal (Real.exp (-2 * (t : ℝ) ^ 2)) :=
        (Lib.Samplers.unit_sampler t _ ht hN).2.1
      let : NeZero ((p * q) ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
      have hc := (Lib.Samplers.closeTo_run_exact s).map (finish (p * q))
      apply CloseTo.mono _ hex
      convert hc using 1
      · dsimp only [f]
        rw [eval_setupAt, PMF.map_comp]
        rfl
      · dsimp only [g]
        rw [dite_eq_left hpos, PMF.map_comp, show s.exact = _ from exact_unit_option t _ hN,
          PMF.map_comp]
        congr 1
        funext u
        simp [hfinish]
  have hc := (closeTo_drawModulus_modulusLaw P htP).bind hstep
  have hbud : 0 ≤ P.dummyBound t :=
    ENNReal.toReal_nonneg.trans (drawModulus_failure_le P htP)
  rw [← ENNReal.ofReal_add hbud (Real.exp_pos _).le] at hc
  have hcap : (ProbComp.eval (SE.drawSetupSample P t)).map finishSample =
      (ProbComp.eval (SE.drawModulus P t)).bind f := by
    rw [SE.drawSetupSample, ProbComp.eval_bind, PMF.map_bind]
  have hideal : (SE.exactSetupLaw P t).map some = (P.modulusLaw t).bind g := by
    rw [SE.exactSetupLaw, PMF.map_bind]
    rfl
  rwa [← hcap, ← hideal] at hc

end LevelledHE.Lib.SEParams

end
