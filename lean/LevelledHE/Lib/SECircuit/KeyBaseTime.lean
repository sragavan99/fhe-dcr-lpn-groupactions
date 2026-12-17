module

public import LevelledHE.Defs.SE.LevelledMachines
public import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The SE unit request is the capped Part I unit draw with the same fallback. -/
theorem seDrawUnit_run (t N : ℕ) :
    (SE.drawUnit t N).run = (LevelledHE.drawUnit t N).run := by
  rfl

/-- The bit draw uses the same little-endian bit interpretation and fallback as Part I. -/
theorem seDrawBits_run (k : ℕ) :
    (SE.drawBits k).run = (LevelledHE.drawBits k).run := by
  rfl

theorem isPPTOn_seDrawBits : IsPPTOn encUnary encNat (fun k => (SE.drawBits k).run) :=
  Efficiency.isPPTOn_drawBits.congr (fun k => congrArg ProbComp.eval (seDrawBits_run k).symm)

theorem baseFromSeed_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => SE.baseFromSeed a.1 a.2)
      (encProd encNat encNat) encNat := by
  have hN := fst encNat encNat
  refine (computableInPolyTime_powMod (binary_pow' hN (const 2))
    (snd encNat encNat) (binary_mul' (const 2) hN)).of_enc_eq fun a => congrArg encNat ?_
  obtain ⟨N, seed⟩ := a
  by_cases hN : N = 0
  · subst N
    change ((seed : ZMod 0) ^ (0 : ℕ)).val = 1
    rw [pow_zero]
    rfl
  · rw [SE.baseFromSeed, powMod_of_ne_zero (pow_ne_zero _ hN), ← Nat.cast_pow, ZMod.val_natCast]

theorem distinctPrimePair_polyTime :
    ComputableInPolyTime (fun a : Option ℕ × Option ℕ => SE.distinctPrimePair a.1 a.2)
      (encProd (encOption encNat) (encOption encNat)) (encOption (encProd encNat encNat)) := by
  let eo := encOption encNat
  have hp := fst eo eo
  have hq := snd eo eo
  have hf := hp.optionGetDWithInput (const 0)
  have hs := hq.optionGetDWithInput (const 0)
  have hneq := hf.bne hs
  have hs' := (optionSome (encProd encNat encNat)).comp (hf.prod hs)
  refine ((bool_and' (bool_and' hp.optionIsSome hq.optionIsSome) hneq).ite hs' (const none)).of_enc_eq
    (fun a => congrArg (encOption (encProd encNat encNat)) ?_)
  rcases a with ⟨_ | p, _ | q⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : p = q <;> simp [h, SE.distinctPrimePair]

/-- Finish the setup from the two prime outcomes. The unit exhaustion path still
passes seed one to the same modular power as the ordinary path. -/
noncomputable def modulusAndBaseFromFactors (t : ℕ) (factors : Option (ℕ × ℕ)) :
    ProbComp (Option (ℕ × ℕ)) :=
  match factors with
  | none => pure none
  | some (p, q) =>
    let N := p * q
    (fun seed => some (N, SE.baseFromSeed N seed)) <$> (SE.drawUnit t N).run

theorem modulusAndBaseFromFactors_eq (t : ℕ) (factors : Option (ℕ × ℕ)) :
    modulusAndBaseFromFactors t factors =
      (Option.map fun (N, seed) => (N, SE.baseFromSeed N (seed.getD 1))) <$>
        (SE.drawSetupSampleAt t factors).run := by
  rcases factors with _ | ⟨p, q⟩
  · rfl
  · have h :
        SE.drawUnit t (p * q) =
          (OracleComp.query (spec := fun _ : SE.SamplerRequest => Option ℕ) (.unit t (p * q)) >>=
            fun o => pure (o.getD 1)) := rfl
    simp only [modulusAndBaseFromFactors, SE.drawSetupSampleAt, h, SEInfraAlt.seDrawRun_bind,
      SEInfraAlt.seDrawRun_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
      Option.map_some]

theorem drawModulusAndBase_eq (P : SE.PrimeSampler) (t : ℕ) :
    SE.drawModulusAndBase P t = SE.drawModulus P t >>= modulusAndBaseFromFactors t := by
  simp only [SE.drawModulusAndBase, SE.drawSetup, SE.drawSetupSample, map_bind, Functor.map_map]
  congr 1
  funext factors
  rw [modulusAndBaseFromFactors_eq]
  congr 1
  funext o
  cases o <;> rfl

theorem modulusAndBaseFromFactors_isPPTOn :
    IsPPTOn (encProd encUnary (encOption (encProd encNat encNat))) (encOption (encProd encNat encNat))
      (fun a : ℕ × Option (ℕ × ℕ) => modulusAndBaseFromFactors a.1 a.2) := by
  let opt := encOption (encProd encNat encNat)
  let input := encProd encUnary opt
  have ht := fst encUnary opt
  have hs := snd encUnary opt
  have hp := hs.optionGetDWithInput (const (0, 0))
  have hN := binary_mul' hp.fst' hp.snd'
  have hdraw := Efficiency.isPPTOn_drawUnit.preprocess (ht.prod hN)
  let finish (a : ℕ × Option (ℕ × ℕ)) (seed : ℕ) : Option (ℕ × ℕ) :=
    let (p, q) := a.2.getD (0, 0)
    let N := p * q
    some (N, SE.baseFromSeed N seed)
  have hpost : ComputableInPolyTime (fun x : (ℕ × Option (ℕ × ℕ)) × ℕ => finish x.1 x.2)
      (encProd input encNat) opt := by
    have hM := hN.comp (fst input encNat)
    have hg := baseFromSeed_polyTime.comp (hM.prod (snd input encNat))
    refine ((optionSome (encProd encNat encNat)).comp (hM.prod hg)).of_enc_eq (fun x => ?_)
    rfl
  refine (IsPPTOn.cond hs.optionIsSome (hdraw.map_with (f := finish) hpost)
    (const (encIn := input) (encOut := opt) none).isPPTOn).congr (fun a => ?_)
  rcases a with ⟨t, _ | ⟨p, q⟩⟩
  · rfl
  · simp only [finish, Option.isSome_some, ite_true, Option.getD_some,
      modulusAndBaseFromFactors, seDrawUnit_run]

/-- Every defined branch multiplies the specified factors, so the output modulus
remains positive when the factors come from a valid prime sampler. -/
theorem modulusAndBaseFromFactors_pos {t : ℕ} {p q N g : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : some (N, g) ∈ (modulusAndBaseFromFactors t (some (p, q))).eval.support) : N ≠ 0 := by
  rw [modulusAndBaseFromFactors, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨seed, _, h⟩ := h
  cases h
  exact mul_ne_zero hp hq

end LevelledHE.Lib.SECircuit

end
