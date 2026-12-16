module

public import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases

/-! Fair-coin machines for the composite capped samplers. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

set_option maxHeartbeats 400000 in
/-- Sample the noise coordinate with the exact capped field law on its selected branch. -/
theorem isPPTOn_drawNoise :
    IsPPTOn (encProd encUnary (encProd encNat encUnary)) encNat
      (fun p : ℕ × ℕ × ℕ => (drawNoise p.1 p.2.1 p.2.2).run) := by
  let tail := encProd encNat encUnary
  let ei := encProd encUnary tail
  let ei' := encProd ei encNat
  let prepare (p : ℕ × ℕ × ℕ) : ℕ × ℕ := (p.1, p.2.1)
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) ei encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd encUnary tail)
  have hbits : IsPPTOn ei encNat (fun p : ℕ × ℕ × ℕ => (drawBits p.2.2).run) :=
    isPPTOn_drawBits.preprocess hk
  have hprepare : ComputableInPolyTime prepare ei (encProd encUnary encNat) :=
    (ComputableInPolyTime.fst encUnary tail).prod
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd encUnary tail))
  have hfield : IsPPTOn ei' encNat
      (fun p : (ℕ × ℕ × ℕ) × ℕ => (drawField p.1.1 p.1.2.1).run) :=
    isPPTOn_drawField.preprocess (hprepare.comp (ComputableInPolyTime.fst ei encNat))
  have hnext : IsPPTOn ei' encNat
      (fun p : (ℕ × ℕ × ℕ) × ℕ =>
        if p.2 = 0 then (drawField p.1.1 p.1.2.1).run else pure 0) :=
    IsPPTOn.ite (condition := fun p : (ℕ × ℕ × ℕ) × ℕ => p.2 = 0)
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd ei encNat) (.const 0))
      hfield ((ComputableInPolyTime.const (encIn := ei') (encOut := encNat) 0).isPPTOn)
  have hmain := hbits.bind_with
    (second := fun (p : ℕ × ℕ × ℕ) (b : ℕ) =>
      if b = 0 then (drawField p.1 p.2.1).run else pure 0) hnext
  exact hmain.congr fun p => by simp only [drawNoise, drawRun_bind, apply_ite, drawRun_pure]

set_option maxHeartbeats 600000 in
/-- Sample the ordered pair of prime factors, propagating either sampler exhaustion. -/
theorem isPPTOn_drawModulus :
    IsPPTOn (encProd encUnary encUnary) (encSilentOption (encProd encNat encNat))
      (fun p : ℕ × ℕ => (drawModulus p.1 p.2).run) := by
  let ei := encProd encUnary encUnary
  let en := encSilentOption encNat
  let ep := encProd ei encNat
  let eo := encSilentOption (encProd encNat encNat)
  let ei' := encProd ei en
  let eInP := encProd encUnary (encProd encUnary en)
  have hpPrep : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2, none)) ei eInP :=
    (ComputableInPolyTime.fst encUnary encUnary).prod
      ((ComputableInPolyTime.snd encUnary encUnary).prod (ComputableInPolyTime.const none))
  have hp : IsPPTOn ei en (fun p : ℕ × ℕ => (drawPrime p.1 p.2 none).run) :=
    isPPTOn_drawPrime.preprocess (prepare := fun p : ℕ × ℕ => (p.1, p.2, none)) hpPrep
  have hfirst := ComputableInPolyTime.fst ei encNat
  have hqPrep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, some p.2)) ep eInP :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp hfirst).prod
      (((ComputableInPolyTime.snd encUnary encUnary).comp hfirst).prod
        ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd ei encNat)))
  have hq : IsPPTOn ep en (fun p : (ℕ × ℕ) × ℕ => (drawPrime p.1.1 p.1.2 (some p.2)).run) :=
    isPPTOn_drawPrime.preprocess (prepare := fun p : (ℕ × ℕ) × ℕ =>
      (p.1.1, p.1.2, some p.2)) hqPrep
  have hprev := ComputableInPolyTime.fst ep en
  have hlast : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Option ℕ => p.2.map (p.1.2, ·))
      (encProd ep en) eo :=
    (ComputableInPolyTime.snd ep en).optionMapWithInput
      ((((ComputableInPolyTime.snd ei encNat).comp hprev).comp
        (ComputableInPolyTime.fst (encProd ep en) encNat)).prod
          (ComputableInPolyTime.snd (encProd ep en) encNat))
  have hsome := hq.map_with
    (f := fun (p : (ℕ × ℕ) × ℕ) (n : Option ℕ) => n.map (p.2, ·)) hlast
  have hsPrep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × Option ℕ) × ℕ => (p.1.1, p.2)) (encProd ei' encNat) ep :=
    (((ComputableInPolyTime.fst ei en).comp (ComputableInPolyTime.fst ei' encNat)).prod
      (ComputableInPolyTime.snd ei' encNat))
  have hnext : IsPPTOn ei' eo (fun p : (ℕ × ℕ) × Option ℕ => p.2.elim (pure none) fun a =>
      (fun n => n.map (a, ·)) <$> (drawPrime p.1.1 p.1.2 (some a)).run) :=
    IsPPTOn.optionElim (encOut := eo) (opt := Prod.snd)
      (ComputableInPolyTime.snd ei en)
      ((ComputableInPolyTime.const (encIn := ei') (encOut := eo) none).isPPTOn)
      (hsome.preprocess (prepare := fun (p : ((ℕ × ℕ) × Option ℕ) × ℕ) => (p.1.1, p.2)) hsPrep)
  have hmain := hp.bind_with
    (second := fun (p : ℕ × ℕ) (m : Option ℕ) => m.elim (pure none) fun a =>
      (fun n => n.map (a, ·)) <$> (drawPrime p.1 p.2 (some a)).run) hnext
  refine hmain.congr fun p => ?_
  rw [drawModulus, drawRun_bind]
  apply congrArg ProbComp.eval
  apply congrArg (fun k : Option ℕ → ProbComp (Option (ℕ × ℕ)) =>
    (drawPrime p.1 p.2 none).run >>= k)
  funext m
  cases m with
  | none => rw [drawRun_pure]; rfl
  | some m =>
    dsimp only [Option.elim]
    rw [drawRun_bind, map_eq_bind_pure_comp]
    apply congrArg (fun k : Option ℕ → ProbComp (Option (ℕ × ℕ)) =>
      (drawPrime p.1 p.2 (some m)).run >>= k)
    funext n
    cases n <;> rw [drawRun_pure] <;> rfl

end LevelledHE.Lib.Efficiency

end
