module

public import LevelledHE.Defs.SE.Samplers
public import LevelledHE.Lib.Efficiency.SamplerMachine
import LevelledHE.Sanity.SlotCost
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

theorem seDrawRun_pure {α : Type} (a : α) : (pure a : SE.DrawComp α).run = pure a := by
  simp only [SE.DrawComp.run, cappedRun, OracleComp.interpret_pure]

theorem seDrawRun_bind {α β : Type} (p : SE.DrawComp α) (f : α → SE.DrawComp β) :
    (p >>= f).run = (p.run >>= fun a => (f a).run) := by
  simp only [SE.DrawComp.run, cappedRun, OracleComp.interpret_bind]

theorem seDrawRun_map {α β : Type} (f : α → β) (p : SE.DrawComp α) :
    (f <$> p).run = f <$> p.run := by
  simp only [SE.DrawComp.run, cappedRun, OracleComp.interpret_map]

theorem seDrawRun_mapM {α β : Type} (l : List α) (f : α → SE.DrawComp β) :
    (l.mapM f).run = l.mapM (fun a => (f a).run) := by
  induction l with
  | nil => simp only [List.mapM_nil, seDrawRun_pure]
  | cons a l ih => simp only [List.mapM_cons, seDrawRun_bind, seDrawRun_pure, ih]

/-- The total SE range draw shares Part I's capped field sampler at moduli greater than one. -/
theorem seDrawRange_run (t m : ℕ) :
    (SE.drawRange t m).run = if m ≤ 1 then pure 0 else (drawField t m).run := by
  by_cases hm : m ≤ 1
  · simp only [SE.drawRange, hm, ite_true, seDrawRun_pure]
  · rw [SE.drawRange, ite_eq_right hm, ite_eq_right hm]
    have h : SE.DrawComp.ofPartI (drawField t m) =
        (OracleComp.query (spec := fun _ : SE.SamplerRequest => Option ℕ)
          (.range t m) >>= fun o => pure (o.getD 0)) := rfl
    rw [h]
    simp only [drawField, SE.DrawComp.run, DrawComp.run, cappedRun, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, SE.SamplerRequest.sampler]

/-- The range draw has a strict clock with unary cap parameter and binary modulus. -/
theorem isPPTOn_seDrawRange :
    IsPPTOn (encProd encUnary encNat) encNat (fun p : ℕ × ℕ => (SE.drawRange p.1 p.2).run) := by
  have hc := binary_le' (snd encUnary encNat) (const 1)
  exact (IsPPTOn.cond hc (const (encIn := encProd encUnary encNat) (encOut := encNat) 0).isPPTOn
    Efficiency.isPPTOn_drawField).congr (fun p => by simp only [seDrawRange_run, decide_eq_true_eq])

/-- Draw one capped SE range coin for each modulus in a framed request list. -/
theorem isPPTOn_seDrawRangeList :
    IsPPTOn (encProd encUnary (encList encNat)) (encList encNat)
      (fun p : ℕ × List ℕ => (p.2.mapM (SE.drawRange p.1)).run) := by
  let e := encProd encUnary (encList encNat)
  have hp := id' (encIn := encProd e encNat)
  have hs := isPPTOn_seDrawRange.preprocess (hp.fst'.fst'.prod hp.snd')
  exact (IsPPTOn.mapMWith hs (snd encUnary (encList encNat))).congr
    (fun p => by rw [seDrawRun_mapM])

theorem seDrawRange_mem_lt {t m x : ℕ} (hm : 0 < m)
    (hx : x ∈ (ProbComp.eval (SE.drawRange t m).run).support) : x < m := by
  rw [seDrawRange_run] at hx
  split at hx
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hx
    simpa only [hx] using hm
  · simp only [drawField, Efficiency.drawRun_bind, Efficiency.drawRun_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    exact Sanity.SlotCost.getD_lt_of_mem_field hm (by
      simpa only [DrawComp.run, cappedRun, OracleComp.interpret_query] using ho)

/-- Request order and bounds are preserved in every possible draw outcome. -/
theorem seDrawRangeList_support {t : ℕ} {ms xs : List ℕ} (hm : ∀ m ∈ ms, 0 < m)
    (hx : xs ∈ (ProbComp.eval (ms.mapM (SE.drawRange t)).run).support) :
    List.Forall₂ (· < ·) xs ms := by
  rw [seDrawRun_mapM, ProbComp.mem_support_mapM_iff] at hx
  induction hx with
  | nil => exact .nil
  | @cons m x ms xs hs hrel ih =>
    exact .cons (seDrawRange_mem_lt (hm _ (by simp)) hs)
      (ih fun m hm' => hm m (List.mem_cons_of_mem _ hm'))

end LevelledHE.Lib.SEInfraAlt

end
