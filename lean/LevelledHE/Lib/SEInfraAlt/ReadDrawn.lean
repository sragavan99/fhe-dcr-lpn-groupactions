module

public import LevelledHE.Lib.SEInfraAlt.ReadTiming
public import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Sanity.Chain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import Cslib.Foundations.Control.Monad.IsMonadHom.List

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

private def readTape (a : SE.ReadInput) : SE.DrawComp (List ℕ) :=
  let π := (SE.params a.lam).toTransitionParams
  (List.range π.ell).mapM fun _ => SE.drawRange π.t a.r

private theorem readTape_eq_replicate (a : SE.ReadInput) :
    readTape a =
      (List.replicate (SE.params a.lam).ell a.r).mapM (SE.drawRange (SE.params a.lam).t) := by
  have h := List.mapM_map (m := SE.DrawComp) (l := List.range (SE.params a.lam).ell)
    (f := fun _ => a.r) (g := SE.drawRange (SE.params a.lam).t)
  rw [List.map_const', List.length_range] at h
  exact h.symm

private noncomputable def readWithCoins (a : SE.ReadInput) :
    ProbComp (SE.ReadInput × List ℕ) :=
  (fun c => (a, c)) <$> (readTape a).run

private theorem isPPTOn_readWithCoins :
    IsPPTOn SE.encSEReadInput encGivenRead readWithCoins := by
  have hlam := SE.encSEReadInput_lam_polyTime id'
  have hr := SE.encSEReadInput_r_polyTime id'
  have h := isPPTOn_seDrawRangeList.preprocess
    ((readParamsT_unary.comp hlam).prod (replicate (readParamsEll_unary.comp hlam) hr))
  refine (h.map_with (f := fun (a : SE.ReadInput) c => (a, c))
    (id' (encIn := encGivenRead))).congr fun a => ?_
  simp only [readWithCoins, readTape_eq_replicate, Function.comp_apply]

private theorem readWithCoins_supported {a : SE.ReadInput} (ha : SE.ReadDrawnSupported a)
    {b : SE.ReadInput × List ℕ} (hb : b ∈ (ProbComp.eval (readWithCoins a)).support) :
    SE.ReadSupported b ∧ b.1 = a := by
  rw [readWithCoins, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨coins, hc, rfl⟩ := hb
  rw [readTape_eq_replicate] at hc
  have hr : 0 < a.r := (SEParams.prime_mem_R_atV (logLam a.lam) ha.2.2.2.2).1.pos
  have hrel := seDrawRangeList_support (fun _ hm => (List.mem_replicate.mp hm).2 ▸ hr) hc
  have hn := hrel.length_eq
  refine ⟨⟨ha, hn.trans List.length_replicate, ?_⟩, rfl⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' := hn ▸ hi
  simpa only [List.getElem_replicate] using Sanity.Chain.forall₂_getElem hrel i hi hi'

private theorem readDrawn_eq (a : SE.ReadInput) :
    SE.readDrawn a = (SE.readComputation <$> readWithCoins a) := by
  let π := (SE.params a.lam).toTransitionParams
  change (SE.readCoefficients π a <$> (do
    let vals ← readTape a
    pure (SE.readCoinsOf π a.r vals))).run =
      (SE.readComputation <$> readWithCoins a)
  simp only [readWithCoins, seDrawRun_map,
    SE.readComputation, Functor.map_map, bind_pure_comp, π]

/-- The randomized read draws the single tape in bit order, then runs the given-coin machine. -/
theorem readDrawn_timed :
    ∃ p : Polynomial ℕ, TimedOn SE.encSEReadInput (encList encIntBin) SE.readDrawn
      (fun _ : Unit => {a | SE.ReadDrawnSupported a}) (fun _ a => p.eval a.lam) := by
  obtain ⟨p, hp⟩ := exists_readDrawn_length_le
  obtain ⟨q, hq⟩ := Efficiency.timedOn_of_isPPTOn (ι := Unit)
    (U := fun _ => {a | SE.ReadDrawnSupported a}) (size := fun _ (a : SE.ReadInput) => a.lam)
    isPPTOn_readWithCoins ⟨p, fun _ _ ha => hp _ ha⟩
  obtain ⟨r, hr⟩ := readComputation_timed
  have h := Efficiency.timedOn_bind_det (r := fun _ a => r.eval a.lam) hq hr (by
    intro _ a ha b hb
    obtain ⟨hs, hb⟩ := readWithCoins_supported ha hb
    exact ⟨hs, by rw [hb]⟩)
  refine ⟨2 * q + r + 4, ?_⟩
  simp only [eval_add, eval_mul, eval_ofNat]
  exact Efficiency.timedOn_congr h fun a => by
    rw [readDrawn_eq, map_eq_bind_pure_comp]
    rfl

end LevelledHE.Lib.SEInfraAlt

end
