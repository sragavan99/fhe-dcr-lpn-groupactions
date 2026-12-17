module

public import LevelledHE.Lib.SEInfraAlt.DecPolyTiming
public import LevelledHE.Lib.SEInfraAlt.DecTapeMachine
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Polynomial

private noncomputable def decPolyWithCoins (a : SE.DecPolyInput) :
    ProbComp (SE.DecPolyInput × List ℕ) :=
  (fun c => (a, c)) <$> (seDecTape a.lam).run

private theorem isPPTOn_decPolyWithCoins :
    IsPPTOn SE.encSEDecPolyInput encGivenDecPoly decPolyWithCoins := by
  have h := isPPTOn_seDecTape.preprocess (SE.encSEDecPolyInput_lam_polyTime id')
  exact h.map_with (f := fun a c => (a, c)) (id' (encIn := encGivenDecPoly))

private theorem decPolyWithCoins_supported {a : SE.DecPolyInput} (ha : SE.DecPolyDrawnSupported a)
    {b : SE.DecPolyInput × List ℕ} (hb : b ∈ (ProbComp.eval (decPolyWithCoins a)).support) :
    SE.DecPolySupported b ∧ b.1 = a := by
  rw [decPolyWithCoins, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨coins, hc, rfl⟩ := hb
  exact ⟨⟨ha, seDecTape_supported hc⟩, rfl⟩

private theorem decPolyDrawn_eq (a : SE.DecPolyInput) :
    SE.decPolyDrawn a = (SE.decPolyComputation <$> decPolyWithCoins a) := by
  simp only [SE.decPolyDrawn, seDrawDecCoins_eq, seDrawRun_map, decPolyWithCoins,
    Functor.map_map, SE.decPolyComputation]

/-- The drawn machine samples the whole tape once and applies the given-coin clock. -/
theorem decPolyDrawn_timed :
    ∃ p : Polynomial ℕ, TimedOn SE.encSEDecPolyInput (encList encIntBin) SE.decPolyDrawn
      (fun _ : Unit => {a | SE.DecPolyDrawnSupported a}) (fun _ a => p.eval a.lam) := by
  obtain ⟨p, hp⟩ := exists_seDecPolyDrawn_length_le
  obtain ⟨q, hq⟩ := Efficiency.timedOn_of_isPPTOn (ι := Unit)
    (U := fun _ => {a | SE.DecPolyDrawnSupported a}) (size := fun _ (a : SE.DecPolyInput) => a.lam)
    isPPTOn_decPolyWithCoins ⟨p, fun _ _ ha => hp _ ha⟩
  obtain ⟨r, hr⟩ := decPolyComputation_timed
  have h := Efficiency.timedOn_bind_det (r := fun _ a => r.eval a.lam) hq hr (by
    intro _ a ha b hb
    obtain ⟨hs, hb⟩ := decPolyWithCoins_supported ha hb
    exact ⟨hs, by rw [hb]⟩)
  refine ⟨2 * q + r + 4, ?_⟩
  simp only [eval_add, eval_mul, eval_ofNat]
  exact Efficiency.timedOn_congr h fun a => by
    rw [decPolyDrawn_eq, map_eq_bind_pure_comp]
    rfl

end LevelledHE.Lib.SEInfraAlt

end
