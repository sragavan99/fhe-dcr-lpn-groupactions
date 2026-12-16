module

public import LevelledHE.Lib.Efficiency.Timing
public import LevelledHE.Lib.Efficiency.SamplerMachine
public import LevelledHE.Defs.SlotCost
import LevelledHE.Sanity.SlotCost

/-! Compose the capped coin draws with the same deterministic computation used for given coins. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

noncomputable def readWithCoins (S : LevelledSetup) :
    (ℕ × TransitionData × ℕ × List ℕ) → ProbComp (ℕ × TransitionData × ℕ × List ℕ × List ℕ) :=
  fun ⟨lam, d, r, ω⟩ =>
    (fun c => (lam, d, r, ω, c)) <$> (drawReadCoins (S.tp lam) r).run

noncomputable def decPolyWithCoins (S : LevelledSetup) (a : ℕ × TransitionData × ℕ) :
    ProbComp (ℕ × TransitionData × ℕ × List ℕ) :=
  (fun c => (a.1, a.2.1, a.2.2, c)) <$> (drawDecCoinList (S.tp a.1)).run

noncomputable def slotWithCoins (S : LevelledSetup) (a : ℕ × TransitionData × SlotGate) :
    ProbComp (ℕ × TransitionData × SlotGate × List ℕ × List ℕ) :=
  (fun c => (a.1, a.2.1, a.2.2, c.1, c.2)) <$> (drawSlotCoinLists (S.tp a.1) a.2.2).run

theorem timedOn_readDrawn_of_given (S : LevelledSetup) (p q : Polynomial ℕ)
    (hdraw : TimedOn encReadDrawnInput encReadInput (readWithCoins S) S.ReadDrawnSupported
      (fun _ a => p.eval a.1))
    (hgiven : DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
      (fun _ a => q.eval a.1)) :
    TimedOn encReadDrawnInput encIntLists S.readDrawn S.ReadDrawnSupported
      (fun _ a => (2 * p + q + 4).eval a.1) := by
  have h := timedOn_bind_det (r := fun _ a => q.eval a.1) hdraw hgiven (by
    rintro ⟨⟩ ⟨lam, d, r, ω⟩ ha b hb
    rw [readWithCoins, ProbComp.eval_map] at hb
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact ⟨Sanity.SlotCost.readDrawn_outcome S lam d r ω ha c hc, le_rfl⟩)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact timedOn_congr h fun ⟨lam, d, r, ω⟩ => by
    rw [LevelledSetup.readDrawn, drawRun_bind, readWithCoins, bind_map_left]
    simp only [drawRun_pure]

theorem timedOn_decPolyDrawn_of_given (S : LevelledSetup) (p q : Polynomial ℕ)
    (hdraw : TimedOn encDecPolyDrawnInput encDecPolyInput (decPolyWithCoins S)
      S.DecPolyDrawnSupported (fun _ a => p.eval a.1))
    (hgiven : DetTimedOn encDecPolyInput (encList encIntBin) S.decPolyComputation
      S.DecPolySupported (fun _ a => q.eval a.1)) :
    TimedOn encDecPolyDrawnInput (encList encIntBin) S.decPolyDrawn S.DecPolyDrawnSupported
      (fun _ a => (2 * p + q + 4).eval a.1) := by
  have h := timedOn_bind_det (r := fun _ a => q.eval a.1) hdraw hgiven (by
    intro _ a ha b hb
    rw [decPolyWithCoins, ProbComp.eval_map] at hb
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact ⟨Sanity.SlotCost.decPolyDrawn_outcome S a ha c hc, le_rfl⟩)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact timedOn_congr h fun ⟨lam, d, c⟩ => by
    rw [LevelledSetup.decPolyDrawn, drawRun_bind, decPolyWithCoins, bind_map_left]
    simp only [drawRun_pure]

theorem timedOn_slotDrawn_of_given (S : LevelledSetup) (p q : Polynomial ℕ)
    (hdraw : TimedOn encSlotDrawnInput encSlotInput (slotWithCoins S)
      S.SlotDrawnSupported (fun _ a => p.eval a.1))
    (hgiven : DetTimedOn encSlotInput encNat S.slotComputation S.SlotSupported
      (fun _ a => q.eval a.1)) :
    TimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => (2 * p + q + 4).eval a.1) := by
  have h := timedOn_bind_det (r := fun _ a => q.eval a.1) hdraw hgiven (by
    intro _ a ha b hb
    rw [slotWithCoins, ProbComp.eval_map] at hb
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact ⟨Sanity.SlotCost.slotDrawn_outcome S a ha c hc, le_rfl⟩)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact timedOn_congr h fun ⟨lam, d, gate⟩ => by
    rw [LevelledSetup.slotDrawn, drawRun_bind, slotWithCoins, bind_map_left]
    simp only [drawRun_pure]

end LevelledHE.Lib.Efficiency

end
