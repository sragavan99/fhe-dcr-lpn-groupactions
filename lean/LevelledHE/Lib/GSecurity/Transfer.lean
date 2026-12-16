module

public import LevelledHE.Defs.G.LevelledHybrids
public import CslibFrontier.Crypto.Game.CloseTo

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open LevelledHE.P2 (QuantumTest)
open scoped ENNReal NNReal

theorem hybridStep_index_le {L J : ℕ} (s : LevelledHybridStep L J) :
    s.index ≤ L * J := by
  cases s with
  | challenge => exact le_rfl
  | pair i j =>
    have hi : L - (i.val + 1) + 1 ≤ L := by omega
    rw [LevelledHybridStep.index]
    calc
      _ ≤ (L - (i.val + 1)) * J + J := Nat.add_le_add_left j.isLt.le _
      _ = (L - (i.val + 1) + 1) * J := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right J hi

theorem hybridStep_of_index {L J k : ℕ} (hk : k ≤ L * J) :
    ∃ s : LevelledHybridStep L J, s.index = k := by
  rcases hk.eq_or_lt with rfl | hk
  · exact ⟨.challenge, rfl⟩
  · have hJ : 0 < J := by by_contra! h; simp [show J = 0 by omega] at hk
    have hq : k / J < L := (Nat.div_lt_iff_lt_mul hJ).2 hk
    have hi : L - (k / J + 1) < L := Nat.sub_lt (Nat.zero_lt_of_lt hq) (Nat.succ_pos _)
    refine ⟨.pair ⟨L - (k / J + 1), hi⟩ ⟨k % J, Nat.mod_lt _ hJ⟩, ?_⟩
    rw [LevelledHybridStep.index, show L - (L - (k / J + 1) + 1) = k / J by omega,
      Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem conditionedSetup_support (F : ActionFamily) {b : ℕ}
    (hs : F.SetupSucceeds b) {o : Option (List Bool)} (ho : o ∈ (F.conditionedSetup b).support) :
    ∃ D : GroupAction b, o = some D.pp ∧ F.ValidDescription D := by
  have hgood : ∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set _),
      o ∈ (ProbComp.eval (F.setup b)).support := by
    obtain ⟨pp, hp⟩ := hs
    exact ⟨some pp, rfl, hp⟩
  rw [ActionFamily.conditionedSetup, OracleComp.totalConditionedSome_of_exists _ hgood,
    OracleComp.conditionedSome, PMF.mem_support_filter_iff] at ho
  cases o with
  | none => exact Bool.noConfusion ho.1
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport b pp).1 ho.2
    have hpp := F.descriptionWord b pp D hD
    exact ⟨D, congrArg some hpp.symm, by simpa [ActionFamily.ValidDescription, hpp]⟩

/-- The acceptance game including the framing and padding applied at the public interface. -/
noncomputable def framedGame (A : QuantumTest) (law : PMF (List Bool)) : Game :=
  law.bind fun word => A.run (QuantumTest.padInput A.inputQubits word)

theorem advantage_eq_framedGame (A : QuantumTest) (P Q : PMF (List Bool)) :
    A.advantage (P.map (QuantumTest.padInput A.inputQubits))
      (Q.map (QuantumTest.padInput A.inputQubits)) =
    Game.advantage (framedGame A P) (framedGame A Q) := by
  simp only [QuantumTest.advantage, framedGame, PMF.bind_map, Function.comp_def]

theorem framedGame_bind {α : Type} (A : QuantumTest) (d : PMF α)
    (f : α → PMF (List Bool)) :
    framedGame A (d.bind f) = d.bind (fun a => framedGame A (f a)) := by
  simp only [framedGame, PMF.bind_bind]

theorem samplingError_nonneg (p : Params) (L : ℕ) : 0 ≤ levelledSamplingError p L := by
  unfold levelledSamplingError actionError
  positivity

theorem advantage_framedGame_le_of_closeTo (A : QuantumTest) {P Q : PMF (List Bool)}
    {ε : ℝ} (hε : 0 ≤ ε) (h : CloseTo P Q (ENNReal.ofReal ε)) :
    (Game.advantage (framedGame A P) (framedGame A Q) : ℝ) ≤ ε := by
  have h' : CloseTo P Q (Real.toNNReal ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε]
    exact h
  have hAdv := Game.advantage_bind_le_of_closeTo h' (fun word =>
    A.run (QuantumTest.padInput A.inputQubits word))
  exact (NNReal.coe_le_coe.mpr hAdv).trans_eq (Real.coe_toNNReal _ hε)

/-- The terminal laws agree and every adjacent advantage is bounded by `hop`.
The endpoint cost includes a sampling error for each of the two messages. -/
theorem twoBitHybrid_bound (A : QuantumTest) (view : Bool → PMF (List Bool))
    (hyb : ℕ → Bool → PMF (List Bool)) (steps : ℕ) {delta hop : ℝ}
    (hdelta : 0 ≤ delta)
    (hfirst : ∀ bit, CloseTo (view bit) (hyb 0 bit) (ENNReal.ofReal delta))
    (hlast : hyb steps false = hyb steps true)
    (hstep : ∀ bit k, k < steps →
      (Game.advantage (framedGame A (hyb k bit)) (framedGame A (hyb (k + 1) bit)) : ℝ) ≤ hop) :
    (Game.advantage (framedGame A (view false)) (framedGame A (view true)) : ℝ) ≤
      2 * delta + 2 * steps * hop := by
  let G := fun bit k => framedGame A (hyb k bit)
  have happ (bit : Bool) :
      (Game.advantage (framedGame A (view bit)) (G bit 0) : ℝ) ≤ delta :=
    advantage_framedGame_le_of_closeTo A hdelta (hfirst bit)
  have hdist (bit : Bool) : (Game.advantage (G bit 0) (G bit steps) : ℝ) ≤ steps * hop := by
    have haux (n : ℕ) (hn : n ≤ steps) :
        (Game.advantage (G bit 0) (G bit n) : ℝ) ≤ n * hop := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := NNReal.coe_le_coe.mpr (Game.advantage_triangle (G bit 0) (G bit n) (G bit (n + 1)))
        simp only [NNReal.coe_add] at h
        rw [Nat.cast_succ, add_mul, one_mul]
        exact h.trans (add_le_add (ih (Nat.le_of_succ_le hn)) (hstep bit n (by omega)))
    exact haux steps le_rfl
  have hpath (bit : Bool) :
      (Game.advantage (framedGame A (view bit)) (G bit steps) : ℝ) ≤ delta + steps * hop := by
    have h := NNReal.coe_le_coe.mpr
      (Game.advantage_triangle (framedGame A (view bit)) (G bit 0) (G bit steps))
    simp only [NNReal.coe_add] at h
    exact h.trans (add_le_add (happ bit) (hdist bit))
  have h := NNReal.coe_le_coe.mpr
    (Game.advantage_triangle (framedGame A (view false)) (G false steps) (framedGame A (view true)))
  have heq : G false steps = G true steps := congrArg (framedGame A) hlast
  rw [Game.advantage_comm (G false steps) (framedGame A (view true)), NNReal.coe_add] at h
  have hTrue := hpath true
  rw [← heq] at hTrue
  linarith only [h, hpath false, hTrue]

theorem avgHybrid_acceptance_close (F : ActionFamily) (p : Params) (L cut : ℕ)
    (hSetup : F.SetupSucceeds p.b) (bit : Bool) (A B : QuantumTest)
    (ddh : (D : GroupAction p.b) → PMF (List Bool))
    (h : ∀ D : GroupAction p.b, F.ValidDescription D →
      |Pr[(ddh D).bind B.run] - P2.levelledAcceptance .framed A
        (levelledHybridLaw p L D cut bit)| ≤ levelledSamplingError p L) :
    (Game.advantage
      (((F.conditionedSetup p.b).bind fun pp =>
        match pp.bind (F.description p.b) with
        | some D => ddh D
        | none => PMF.pure []).bind B.run)
      (framedGame A (levelledAveragedHybrid F p L cut bit)) : ℝ) ≤ levelledSamplingError p L := by
  have hdelta := samplingError_nonneg p L
  unfold levelledAveragedHybrid
  rw [PMF.bind_bind, framedGame_bind]
  apply le_trans (NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_support _
    _ _ (ε := Real.toNNReal (levelledSamplingError p L)) ?_)) (Real.coe_toNNReal _ hdelta).le
  intro desc hdesc
  obtain ⟨D, rfl, hD⟩ := conditionedSetup_support F hSetup hdesc
  simp only [Option.bind_some, show F.description p.b D.pp = some D from hD]
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ hdelta, Game.coe_advantage]
  exact h D hD

/-- The triangle inequality through real and random DDH bounds a single fixed-description hop. -/
theorem hybridHop_le {a b x y delta hardness : ℝ}
    (ha : |x - a| ≤ delta) (hb : |y - b| ≤ delta) (h : |x - y| ≤ hardness) :
    |a - b| ≤ hardness + 2 * delta := by
  have hx := abs_sub_le a x b
  have hy := abs_sub_le x y b
  rw [abs_sub_comm a x] at hx
  linarith only [hx, hy, ha, hb, h]

end LevelledHE.Lib.GSecurity

end
