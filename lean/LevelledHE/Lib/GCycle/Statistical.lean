module

public import LevelledHE.Lib.GCycle.Comparison
public import LevelledHE.Lib.GSecurity.Transfer

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Crypto Cslib.Probability Cslib.Encoding
open scoped ENNReal NNReal

private theorem closeTo_bind_eq_off {X Y : Type} (μ : PMF X) {f g : X → PMF Y}
    (bad : Set X) (h : ∀ x ∈ μ.support, x ∉ bad → f x = g x) :
    CloseTo (μ.bind f) (μ.bind g) (μ.toOuterMeasure bad) := by
  classical
  intro event
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  apply tsum_le_tsum
  intro x
  by_cases hx : x ∈ μ.support
  · by_cases hbad : x ∈ bad
    · simp only [Set.indicator_of_mem hbad]
      exact (mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)).trans (le_add_of_nonneg_left (by positivity))
    · simp [Set.indicator_of_notMem hbad, h x hx hbad]
  · have hz := (μ.apply_eq_zero_iff x).mpr hx
    simp [hz]

private theorem closedCycleAt_publish_bind (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (bit : Bool) :
    (ProbComp.eval (closedCycleAt D (fun j => p.grid.dictionaryList.get j) bit)).bind
        (closedCyclePublish F p) =
      (ProbComp.eval (BitString.sampleList (F.tapeBits p.b))).bind (fun tape =>
        (ProbComp.eval (closedCycleAt D (fun j => p.grid.dictionaryList.get j) bit)).map
          (cyclePublishAtTape F p tape)) := by
  rw [funext (closedCyclePublish_eq F p)]
  exact PMF.bind_comm _ _ _

/-- At a fixed description, compare the joint view by sharing the tape and replacing the
capped actor draws by exact uniform actors. -/
theorem closeTo_atDescription {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (hcoh : CohBound F.coh (F.tapeBits p.b) D) (bit : Bool) :
    CloseTo ((closedKeyAfterSetup F p (some D.pp)).bind (closedChallengeAfterKey F p bit))
      ((ProbComp.eval (closedCycleAt D (fun j => p.grid.dictionaryList.get j) bit)).bind
        (closedCyclePublish F p))
      ((p.grid.dictionaryList.length + 4 : ℕ) * ENNReal.ofReal (actionError p.b)) := by
  classical
  let law := ProbComp.eval (BitString.sampleList (F.tapeBits p.b))
  let real (tape : List Bool) := (ProbComp.eval (closedKeyAtTape F p D tape)).bind
    (fun key => closedChallengeAfterKey F p bit (some key))
  let exactView (tape : List Bool) := (ProbComp.eval (closedCycleAt D (fun j => p.grid.dictionaryList.get j) bit)).map
    (cyclePublishAtTape F p tape)
  let bad : Set (List Bool) := {tape | ¬ (F.coh (D.pp, tape)).GoodFor D}
  let mix (tape : List Bool) := if tape ∈ bad then real tape else exactView tape
  let ε := ENNReal.ofReal (actionError p.b)
  rw [closedKeyAfterSetup, Option.bind_some, hD, PMF.bind_bind, closedCycleAt_publish_bind]
  simp only [PMF.bind_map]
  change CloseTo (law.bind real) (law.bind exactView) _
  have hbound : CloseTo (law.bind real) (law.bind mix) ((p.grid.dictionaryList.length + 3 : ℕ) * ε) := by
    apply CloseTo.bind_right
    intro tape ht
    by_cases hbad : tape ∈ bad
    · rw [show mix tape = real tape from ite_eq_left hbad]
      exact CloseTo.mono (CloseTo.refl _) bot_le
    · rw [show mix tape = exactView tape from ite_eq_right hbad]
      have hgood : (F.coh (D.pp, tape)).GoodFor D := by simpa [bad] using hbad
      have hlen := BitString.length_of_mem_support_uniformList
        (by simpa only [law, BitString.eval_sampleList] using ht)
      change CloseTo ((ProbComp.eval (closedKeyAtTape F p D tape)).bind
        (fun key => closedChallengeAfterKey F p bit (some key))) (exactView tape) _
      rw [closedChallengeAtTape_eq hD tape hlen]
      have hdraw := Lib.GSecurity.drawActor_closeTo_uniform D
      have h := (cycleActors_closeTo p.grid.dictionaryList.length hdraw).map (cycleTapeWord F p D tape bit)
      rw [cycleActors_map, PMF.map_comp] at h
      have hview : exactView tape =
          (cycleActors p.grid.dictionaryList.length (PMF.uniformOfFintype D.Group)).map
            (cyclePublishAtTape F p tape ∘ cycleExactWord p D bit) := by
        simp only [exactView, closedCycleAt_eq, PMF.map_comp]
      rw [hview]
      have hword : (cyclePublishAtTape F p tape ∘ cycleExactWord p D bit) =
          (cycleTapeWord F p D tape bit ∘ fun z : D.Group × D.Group ×
            (Fin p.grid.dictionaryList.length → D.Group) × D.Group =>
            (z.1.val, z.2.1.val, fun j => (z.2.2.1 j).val, z.2.2.2.val)) := by
        funext z
        exact (cycleTapeWord_exact hD tape hgood bit z.1 z.2.1 z.2.2.1 z.2.2.2).symm
      rw [hword]
      exact h
  have hbad := closeTo_bind_eq_off law bad (f := mix) (g := exactView) (fun t _ h => ite_eq_right h)
  have hbad' : law.toOuterMeasure bad ≤ ε :=
    (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _)
      (actionError_nonneg _)).mpr hcoh
  have hsum :
      ((p.grid.dictionaryList.length + 3 : ℕ) : ℝ≥0∞) * ε + ε =
        ((p.grid.dictionaryList.length + 4 : ℕ) : ℝ≥0∞) * ε := by
    calc
      _ = ((((p.grid.dictionaryList.length + 3 : ℕ) : ℝ≥0∞)) + 1) * ε := by
        rw [add_mul, one_mul]
      _ = _ := congrArg (· * ε) (Nat.cast_succ (R := ℝ≥0∞) (p.grid.dictionaryList.length + 3)).symm
  exact hsum ▸ CloseTo.trans hbound (CloseTo.mono hbad hbad')

private theorem actionError_ennreal (b : ℕ) :
    ENNReal.ofReal (actionError b) = ((2 : ℝ≥0∞) ^ (b ^ 2))⁻¹ := by
  rw [actionError, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

private theorem cast_cycleError (k b : ℕ) :
    (((k : ℝ≥0) / (2 : ℝ≥0) ^ (b ^ 2) : ℝ≥0) : ℝ≥0∞) =
      (k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (b ^ 2))⁻¹ := by
  rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
    ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_natCast, div_eq_mul_inv]

private theorem cycleError_le_cast (k b : ℕ) :
    (k : ℝ≥0∞) * ENNReal.ofReal (actionError b) ≤
      (((k : ℝ≥0) / (2 : ℝ≥0) ^ (b ^ 2) : ℝ≥0) : ℝ≥0∞) := by
  rw [actionError_ennreal, cast_cycleError]

private noncomputable def cycleOfLookup {X : Type*} {Y : Type} (lookup : Option X) (ideal : X → PMF Y)
    (default : Y) : PMF Y :=
  match lookup with | none => PMF.pure default | some v => ideal v

private theorem cycleOfLookup_some {X : Type*} {Y : Type} {lookup : Option X} {entry : X}
    (h : lookup = some entry) (ideal : X → PMF Y) (default : Y) :
    cycleOfLookup lookup ideal default = ideal entry := by
  cases h
  rfl

private noncomputable def cycleAfterSetup (F : ActionFamily) (p : Params) (bit : Bool)
    (o : Option (List Bool)) : PMF (List Bool) :=
  cycleOfLookup (o.bind (F.description p.b))
    (fun D => ProbComp.eval (closedCycleAt D p.grid.dictionaryList.get bit)) []

private theorem closedCycleGame_eq_afterSetup (F : ActionFamily) (p : Params) (bit : Bool) :
    closedCycleGame F p bit = (F.conditionedSetup p.b).bind (cycleAfterSetup F p bit) := by
  unfold closedCycleGame
  apply congrArg (F.conditionedSetup p.b).bind
  funext o
  unfold cycleAfterSetup cycleOfLookup
  cases (o.bind (F.description p.b)) <;> rfl

private theorem cycleAfterSetup_some {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (bit : Bool) :
    cycleAfterSetup F p bit (some D.pp) =
      ProbComp.eval (closedCycleAt D p.grid.dictionaryList.get bit) :=
  @cycleOfLookup_some (GroupAction p.b) (List Bool) ((some D.pp).bind (F.description p.b))
    D hD (fun D' => ProbComp.eval (closedCycleAt D' p.grid.dictionaryList.get bit)) []

private theorem get_eta {X : Type} (word : List X) :
    (fun j : Fin word.length => word.get j) = word.get := rfl

private theorem closeTo_afterSetup {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (hcoh : CohBound F.coh (F.tapeBits p.b) D) (bit : Bool) :
    CloseTo ((closedKeyAfterSetup F p (some D.pp)).bind (closedChallengeAfterKey F p bit))
      ((cycleAfterSetup F p bit (some D.pp)).bind (closedCyclePublish F p))
      ((p.grid.dictionaryList.length + 4 : ℕ) * ENNReal.ofReal (actionError p.b)) := by
  rw [@cycleAfterSetup_some F p D hD bit]
  have h := @closeTo_atDescription F p D hD hcoh bit
  rw [get_eta] at h
  exact h

private theorem closedConditioned_closeTo_ideal_aux (F : ActionFamily)
    (p : Params) (hs : F.SetupSucceeds p.b)
    (hcoh : ∀ D : GroupAction p.b, F.ValidDescription D → CohBound F.coh (F.tapeBits p.b) D)
    (bit : Bool) :
    CloseTo (closedConditionedINDCPA F p bit)
      ((closedCycleGame F p bit).bind (closedCyclePublish F p))
      ((p.grid.dictionaryList.length + 4 : ℕ) * ENNReal.ofReal (actionError p.b)) := by
  rw [closedConditionedINDCPA_eq F p hs, closedCycleGame_eq_afterSetup, PMF.bind_bind]
  apply CloseTo.bind_right
  intro o ho
  obtain ⟨D, rfl, hD⟩ := Lib.GSecurity.conditionedSetup_support F hs ho
  exact @closeTo_afterSetup F p D hD (hcoh D hD) bit

theorem closedConditioned_closeTo_ideal (F : ActionFamily) (p : Params) (hs : F.SetupSucceeds p.b)
    (hcoh : ∀ D : GroupAction p.b, F.ValidDescription D → CohBound F.coh (F.tapeBits p.b) D)
    (hJ : p.grid.dictionaryList.length = p.J) (bit : Bool) :
    CloseTo (closedConditionedINDCPA F p bit)
      ((closedCycleGame F p bit).bind (closedCyclePublish F p)) (closedCycleSamplingError p) := by
  have h := closedConditioned_closeTo_ideal_aux F p hs hcoh bit
  apply CloseTo.mono h
  change _ ≤ ((((p.J + 4 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (p.b ^ 2) : ℝ≥0) : ℝ≥0∞)
  rw [hJ]
  exact cycleError_le_cast (p.J + 4) p.b

theorem conditioned_advantage_near_ideal (A : P2.QuantumTest)
    (conditioned ideal : Bool → PMF (List Bool)) (ε : ℝ≥0)
    (h : ∀ bit, CloseTo (conditioned bit) (ideal bit) ε) :
    let pad := P2.QuantumTest.padInput A.inputQubits
    let advantage := fun (law : Bool → PMF (List Bool)) =>
      A.advantage ((law true).map pad) ((law false).map pad)
    |(advantage conditioned : ℝ) - (advantage ideal : ℝ)| ≤ 2 * ε := by
  dsimp only
  let run (w : List Bool) := A.run (P2.QuantumTest.padInput A.inputQubits w)
  let g (law : Bool → PMF (List Bool)) (bit : Bool) := (law bit).bind run
  have ht (bit : Bool) : |(Game.succProbability (g conditioned bit) : ℝ) -
      Game.succProbability (g ideal bit)| ≤ (ε : ℝ) := by
    rw [← Game.coe_advantage]
    exact NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_closeTo (h bit) run)
  simp only [P2.QuantumTest.advantage, PMF.bind_map]
  change |(Game.advantage (g conditioned true) (g conditioned false) : ℝ) -
    Game.advantage (g ideal true) (g ideal false)| ≤ _
  simp only [Game.coe_advantage]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show (Game.succProbability (g conditioned true) : ℝ) -
    Game.succProbability (g conditioned false) -
      (Game.succProbability (g ideal true) - Game.succProbability (g ideal false)) =
    (Game.succProbability (g conditioned true) - Game.succProbability (g ideal true)) -
      (Game.succProbability (g conditioned false) - Game.succProbability (g ideal false)) by ring]
  exact (abs_sub _ _).trans (by linarith only [ht true, ht false])

end LevelledHE.Lib.GCycle

end
