module

public import LevelledHE.Lib.GSecurity.Sampling
public import LevelledHE.Lib.GSecurity.View

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Probability LevelledHE.G
open scoped ENNReal

/-- The raw version of the two typed pairs carried by a DDH injection. -/
def encodeHybridInput {b L J : ℕ} (D : GroupAction b)
    (s : LevelledHybridInput L J D.Point) : LevelledHybridInput L J (List Bool) :=
  ⟨s.step, encodePointPair D s.levelPoints, encodePointPair D s.challengePoints⟩

noncomputable def hybridSampleLevel {X : Type} {L J : ℕ} (M : LevelledActions X)
    (injection : Option (LevelledHybridInput L J X)) (i : Fin (L + 1)) :
    ProbComp (ℕ × P2.PointPair X) :=
  match injection with
  | some supplied =>
    if i = supplied.step.targetLevel then pure (0, supplied.levelPoints) else M.level
  | none => M.level

noncomputable def hybridSamplePair {X : Type} {L J : ℕ} (M : LevelledActions X)
    (injection : Option (LevelledHybridInput L J X)) (cut : ℕ) (step : LevelledHybridStep L J)
    (message : Bool) (publicPoints : P2.PointPair X) : ProbComp (P2.PointPair X) := do
  if step.index < cut then
    let x ← M.point
    let y ← M.point
    pure (x, y)
  else
    match injection.filter (fun supplied => decide (supplied.step = step)) with
    | some supplied =>
      let y ← M.act (P2.bitNat message % M.order) supplied.challengePoints.2
      pure (supplied.challengePoints.1, y)
    | none => M.pair publicPoints message

theorem sampleLevelledHybrid_parts {X : Type} (p : Params) (L : ℕ)
    (M : LevelledActions X) (pp : List Bool) (encode : X → List Bool) (cut : ℕ) (bit : Bool)
    (inj : Option (LevelledHybridInput L p.dictionaryList.length X)) :
    sampleLevelledHybrid p L M pp encode cut bit inj = (do
      let levels ← OracleComp.pi (hybridSampleLevel M inj)
      let pairs ← OracleComp.pi fun i : Fin L =>
        OracleComp.pi fun j : Fin p.dictionaryList.length =>
          hybridSamplePair M inj cut (.pair i j) (monomialBit (levels i.castSucc).1
            (p.dictionaryList.get j)) (levels i.succ).2
      let challenge ← hybridSamplePair M inj cut .challenge bit (levels 0).2
      let key : LevelledKeyData L p.dictionaryList.length X := ⟨fun i => (levels i).2, pairs⟩
      pure (quantumINDCPAWord (levelledPublicKeyWord pp encode (key.levels 0))
        (levelledEvalKeyWord pp encode key) (encode challenge.1 ++ encode challenge.2))) := by
  simp only [sampleLevelledHybrid]
  apply congrArg₂ Bind.bind
  · apply congrArg OracleComp.pi
    funext i
    cases inj with
    | none => rfl
    | some supplied =>
      by_cases hi : i = supplied.step.targetLevel <;> simp [hybridSampleLevel, hi]
  · funext levels
    apply congrArg₂ Bind.bind
    · apply congrArg OracleComp.pi
      funext i
      apply congrArg OracleComp.pi
      funext j
      simp only [hybridSamplePair]
      by_cases h : (LevelledHybridStep.pair i j).index < cut
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        cases inj.filter (fun supplied => decide (supplied.step = .pair i j)) <;> rfl
    · funext pairs
      apply congrArg₂ Bind.bind
      · simp only [hybridSamplePair]
        by_cases h : (LevelledHybridStep.challenge (L := L) (J := p.dictionaryList.length)).index < cut
        · simp only [h, ite_true]
        · simp only [h, ite_false]
          cases inj.filter (fun supplied => decide (supplied.step = .challenge)) <;> rfl
      · rfl

private theorem closeTo_bind_sameOutput {X Y Z : Type} {p : PMF X} {q : PMF Y}
    {source : Y → X} {f : X → PMF Z} {g : Y → PMF Z} {ε δ : ℝ≥0∞}
    (h : CloseTo p (q.map source) ε)
    (hcont : ∀ y ∈ q.support, CloseTo (f (source y)) (g y) δ) :
    CloseTo (p.bind f) (q.bind g) (ε + δ) := by
  simpa only [PMF.map_id] using
    (closeTo_bind_encoded (result := id) h (by simpa only [PMF.map_id] using hcont))

private theorem closeTo_hybridSampleLevel {b L J : ℕ} (F : ActionFamily) (D : GroupAction b)
    (hAct : ActBound F.act D) (inj : Option (LevelledHybridInput L J D.Point)) (i : Fin (L + 1)) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (hybridSampleLevel M (inj.map (encodeHybridInput D)) i))
      ((ProbComp.eval (hybridSampleLevel (LevelledActions.exact D) inj i)).map
        fun (a, xy) => (a, encodePointPair D xy)) (4 * ENNReal.ofReal (actionError b)) := by
  dsimp only
  cases inj with
  | none => exact cappedLevel_closeTo_exact F D hAct
  | some supplied =>
    by_cases hi : i = supplied.step.targetLevel
    · simp only [hybridSampleLevel, Option.map_some, encodeHybridInput, hi, ite_true,
        ProbComp.eval_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · simpa only [hybridSampleLevel, Option.map_some, encodeHybridInput, hi, ite_false]
        using cappedLevel_closeTo_exact F D hAct

private theorem closeTo_uniformPointPair {b : ℕ} (F : ActionFamily) (D : GroupAction b)
    (hAct : ActBound F.act D) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    let I := LevelledActions.exact D
    CloseTo (ProbComp.eval (do let x ← M.point; let y ← M.point; pure (x, y)))
      ((ProbComp.eval (do let x ← I.point; let y ← I.point; pure (x, y))).map
        (encodePointPair D)) (4 * ENNReal.ofReal (actionError b)) := by
  dsimp only
  let ε := ENNReal.ofReal (actionError b)
  rw [show (4 : ℝ≥0∞) * ε = 2 * ε + 2 * ε by ring]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  apply closeTo_bind_encoded (cappedPoint_closeTo_exact F D hAct)
  intro x _
  have h := (cappedPoint_closeTo_exact F D hAct).map (D.pointWord x, ·)
  simpa only [PMF.map_comp, PMF.map, Function.comp_def, encodePointPair, PMF.bind_bind,
    PMF.pure_bind] using h

private theorem closeTo_hybridSamplePair {b L J : ℕ} (F : ActionFamily) (D : GroupAction b)
    (hAct : ActBound F.act D) (inj : Option (LevelledHybridInput L J D.Point))
    (cut : ℕ) (step : LevelledHybridStep L J) (message : Bool) (xy : P2.PointPair D.Point) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (hybridSamplePair M (inj.map (encodeHybridInput D))
      cut step message (encodePointPair D xy)))
      ((ProbComp.eval (hybridSamplePair (LevelledActions.exact D) inj
        cut step message xy)).map (encodePointPair D)) (4 * ENNReal.ofReal (actionError b)) := by
  dsimp only
  let ε := ENNReal.ofReal (actionError b)
  have ordinary := (cappedPair_closeTo_exact F D hAct xy message).mono <|
    show (3 : ℝ≥0∞) * ε ≤ 4 * ε from
      mul_le_mul_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) ε
  by_cases hcut : step.index < cut
  · simpa only [hybridSamplePair, hcut, ite_true] using closeTo_uniformPointPair F D hAct
  · cases inj with
    | none => simpa only [hybridSamplePair, hcut, ite_false, Option.map_none, Option.filter_none]
        using ordinary
    | some supplied =>
      by_cases hstep : supplied.step = step
      · have h := (cappedAct_closeTo_exact F D hAct (P2.bitNat message % D.order)
          (Nat.mod_lt _ D.orderPrime.pos) supplied.challengePoints.2).map
            (D.pointWord supplied.challengePoints.1, ·)
        have h' := h.mono (show ε ≤ 4 * ε from
          (one_mul ε).symm.trans_le (mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 4) ε))
        simpa only [hybridSamplePair, hcut, ite_false, Option.map_some, encodeHybridInput,
          hstep, decide_true, Option.filter_some, ite_true, cappedLevelledActions,
          LevelledActions.exact, encodePointPair, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, PMF.pure_map, PMF.map, Function.comp_def] using h'
      · simpa only [hybridSamplePair, hcut, ite_false, Option.map_some, encodeHybridInput,
          hstep, decide_false, Option.filter_some, Bool.false_eq_true, ite_false] using ordinary

/-- Replacing all capped calls by ideal draws and actions costs at most the shared sampling
allowance. Any injected DDH pairs are supplied in canonical encodings. -/
theorem cappedHybrid_closeTo_exact (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hAct : ActBound F.act D)
    (cut : ℕ) (bit : Bool) (inj : Option (LevelledHybridInput L p.dictionaryList.length D.Point))
    (hJ : p.dictionaryList.length = p.J) :
    let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (sampleLevelledHybrid p L M D.pp id cut bit (inj.map (encodeHybridInput D))))
      (ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D) D.pp D.pointWord cut bit inj))
      (ENNReal.ofReal (levelledSamplingError p L)) := by
  dsimp only
  rw [sampleLevelledHybrid_parts, sampleLevelledHybrid_parts]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  let ε := ENNReal.ofReal (actionError p.b)
  let J := p.dictionaryList.length
  have htotal : ((L + 1 : ℕ) : ℝ≥0∞) * (4 * ε) +
      ((L : ℝ≥0∞) * ((J : ℝ≥0∞) * (4 * ε)) + 4 * ε) ≤
      ENNReal.ofReal (levelledSamplingError p L) := by
    rw [levelledSamplingError, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    change _ ≤ (levelledSamplingCalls p L 1 : ℝ≥0∞) * ε
    have hcount : (L + 1) * 4 + (L * (J * 4) + 4) ≤ levelledSamplingCalls p L 1 := by
      unfold levelledSamplingCalls
      rw [← hJ]
      change _ ≤ 4 * ((L + 1) * (J + 1) + 1)
      rw [show L * (J * 4) = 4 * (L * J) by ring]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    calc
      _ = (((L + 1) * 4 + (L * (J * 4) + 4) : ℕ) : ℝ≥0∞) * ε := by
        push_cast
        ring
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast hcount :
        (((L + 1) * 4 + (L * (J * 4) + 4) : ℕ) : ℝ≥0∞) ≤ levelledSamplingCalls p L 1) ε
  let encLevel : ℕ × P2.PointPair D.Point → ℕ × P2.PointPair (List Bool) :=
    fun (a, xy) => (a, encodePointPair D xy)
  have hlevels := closeTo_eval_pi_encoded
    (ε := 4 * ε) (encode := fun _ => encLevel)
    (fun i : Fin (L + 1) => closeTo_hybridSampleLevel F D hAct inj i)
  apply CloseTo.mono _ htotal
  apply closeTo_bind_sameOutput hlevels
  intro levels _
  have hrow (i : Fin L) :=
    closeTo_eval_pi_encoded (k := J) (X := fun _ => P2.PointPair (List Bool))
      (Y := fun _ => P2.PointPair D.Point) (ε := 4 * ε) (encode := fun _ => encodePointPair D)
      (fun j : Fin J => closeTo_hybridSamplePair F D hAct inj cut (.pair i j)
        (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)) (levels i.succ).2)
  have hpairs := closeTo_eval_pi_encoded (k := L)
    (X := fun _ => Fin J → P2.PointPair (List Bool)) (Y := fun _ => Fin J → P2.PointPair D.Point)
    (ε := (J : ℝ≥0∞) * (4 * ε)) (encode := fun _ pairs j => encodePointPair D (pairs j)) hrow
  apply closeTo_bind_sameOutput hpairs
  intro pairs _
  have hchallenge := closeTo_hybridSamplePair F D hAct inj cut .challenge bit (levels 0).2
  rw [← add_zero (a := 4 * ε)]
  apply closeTo_bind_sameOutput hchallenge
  intro challenge _
  simp only [id_eq]
  exact CloseTo.refl _

theorem publishedView_closeTo_initialHybrid (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    (bit : Bool) (hJ : p.dictionaryList.length = p.J) :
    CloseTo (levelledINDCPALawWithDescription F p L D.pp bit)
      (levelledHybridLaw p L D 0 bit) (ENNReal.ofReal (levelledSamplingError p L)) := by
  rw [publishedView_eq_cappedHybrid F p L D hD]
  exact cappedHybrid_closeTo_exact F p L D hAct 0 bit none hJ

end LevelledHE.Lib.GSecurity

end
