module

public import LevelledHE.Lib.GCycle.Codec
public import CslibFrontier.Probability.Uniform

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Probability Cslib.Crypto

theorem readClosedCycle_fields (pp x y pairs challenge : List Bool)
    (width count : ℕ) (hx : x.length = width) (hy : y.length = width)
    (hp : pairs.length = count * (2 * width)) :
    readClosedCycle pp.length width count (pp ++ x ++ y ++ pairs ++ challenge) =
      ⟨pp, (x, y), pairs, challenge⟩ := by
  have hwidth : pp.length + width = (pp ++ x).length := by rw [List.length_append, hx]
  have hwidth' : pp.length + 2 * width = (pp ++ x ++ y).length := by
    rw [List.length_append, List.length_append, hx, hy, two_mul, Nat.add_assoc]
  have hwidth'' : pp.length + 2 * width + count * (2 * width) =
      (pp ++ x ++ y ++ pairs).length := by rw [hwidth', List.length_append (as := pp ++ x ++ y) (bs := pairs), hp]
  have hpp : (pp ++ x ++ y ++ pairs ++ challenge).take pp.length = pp := by
    simp only [List.append_assoc, List.take_left]
  have hxs : ((pp ++ x ++ y ++ pairs ++ challenge).drop pp.length).take width = x := by
    rw [← hx]
    simp only [List.append_assoc, List.drop_left, List.take_left]
  have hys : ((pp ++ x ++ y ++ pairs ++ challenge).drop (pp.length + width)).take width = y := by
    rw [hwidth, List.append_assoc (pp ++ x), List.append_assoc (pp ++ x), List.drop_left, ← hy,
      List.append_assoc, List.take_left]
  have hps : ((pp ++ x ++ y ++ pairs ++ challenge).drop (pp.length + 2 * width)).take
      (count * (2 * width)) = pairs := by
    rw [hwidth', List.append_assoc (pp ++ x ++ y), List.drop_left, ← hp, List.take_left]
  simp only [readClosedCycle, hpp, hxs, hys, hps, hwidth'', List.drop_left]

theorem closedAcyclicView_cycleWord {b count : ℕ} (D : GroupAction b) (x y : D.Point)
    (pairs : Fin count → P2.PointPair D.Point) (challenge : P2.PointPair D.Point) :
    closedAcyclicView D.pp.length D.pointBits count (closedCycleWord D x y pairs challenge) =
      encodeDDH D x y challenge.1 challenge.2 := by
  have hpoint (z : D.Point) : (D.pointWord z).length = D.pointBits := List.length_ofFn
  rw [closedAcyclicView, closedCycleWord,
    readClosedCycle_fields _ _ _ _ _ _ _ (hpoint x) (hpoint y)
      (length_closedPairTableWord D.pointWord D.pointBits hpoint pairs)]
  exact List.append_assoc _ _ _ |>.symm

/-- Dropping the independently sampled table gives the precise challenge with a translated
last point. This identity applies to both choices of the challenge bit. -/
theorem closedAcyclicGame_eq (F : ActionFamily) (p : Params) (bit : Bool)
    (success : F.SetupSucceeds p.b) :
    closedAcyclicGame F p bit =
      (F.conditionedSetup p.b).bind (fun output =>
        match output.bind (F.description p.b) with
        | none => PMF.pure []
        | some D =>
          (PMF.uniformOfFintype D.Point).bind fun x =>
            (PMF.uniformOfFintype D.Group).bind fun a =>
              (PMF.uniformOfFintype D.Group).bind fun r =>
                PMF.pure (encodeDDH D x (D.act a x) (D.act r x)
                  (D.act (a + r + (P2.bitNat bit : D.Group)) x))) := by
  rw [closedAcyclicGame, closedCycleGame, PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro output houtput
  obtain ⟨pp, D, rfl, hD, hpp⟩ := conditionedSetup_support F success houtput
  simp only [Option.bind_some, hD, closedCycleAt, ProbComp.eval_bind, PMF.map_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype D.Point)) (funext fun x => ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype D.Group)) (funext fun a => ?_)
  rw [← hpp, ← F.descriptionWord _ _ _ hD, ← F.pointWidth _ _ _ hD]
  simp only [closedAcyclicView_cycleWord, P2.actionPairFromPublic, D.act_add]
  have hadd (r : D.Group) : r + (P2.bitNat bit : D.Group) + a =
      a + r + (P2.bitNat bit : D.Group) := by ac_rfl
  simp only [hadd, PMF.bind_const]

theorem closedAcyclicGame_false (F : ActionFamily) (p : Params)
    (success : F.SetupSucceeds p.b) :
    closedAcyclicGame F p false = ddhReal F p.b := by
  rw [closedAcyclicGame_eq F p false success, ddhReal]
  congr 1
  funext output
  cases output.bind (F.description p.b) with
  | none => rfl
  | some D => simp [P2.gadhReal, P2.bitNat]

theorem actionError_nonneg (b : ℕ) : 0 ≤ actionError b := by unfold actionError; positivity

theorem closeTo_act (F : ActionFamily) {b : ℕ} (D : GroupAction b) (hAct : ActBound F.act D)
    (g : D.Group) (z : D.Point) :
    CloseTo (ProbComp.eval (F.runAct D.pp (D.groupWord g) (D.pointWord z)))
      (PMF.pure (D.pointWord (D.act g z))) (ENNReal.ofReal (actionError b)) := by
  apply CloseTo.of_le_apply (actionError_nonneg b)
  intro out
  by_cases h : out = D.pointWord (D.act g z)
  · subst out
    rw [PMF.pure_apply_self, mul_one]
    suffices 1 - actionError b ≤
        (ProbComp.eval (F.runAct D.pp (D.groupWord g) (D.pointWord z))
          (D.pointWord (D.act g z))).toReal by
      exact ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _) |>.2 this
    exact sub_le_comm.mp (hAct g z)
  · rw [PMF.pure_apply_of_ne _ _ h, mul_zero]
    exact zero_le

theorem closeTo_acyclicPreprocess_at (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hD : F.ValidDescription D) (hAct : ActBound F.act D) (x y u z : D.Point) :
    CloseTo (closedAcyclicPreprocess F b true (encodeDDH D x y u z))
      (PMF.pure (encodeDDH D x y u (D.act 1 z))) (ENNReal.ofReal (actionError b)) := by
  have hpp := F.descriptionWidth b D.pp ((F.descriptionSupport _ _).2 ⟨D, hD⟩)
  have hpw := F.pointWidth _ _ _ hD
  have hpoint (a : D.Point) : (D.pointWord a).length = D.pointBits := List.length_ofFn
  let headWord := D.pp ++ D.pointWord x ++ D.pointWord y ++ D.pointWord u
  have hheadWord : headWord.length = F.descriptionBits b + 3 * F.pointBits b := by
    simp only [headWord, List.length_append, hpp, hpoint, hpw]
    omega
  have hhead : (headWord ++ D.pointWord z).take (F.descriptionBits b) = D.pp := by
    rw [← hpp]
    simp only [headWord, List.append_assoc, List.take_left]
  have hone : D.groupWord 1 = writeBits b 1 := by
    simp only [P2.GroupAction.groupWord, writeBits, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt D.orderPrime.one_lt]
  let format := fun last : List Bool => headWord ++
    if last.length = F.pointBits b then last else List.replicate (F.pointBits b) false
  have hfmt : format (D.pointWord (D.act 1 z)) = encodeDDH D x y u (D.act 1 z) := by
    simp only [format, hpoint, hpw, ↓reduceIte, P2.encodeGADH, headWord]
  have hh := (closeTo_act F D hAct 1 z).map format
  rw [PMF.pure_map, hfmt] at hh
  unfold closedAcyclicPreprocess
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  change CloseTo ((ProbComp.eval
    (F.runAct ((headWord ++ D.pointWord z).take (F.descriptionBits b)) (writeBits b 1)
      ((headWord ++ D.pointWord z).drop (F.descriptionBits b + 3 * F.pointBits b)))).bind
      (fun last => PMF.pure ((headWord ++ D.pointWord z).take
        (F.descriptionBits b + 3 * F.pointBits b) ++
        (if last.length = F.pointBits b then last else List.replicate (F.pointBits b) false)))) _ _
  rw [hhead, ← hheadWord, List.drop_left, List.take_left, ← hone]
  exact hh

theorem closeTo_closedAcyclic_real (F : ActionFamily) (p : Params)
    (success : F.SetupSucceeds p.b)
    (hAct : ∀ D : GroupAction p.b, F.ValidDescription D → ActBound F.act D) :
    CloseTo ((ddhReal F p.b).bind (closedAcyclicPreprocess F p.b true))
      (closedAcyclicGame F p true) (ENNReal.ofReal (actionError p.b)) := by
  rw [ddhReal, PMF.bind_bind, closedAcyclicGame_eq F p true success]
  apply CloseTo.bind_right
  intro output houtput
  obtain ⟨pp, D, rfl, hD, _⟩ := conditionedSetup_support F success houtput
  have hvalid : F.ValidDescription D := by
    rwa [ActionFamily.ValidDescription, F.descriptionWord _ _ _ hD]
  simp only [Option.bind_some, hD, P2.gadhReal]
  change CloseTo (((PMF.uniformOfFintype D.Point).bind fun x =>
    (PMF.uniformOfFintype D.Group).bind fun a =>
      (PMF.uniformOfFintype D.Group).bind fun r =>
        PMF.pure (encodeDDH D x (D.act a x) (D.act r x) (D.act (a + r) x))).bind _) _ _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine CloseTo.bind_right _ (fun x _ => CloseTo.bind_right _ (fun a _ =>
    CloseTo.bind_right _ (fun r _ => ?_)))
  simpa only [D.act_add, P2.bitNat, ite_true, Nat.cast_one, add_comm (1 : D.Group)]
    using closeTo_acyclicPreprocess_at F D hvalid (hAct D hvalid) x (D.act a x)
      (D.act r x) (D.act (a + r) x)

theorem closeTo_closedAcyclic_random (F : ActionFamily) (p : Params)
    (success : F.SetupSucceeds p.b)
    (hAct : ∀ D : GroupAction p.b, F.ValidDescription D → ActBound F.act D) :
    CloseTo ((ddhRandom F p.b).bind (closedAcyclicPreprocess F p.b true))
      (ddhRandom F p.b) (ENNReal.ofReal (actionError p.b)) := by
  rw [ddhRandom, PMF.bind_bind]
  apply CloseTo.bind_right
  intro output houtput
  obtain ⟨pp, D, rfl, hD, _⟩ := conditionedSetup_support F success houtput
  have hvalid : F.ValidDescription D := by
    rwa [ActionFamily.ValidDescription, F.descriptionWord _ _ _ hD]
  simp only [Option.bind_some, hD, P2.gadhRandom]
  change CloseTo (((PMF.uniformOfFintype D.Point).bind fun x =>
    (PMF.uniformOfFintype D.Group).bind fun a =>
      (PMF.uniformOfFintype D.Group).bind fun r =>
        (PMF.uniformOfFintype D.Group).bind fun v =>
          PMF.pure (encodeDDH D x (D.act a x) (D.act r x) (D.act v x))).bind _)
    ((PMF.uniformOfFintype D.Point).bind fun x =>
      (PMF.uniformOfFintype D.Group).bind fun a =>
        (PMF.uniformOfFintype D.Group).bind fun r =>
          (PMF.uniformOfFintype D.Group).bind fun v =>
            PMF.pure (encodeDDH D x (D.act a x) (D.act r x) (D.act v x))) _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine CloseTo.bind_right _ (fun x _ => CloseTo.bind_right _ (fun a _ =>
    CloseTo.bind_right _ (fun r _ => ?_)))
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_add_right (1 : D.Group)
    (fun v => PMF.pure (encodeDDH D x (D.act a x) (D.act r x) (D.act v x)))]
  refine CloseTo.bind_right _ (fun v _ => ?_)
  simpa only [D.act_add, add_comm (1 : D.Group)]
    using closeTo_acyclicPreprocess_at F D hvalid (hAct D hvalid) x (D.act a x)
      (D.act r x) (D.act v x)

theorem acyclic_advantage_bound (F : ActionFamily) (p : Params) (A : P2.QuantumTest)
    (B : Bool → P2.QuantumTest) (success : F.SetupSucceeds p.b)
    (hAct : ∀ D : GroupAction p.b, F.ValidDescription D → ActBound F.act D)
    (runEq : ∀ bit word, word ∈ (ddhReal F p.b).support ∪ (ddhRandom F p.b).support →
      (B bit).run word = (closedAcyclicPreprocess F p.b bit word).bind A.run) :
    (A.advantage (closedAcyclicGame F p true) (closedAcyclicGame F p false) : ℝ) ≤
      ((B false).advantage (ddhReal F p.b) (ddhRandom F p.b) : ℝ) +
      ((B true).advantage (ddhReal F p.b) (ddhRandom F p.b) : ℝ) +
      4 * actionError p.b := by
  let real := ddhReal F p.b
  let random := ddhRandom F p.b
  let prep := closedAcyclicPreprocess F p.b
  have hreal (bit : Bool) : real.bind (B bit).run = (real.bind (prep bit)).bind A.run := by
    rw [PMF.bind_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ <|
      fun word hw => runEq bit word (Or.inl hw)
  have hrandom (bit : Bool) : random.bind (B bit).run = (random.bind (prep bit)).bind A.run := by
    rw [PMF.bind_bind]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ <|
      fun word hw => runEq bit word (Or.inr hw)
  have hfalse : (B false).advantage real random = A.advantage real random := by
    have hpre : prep false = PMF.pure := by funext; rfl
    simp only [P2.QuantumTest.advantage, hreal, hrandom, hpre, PMF.bind_pure]
  have hrealClose : CloseTo ((real.bind (prep true)).bind A.run)
      ((closedAcyclicGame F p true).bind A.run) (ENNReal.ofReal (actionError p.b)) :=
    (closeTo_closedAcyclic_real F p success hAct).bind_left A.run
  have hrandomClose : CloseTo ((random.bind (prep true)).bind A.run)
      (random.bind A.run) (ENNReal.ofReal (actionError p.b)) :=
    (closeTo_closedAcyclic_random F p success hAct).bind_left A.run
  have hrealDist : (Game.advantage ((closedAcyclicGame F p true).bind A.run)
      (real.bind (B true).run) : ℝ) ≤ actionError p.b := by
    have h := Game.closeTo_iff_coe_advantage_le.mp hrealClose.symm
    rw [← hreal] at h
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (actionError_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hrandomDist : (Game.advantage (random.bind (B true).run) (random.bind A.run) : ℝ) ≤
      actionError p.b := by
    have h := Game.closeTo_iff_coe_advantage_le.mp hrandomClose
    rw [← hrandom] at h
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (actionError_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have htriangle (x y z : Game) :
      (Game.advantage x z : ℝ) ≤ (Game.advantage x y : ℝ) + (Game.advantage y z : ℝ) := by
    exact_mod_cast Game.advantage_triangle x y z
  change (A.advantage (closedAcyclicGame F p true) (closedAcyclicGame F p false) : ℝ) ≤ _
  rw [closedAcyclicGame_false F p success, hfalse]
  change (Game.advantage ((closedAcyclicGame F p true).bind A.run) (real.bind A.run) : ℝ) ≤ _
  have h₁ := htriangle ((closedAcyclicGame F p true).bind A.run) (real.bind (B true).run)
    (real.bind A.run)
  have h₂ := htriangle (real.bind (B true).run) (random.bind (B true).run) (real.bind A.run)
  have h₃ := htriangle (random.bind (B true).run) (random.bind A.run) (real.bind A.run)
  rw [Game.advantage_comm (random.bind A.run) (real.bind A.run)] at h₃
  exact le_trans h₁ <| by
    change (Game.advantage ((closedAcyclicGame F p true).bind A.run)
        (real.bind (B true).run) : ℝ) +
      (Game.advantage (real.bind (B true).run) (real.bind A.run) : ℝ) ≤
      (Game.advantage (real.bind A.run) (random.bind A.run) : ℝ) +
      (Game.advantage (real.bind (B true).run) (random.bind (B true).run) : ℝ) +
      4 * actionError p.b
    linarith only [hrealDist, hrandomDist, h₂, h₃, actionError_nonneg p.b]

end LevelledHE.Lib.GCycle

end
