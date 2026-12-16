module

public import LevelledHE.Lib.GInfraAlt.DDHTuples
public import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.PMF.Bind

/-! # Exact laws of the DDH replacement sampler -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Probability LevelledHE.G

private theorem pair_index_lt_challenge {L J : ℕ} (i : Fin L) (j : Fin J) :
    (LevelledHybridStep.pair i j).index < (LevelledHybridStep.challenge (L := L) (J := J)).index := by
  simp only [LevelledHybridStep.index]
  calc
    _ < (L - (i.val + 1)) * J + J := Nat.add_lt_add_left j.isLt _
    _ = (L - (i.val + 1) + 1) * J := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ L * J := Nat.mul_le_mul_right J (by omega)

private theorem pair_index_lt_of_level {L J : ℕ} {i i' : Fin L}
    (h : i.val < i'.val) (j j' : Fin J) :
    (LevelledHybridStep.pair i' j').index < (LevelledHybridStep.pair i j).index := by
  simp only [LevelledHybridStep.index]
  calc
    _ < (L - (i'.val + 1)) * J + J := Nat.add_lt_add_left j'.isLt _
    _ = (L - (i'.val + 1) + 1) * J := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (L - (i.val + 1)) * J := Nat.mul_le_mul_right J (by omega)
    _ ≤ _ := Nat.le_add_right _ _

/-- Each dictionary pair and the final challenge occupy distinct positions in the hybrid. -/
theorem hybrid_index_injective {L J : ℕ} :
    Function.Injective (LevelledHybridStep.index (L := L) (J := J)) := by
  intro s t h
  cases s with
  | challenge =>
    cases t with
    | challenge => rfl
    | pair i j => exact ((pair_index_lt_challenge i j).ne h.symm).elim
  | pair i j =>
    cases t with
    | challenge => exact ((pair_index_lt_challenge i j).ne h).elim
    | pair i' j' =>
      rcases lt_trichotomy i.val i'.val with hi | hi | hi
      · exact ((pair_index_lt_of_level hi j j').ne h.symm).elim
      · obtain rfl : i = i' := Fin.ext hi
        obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h)
        rfl
      · exact ((pair_index_lt_of_level hi j' j).ne h).elim

/-- When a level's secret is replaced by a placeholder, every pair that would use it as a
message has already been replaced. -/
private theorem source_pair_before_target {L J : ℕ} (s : LevelledHybridStep L J)
    (i : Fin L) (j : Fin J) (h : i.castSucc = s.targetLevel) :
    (LevelledHybridStep.pair i j).index < s.index := by
  cases s with
  | challenge => exact pair_index_lt_challenge i j
  | pair i' j' =>
    have he := congrArg Fin.val h
    change i.val = i'.val + 1 at he
    exact pair_index_lt_of_level (show i'.val < i.val by omega) j' j

private noncomputable def actionEquiv {b : ℕ} (D : GroupAction b) (x : D.Point) :
    D.Group ≃ D.Point :=
  Equiv.ofBijective _ (D.act_bijective x)

private theorem exact_draw_eval {b : ℕ} (D : GroupAction b) :
    ProbComp.eval (LevelledActions.exact D).draw =
      (PMF.uniformOfFintype D.Group).map ZMod.val := by
  simp only [LevelledActions.exact, ProbComp.eval_map, ProbComp.eval_uniform]

private theorem exact_act_eval {b : ℕ} (D : GroupAction b) (actor : ℕ) (x : D.Point) :
    ProbComp.eval ((LevelledActions.exact D).act actor x) = PMF.pure (D.act (actor : D.Group) x) :=
  ProbComp.eval_pure _

private theorem exact_point_eval {b : ℕ} (D : GroupAction b) :
    ProbComp.eval (LevelledActions.exact D).point = PMF.uniformOfFintype D.Point := by
  simp only [LevelledActions.point, ProbComp.eval_bind, exact_draw_eval, exact_act_eval,
    PMF.bind_map, Function.comp_def, ZMod.natCast_zmod_val]
  exact PMF.uniformOfFintype_map_equiv (actionEquiv D D.basePoint)

private theorem exact_level_eval {b : ℕ} (D : GroupAction b) :
    ProbComp.eval (LevelledActions.exact D).level =
      (PMF.uniformOfFintype D.Point).bind (fun x =>
        (PMF.uniformOfFintype D.Group).map fun a => (a.val, x, D.act a x)) := by
  simp only [LevelledActions.level, ProbComp.eval_bind, exact_point_eval, exact_draw_eval,
    exact_act_eval, ProbComp.eval_pure, PMF.bind_map, Function.comp_def,
    ZMod.natCast_zmod_val, PMF.pure_bind]
  exact PMF.bind_comm _ _ _

private theorem exact_pair_eval {b : ℕ} (D : GroupAction b) (points : P2.PointPair D.Point) (bit : Bool) :
    ProbComp.eval ((LevelledActions.exact D).pair points bit) =
      (PMF.uniformOfFintype D.Group).map fun r =>
        (D.act r points.1, D.act (r + (P2.bitNat bit : D.Group)) points.2) := by
  simp only [LevelledActions.pair, ProbComp.eval_bind, exact_draw_eval, exact_act_eval,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def,
    show (LevelledActions.exact D).order = D.order from rfl,
    ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, PMF.pure_bind]
  rfl

private theorem uniform_randomPair {b : ℕ} (D : GroupAction b) (x : D.Point) (bit : Bool) :
    (PMF.uniformOfFintype D.Group).bind (fun r =>
      (PMF.uniformOfFintype D.Group).map (fun u => (D.act r x, D.act (P2.bitNat bit : D.Group) (D.act u x)))) =
      PMF.uniformOfFintype (P2.PointPair D.Point) := by
  let e : D.Group × D.Group ≃ D.Point × D.Point :=
    Equiv.prodCongr (actionEquiv D x) ((Equiv.addRight (P2.bitNat bit : D.Group)).trans (actionEquiv D x))
  calc
    _ = (PMF.uniformOfFintype (D.Group × D.Group)).map e := by
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      congr 1
      funext r
      rw [PMF.map_comp]
      congr 1
      funext u
      change (_, D.act (P2.bitNat bit : D.Group) (D.act u x)) = (_, D.act (u + (P2.bitNat bit : D.Group)) x)
      rw [D.act_add, add_comm]
      rfl
    _ = _ := PMF.uniformOfFintype_map_equiv e

private theorem piFin_bind_update {A : Type*} {n : ℕ} (p : Fin n → PMF A) (i : Fin n) :
    (p i).bind (fun x => PMF.piFin (Function.update p i (PMF.pure x))) = PMF.piFin p := by
  classical
  ext z
  have mass (x : A) :
      PMF.piFin (Function.update p i (PMF.pure x)) z =
        PMF.pure x (z i) * ∏ j ∈ Finset.univ.erase i, p j (z j) := by
    rw [PMF.piFin_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [PMF.bind_apply, tsum_eq_single (z i)]
  · simp only [mass, PMF.pure_apply_self, one_mul, PMF.piFin_apply]
    exact Finset.mul_prod_erase _ (fun j => p j (z j)) (Finset.mem_univ i)
  · intro x hx
    simp [mass, PMF.pure_apply, hx.symm]

private theorem piFin_bind_update_support {A : Type*} {n : ℕ} (p : Fin n → PMF A) (i : Fin n)
    (x : A) (z : Fin n → A)
    (hz : z ∈ (PMF.piFin (Function.update p i (PMF.pure x))).support) : z i = x := by
  have h := (PMF.mem_support_piFin_iff _ _).mp hz i
  simpa only [Function.update_self, PMF.mem_support_pure_iff] using h

private abbrev Slots (L J : ℕ) := Option (Fin L × Fin J)

private def toStep {L J : ℕ} : Slots L J → LevelledHybridStep L J
  | none => .challenge
  | some (i, j) => .pair i j

private def toSlot {L J : ℕ} : LevelledHybridStep L J → Slots L J
  | .challenge => none
  | .pair i j => some (i, j)

private theorem toStep_toSlot {L J : ℕ} (s : LevelledHybridStep L J) :
    toStep (toSlot s) = s := by cases s <;> rfl

private theorem toSlot_toStep {L J : ℕ} (o : Slots L J) :
    toSlot (toStep o) = o := by
  cases o with
  | none => rfl
  | some ij => cases ij; rfl

private abbrev Levels {b : ℕ} (D : GroupAction b) (L : ℕ) :=
  Fin (L + 1) → ℕ × P2.PointPair D.Point

private def messageAt {p : Params} {L : ℕ} {D : GroupAction p.b} (levels : Levels D L)
    (bit : Bool) : LevelledHybridStep L p.dictionaryList.length → Bool
  | .challenge => bit
  | .pair i j => monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)

private noncomputable def slotKernel (p : Params) (L : ℕ) (D : GroupAction p.b) (cut : ℕ)
    (bit : Bool) (levels : Levels D L)
    (injection : Option (LevelledHybridInput L p.dictionaryList.length D.Point))
    (o : Slots L p.dictionaryList.length) : PMF (P2.PointPair D.Point) :=
  let step := toStep o
  let msg := messageAt (p := p) levels bit step
  if step.index < cut then PMF.uniformOfFintype (P2.PointPair D.Point)
  else
    match injection.filter (fun supplied => decide (supplied.step = step)) with
    | some supplied =>
      PMF.pure (supplied.challengePoints.1, D.act (P2.bitNat msg : D.Group) supplied.challengePoints.2)
    | none => ProbComp.eval ((LevelledActions.exact D).pair (levels step.targetLevel).2 msg)

private noncomputable def levelKernel (p : Params) (L : ℕ) (D : GroupAction p.b)
    (injection : Option (LevelledHybridInput L p.dictionaryList.length D.Point)) (i : Fin (L + 1)) :
    PMF (ℕ × P2.PointPair D.Point) :=
  match injection with
  | none => ProbComp.eval (LevelledActions.exact D).level
  | some supplied =>
    if i = supplied.step.targetLevel then PMF.pure (0, supplied.levelPoints)
    else ProbComp.eval (LevelledActions.exact D).level

private def hybridWord (p : Params) {L : ℕ} (D : GroupAction p.b) (levels : Levels D L)
    (slots : Slots L p.dictionaryList.length → P2.PointPair D.Point) : List Bool :=
  let xy := (levels 0).2
  let z := slots none
  let key : LevelledKeyData L p.dictionaryList.length D.Point :=
    ⟨fun i => (levels i).2, fun i j => slots (some (i, j))⟩
  quantumINDCPAWord (levelledPublicKeyWord D.pp D.pointWord xy)
    (levelledEvalKeyWord D.pp D.pointWord key) (D.pointWord z.1 ++ D.pointWord z.2)

private theorem pi_slots_bind {I J X A : Type} [Fintype I] [Fintype J] [Finite X]
    (kernel : Option (I × J) → PMF X) (f : (I → J → X) → X → PMF A) :
    (PMF.pi fun i => PMF.pi fun j => kernel (some (i, j))).bind (fun rows =>
      (kernel none).bind (f rows)) =
      (PMF.pi kernel).bind (fun values => f (fun i j => values (some (i, j))) (values none)) := by
  rw [PMF.bind_comm, PMF.pi_option_eq_bind, PMF.bind_bind,
    ← PMF.pi_map_curry (fun ij => kernel (some ij))]
  simp only [PMF.bind_map, Function.comp_def, Option.elim]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sampleHybrid_exact_normalize (p : Params) (L : ℕ) (D : GroupAction p.b)
    (cut : ℕ) (bit : Bool) (injection : Option (LevelledHybridInput L p.dictionaryList.length D.Point)) :
    ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D) D.pp D.pointWord cut bit injection) =
      (PMF.piFin (levelKernel p L D injection)).bind (fun levels =>
        (PMF.pi (slotKernel p L D cut bit levels injection)).map (hybridWord p D levels)) := by
  simp only [sampleLevelledHybrid, ProbComp.eval_bind, ProbComp.eval_pi_eq_piFin, ProbComp.eval_pure]
  apply congrArg₂ PMF.bind
  · congr 1
    funext i
    cases injection with
    | none => rfl
    | some supplied => by_cases hi : i = supplied.step.targetLevel <;> simp [levelKernel, hi]
  · funext levels
    calc
      _ = (PMF.piFin fun i : Fin L => PMF.piFin fun j =>
            slotKernel p L D cut bit levels injection (some (i, j))).bind (fun rows =>
          (slotKernel p L D cut bit levels injection none).bind (fun z =>
            PMF.pure (hybridWord p D levels (fun o => o.elim z (Function.uncurry rows))))) := by
        apply congrArg₂ PMF.bind
        · congr 1
          funext i
          congr 1
          funext j
          simp only [slotKernel, toStep, messageAt, LevelledHybridStep.targetLevel]
          by_cases h : (LevelledHybridStep.pair i j).index < cut
          · simp only [h, ite_true, ProbComp.eval_bind, exact_point_eval, ProbComp.eval_pure]
            exact PMF.uniformOfFintype_prod _ _
          · simp only [h, ite_false]
            cases injection.filter (fun supplied => decide (supplied.step =
              LevelledHybridStep.pair i j)) with
            | none => rfl
            | some supplied =>
              simp only [ProbComp.eval_bind, exact_act_eval, PMF.pure_bind, ProbComp.eval_pure,
                show (LevelledActions.exact D).order = D.order from rfl, ZMod.natCast_mod]
        · funext rows
          apply congrArg₂ PMF.bind
          · simp only [slotKernel, toStep, messageAt, LevelledHybridStep.targetLevel]
            by_cases h : (LevelledHybridStep.challenge (L := L) (J := p.dictionaryList.length)).index < cut
            · simp only [h, ite_true, ProbComp.eval_bind, exact_point_eval, ProbComp.eval_pure]
              exact PMF.uniformOfFintype_prod _ _
            · simp only [h, ite_false]
              cases injection.filter (fun supplied => decide (supplied.step =
                LevelledHybridStep.challenge)) with
              | none => rfl
              | some supplied =>
                simp only [ProbComp.eval_bind, exact_act_eval, PMF.pure_bind, ProbComp.eval_pure,
                  show (LevelledActions.exact D).order = D.order from rfl, ZMod.natCast_mod]
          · rfl
      _ = _ := by
        rw [PMF.piFin_eq_pi, show (fun i : Fin L => PMF.piFin (fun j =>
          slotKernel p L D cut bit levels injection (some (i, j)))) =
            (fun i : Fin L => PMF.pi (fun j => slotKernel p L D cut bit levels injection (some (i, j)))) by
              funext i; rw [PMF.piFin_eq_pi]]
        rw [pi_slots_bind, PMF.map]
        apply congrArg (PMF.bind _)
        funext values
        apply congrArg PMF.pure
        apply congrArg (hybridWord p D levels)
        funext o
        cases o with
        | none => rfl
        | some ij => cases ij; rfl

private noncomputable def allLevels (p : Params) (L : ℕ) (D : GroupAction p.b) :
    Fin (L + 1) → PMF (ℕ × P2.PointPair D.Point) :=
  levelKernel p L D none

private noncomputable def forcedLevels (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (actor : ℕ)
    (points : P2.PointPair D.Point) : PMF (Levels D L) :=
  PMF.piFin (Function.update (allLevels p L D) step.targetLevel (PMF.pure (actor, points)))

private def zeroActor {p : Params} {L : ℕ} {D : GroupAction p.b}
    (step : LevelledHybridStep L p.dictionaryList.length) (i : Fin (L + 1))
    (level : ℕ × P2.PointPair D.Point) : ℕ × P2.PointPair D.Point :=
  if i = step.targetLevel then (0, level.2) else level

private theorem forcedLevels_map_zeroActor (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (actor : ℕ)
    (points : P2.PointPair D.Point) :
    (forcedLevels p L D step actor points).map (fun levels i => zeroActor step i (levels i)) =
      forcedLevels p L D step 0 points := by
  unfold forcedLevels
  rw [← PMF.piFin_map]
  congr 1
  funext i
  by_cases h : i = step.targetLevel
  · subst i
    simp only [Function.update_self, PMF.pure_map, zeroActor, ite_true]
  · simp only [Function.update_of_ne h]
    rw [show zeroActor step i = (id : (ℕ × P2.PointPair D.Point) → _) by
      funext level
      simp only [zeroActor, ite_eq_right h, id_eq]]
    exact PMF.map_id _

private theorem injected_levelKernel (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (points pair : P2.PointPair D.Point) :
    PMF.piFin (levelKernel p L D (some ⟨step, points, pair⟩)) = forcedLevels p L D step 0 points := by
  unfold forcedLevels
  congr 1
  funext i
  by_cases h : i = step.targetLevel
  · subst i
    simp only [Function.update_self, levelKernel, ite_true]
  · simp only [Function.update_of_ne h, levelKernel, ite_eq_right h, allLevels]

private theorem zeroActor_snd {p : Params} {L : ℕ} {D : GroupAction p.b}
    (step : LevelledHybridStep L p.dictionaryList.length) (i : Fin (L + 1))
    (level : ℕ × P2.PointPair D.Point) : (zeroActor step i level).2 = level.2 := by
  by_cases h : i = step.targetLevel <;> simp [zeroActor, h]

private theorem messageAt_zeroActor {p : Params} {L : ℕ} {D : GroupAction p.b}
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool)
    (s : LevelledHybridStep L p.dictionaryList.length) (h : ¬ s.index < step.index) :
    messageAt (fun i => zeroActor step i (levels i)) bit s = messageAt levels bit s := by
  cases s with
  | challenge => rfl
  | pair i j =>
    have hi : i.castSucc ≠ step.targetLevel := fun he => h (source_pair_before_target step i j he)
    simp only [messageAt, zeroActor, ite_eq_right hi]

private theorem slotKernel_zeroActor (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool)
    (injection : Option (LevelledHybridInput L p.dictionaryList.length D.Point))
    (o : Slots L p.dictionaryList.length) :
    slotKernel p L D step.index bit (fun i => zeroActor step i (levels i)) injection o =
      slotKernel p L D step.index bit levels injection o := by
  by_cases h : (toStep o).index < step.index
  · simp only [slotKernel, h, ite_true]
  · simp only [slotKernel, h, ite_false, messageAt_zeroActor step levels bit (toStep o) h, zeroActor_snd]

private theorem hybridWord_zeroActor (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L)
    (slots : Slots L p.dictionaryList.length → P2.PointPair D.Point) :
    hybridWord p D (fun i => zeroActor step i (levels i)) slots = hybridWord p D levels slots := by
  simp only [hybridWord, zeroActor_snd]

private def twistPair {b : ℕ} (D : GroupAction b) (msg : Bool)
    (pair : P2.PointPair D.Point) : P2.PointPair D.Point :=
  (pair.1, D.act (P2.bitNat msg : D.Group) pair.2)

private theorem injected_slotKernel (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool)
    (points pair : P2.PointPair D.Point) :
    slotKernel p L D step.index bit levels (some ⟨step, points, pair⟩) =
      Function.update (slotKernel p L D step.index bit levels none) (toSlot step)
        (PMF.pure (twistPair D (messageAt levels bit step) pair)) := by
  funext o
  by_cases h : o = toSlot step
  · subst o
    simp only [slotKernel, toStep_toSlot, lt_self_iff_false, ite_false, Option.filter_some,
      decide_true, ite_true, Function.update_self, twistPair]
  · have hn : step ≠ toStep o := by
      intro he
      apply h
      rw [he, toSlot_toStep]
    simp only [slotKernel, Function.update_of_ne h, Option.filter_some, hn, decide_false,
      Bool.false_eq_true, ite_false, Option.filter_none]

set_option maxHeartbeats 600000 in
/-- Hold the targeted level fixed while averaging over the DDH pair. The actor can be
restored before the remaining slots are drawn, since every slot that uses it has passed
the cut. -/
private theorem averaged_injected_exact (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    (actor : ℕ) (points : P2.PointPair D.Point) (trial : PMF (P2.PointPair D.Point)) :
    trial.bind (fun pair => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
        D.pp D.pointWord step.index bit (some ⟨step, points, pair⟩))) =
      (forcedLevels p L D step actor points).bind (fun levels =>
        (PMF.pi (Function.update (slotKernel p L D step.index bit levels none) (toSlot step)
          (trial.map (twistPair D (messageAt levels bit step))))).map (hybridWord p D levels)) := by
  simp only [sampleHybrid_exact_normalize, injected_levelKernel]
  rw [PMF.bind_comm, ← forcedLevels_map_zeroActor p L D step actor points, PMF.bind_map]
  congr 1
  funext levels
  change trial.bind (fun pair =>
    (PMF.pi (slotKernel p L D step.index bit (fun i => zeroActor step i (levels i))
      (some ⟨step, points, pair⟩))).map (hybridWord p D (fun i => zeroActor step i (levels i)))) = _
  have hw : hybridWord p D (fun i => zeroActor step i (levels i)) = hybridWord p D levels :=
    funext (hybridWord_zeroActor p L D step levels)
  have hs (pair : P2.PointPair D.Point) :
      slotKernel p L D step.index bit (fun i => zeroActor step i (levels i)) (some ⟨step, points, pair⟩) =
        slotKernel p L D step.index bit levels (some ⟨step, points, pair⟩) :=
    funext (slotKernel_zeroActor p L D step levels bit _)
  simp only [hw, hs, injected_slotKernel]
  let kernel := Function.update (slotKernel p L D step.index bit levels none) (toSlot step)
    (trial.map (twistPair D (messageAt levels bit step)))
  change _ = (PMF.pi kernel).map _
  rw [← PMF.pi_bind_update kernel (toSlot step), PMF.map_bind]
  simp only [kernel, Function.update_self, PMF.bind_map, Function.comp_def]
  congr 1
  funext pair
  congr 2
  funext o
  by_cases h : o = toSlot step
  · simp only [h, Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem allLevels_sample_first (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) :
    (PMF.uniformOfFintype D.Point).bind (fun x =>
      (PMF.uniformOfFintype D.Group).bind (fun a =>
        forcedLevels p L D step a.val (x, D.act a x))) = PMF.piFin (allLevels p L D) := by
  rw [← piFin_bind_update (allLevels p L D) step.targetLevel]
  have ht : allLevels p L D step.targetLevel =
      (PMF.uniformOfFintype D.Point).bind (fun x =>
        (PMF.uniformOfFintype D.Group).map (fun a => (a.val, x, D.act a x))) := exact_level_eval D
  rw [ht, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, forcedLevels]

private theorem realPair_map_twist (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool)
    (x : D.Point) (a : D.Group) (hpoints : (levels step.targetLevel).2 = (x, D.act a x)) :
    ((PMF.uniformOfFintype D.Group).map (fun r => (D.act r x, D.act (a + r) x))).map
      (twistPair D (messageAt levels bit step)) =
        slotKernel p L D step.index bit levels none (toSlot step) := by
  simp only [slotKernel, toStep_toSlot, lt_self_iff_false, ite_false, Option.filter_none,
    hpoints, exact_pair_eval, PMF.map_comp, Function.comp_def, twistPair]
  congr 1
  funext r
  congr 1
  rw [D.act_add, D.act_add]
  congr 1
  ac_rfl

private theorem randomPair_map_twist (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool)
    (x : D.Point) :
    ((PMF.uniformOfFintype D.Group).bind (fun r =>
      (PMF.uniformOfFintype D.Group).map (fun u => (D.act r x, D.act u x)))).map
        (twistPair D (messageAt levels bit step)) =
      PMF.uniformOfFintype (P2.PointPair D.Point) := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, twistPair]
  exact uniform_randomPair D x _

private theorem slotKernel_next (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (levels : Levels D L) (bit : Bool) :
    Function.update (slotKernel p L D step.index bit levels none) (toSlot step)
      (PMF.uniformOfFintype (P2.PointPair D.Point)) =
      slotKernel p L D (step.index + 1) bit levels none := by
  funext o
  by_cases h : o = toSlot step
  · subst o
    simp only [Function.update_self, slotKernel, toStep_toSlot, Nat.lt_succ_self, ite_true]
  · have hn : (toStep o).index ≠ step.index := by
      intro he
      apply h
      simpa only [toSlot_toStep] using congrArg toSlot (hybrid_index_injective he)
    have hc : (toStep o).index < step.index + 1 ↔ (toStep o).index < step.index := by omega
    simp only [Function.update_of_ne h, slotKernel, hc]

private theorem hybridLaw_sample_first (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (cut : ℕ) (bit : Bool) :
    levelledHybridLaw p L D cut bit =
      (PMF.uniformOfFintype D.Point).bind (fun x =>
        (PMF.uniformOfFintype D.Group).bind (fun a =>
          (forcedLevels p L D step a.val (x, D.act a x)).bind (fun levels =>
            (PMF.pi (slotKernel p L D cut bit levels none)).map (hybridWord p D levels)))) := by
  unfold levelledHybridLaw
  rw [sampleHybrid_exact_normalize]
  change (PMF.piFin (allLevels p L D)).bind _ = _
  rw [← allLevels_sample_first p L D step, PMF.bind_bind]
  simp only [PMF.bind_bind]

/-- A real DDH tuple supplies exactly the ordinary pair at the targeted replacement. -/
theorem ddhTupleReal_bind_sampleHybrid (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) :
    (ddhTupleReal D).bind (fun t => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
      D.pp D.pointWord step.index bit (some ⟨step, t.1, t.2⟩))) =
      levelledHybridLaw p L D step.index bit := by
  rw [hybridLaw_sample_first p L D step]
  simp only [ddhTupleReal, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext x
  congr 1
  funext a
  calc
    _ = ((PMF.uniformOfFintype D.Group).map (fun r => (D.act r x, D.act (a + r) x))).bind
        (fun pair => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
          D.pp D.pointWord step.index bit (some ⟨step, (x, D.act a x), pair⟩))) := by
      rw [PMF.bind_map]
      rfl
    _ = _ := by
      rw [averaged_injected_exact p L D step bit a.val]
      apply PMF.bind_congr_on_support
      intro levels hlevels
      have hpoints := congrArg Prod.snd (piFin_bind_update_support (allLevels p L D)
        step.targetLevel (a.val, x, D.act a x) levels hlevels)
      rw [realPair_map_twist p L D step levels bit x a hpoints, Function.update_eq_self]

/-- A random DDH tuple supplies an independent uniform pair at the targeted replacement. -/
theorem ddhTupleRandom_bind_sampleHybrid (p : Params) (L : ℕ) (D : GroupAction p.b)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) :
    (ddhTupleRandom D).bind (fun t => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
      D.pp D.pointWord step.index bit (some ⟨step, t.1, t.2⟩))) =
      levelledHybridLaw p L D (step.index + 1) bit := by
  rw [hybridLaw_sample_first p L D step]
  simp only [ddhTupleRandom, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext x
  congr 1
  funext a
  calc
    _ = ((PMF.uniformOfFintype D.Group).bind (fun r =>
          (PMF.uniformOfFintype D.Group).map (fun u => (D.act r x, D.act u x)))).bind
        (fun pair => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
          D.pp D.pointWord step.index bit (some ⟨step, (x, D.act a x), pair⟩))) := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    _ = _ := by
      rw [averaged_injected_exact p L D step bit a.val]
      simp only [randomPair_map_twist, slotKernel_next]

end LevelledHE.Lib.GInfraAlt
end
