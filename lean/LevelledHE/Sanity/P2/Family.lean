module

public import LevelledHE.Defs.P2.Family

/-! Checks of the classical interface at the two-element translation action. -/

@[expose] public section

namespace LevelledHE.Sanity.P2.Family

open LevelledHE.P2 Cslib Cslib.Probability Cslib.Encoding

/-- The two canonical point words have a high tag bit. A raw word with a zero high
bit is outside the point encoding. -/
abbrev two : GroupAction 2 where
  data := [true, false, true]
  order := 2
  orderLower := by decide
  orderUpper := by decide
  pointBits := 2
  Point := ZMod 2
  pointFintype := inferInstance
  pointEncoding := ⟨fun x => ![x.val.testBit 0, true], by
    intro x y h
    have hb := congrFun h 0
    apply ZMod.val_injective 2
    have hx : x.val = 0 ∨ x.val = 1 := by have := ZMod.val_lt x; omega
    have hy : y.val = 0 ∨ y.val = 1 := by have := ZMod.val_lt y; omega
    change x.val.testBit 0 = y.val.testBit 0 at hb
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] at hb ⊢⟩
  basePoint := 0
  act g x := g + x
  act_zero x := zero_add x
  act_add g h x := (add_assoc g h x).symm
  act_bijective x := (Equiv.addRight x).bijective

theorem two_group_word : two.groupWord 1 = [true, false] := rfl

theorem two_point_word : two.pointWord 1 = [true, true] := rfl

theorem two_public_word :
    two.pp = encProd encNat (encProd encNat (encProd encBits encBits))
      (2, 2, [false, true], [true, false, true]) := rfl

theorem two_action : two.act 1 1 = 0 ∧ two.act 1 two.basePoint = 1 := by decide

theorem two_decode_point : two.pointOfWord [true, true] = some 1 := by
  unfold GroupAction.pointOfWord
  have h : ∃ x : two.Point, two.pointWord x = [true, true] := ⟨1, two_point_word⟩
  rw [dite_eq_left h]
  congr 1
  apply two.pointEncoding.injective
  have hword := (Classical.choose_spec h).trans two_point_word.symm
  simpa [GroupAction.pointWord] using hword

/-- The group representation of one is a well-sized word outside the point image. -/
theorem two_reject_group_word : two.pointOfWord [true, false] = none := by
  unfold GroupAction.pointOfWord
  apply dite_eq_right
  rintro ⟨x, hx⟩
  have hbit := congrArg (fun bits : List Bool => bits[1]?) hx
  change some true = some false at hbit
  exact Bool.noConfusion (Option.some.inj hbit)

theorem two_group_sampler :
    (two.groupSampler 3).cap = 3 ∧
    (two.groupSampler 3).good 1 ∧ ¬ (two.groupSampler 3).good 2 := by
  change 3 = 3 ∧ 1 < 2 ∧ ¬ 2 < 2
  decide

theorem two_group_fallback : ProbComp.eval (two.drawGroup 0) = PMF.pure 0 := by
  simp [GroupAction.drawGroup, GroupAction.groupSampler, CappedSampler.run]

/-- A successful empty point word carries a tag, even at point width zero. -/
theorem act_output_tags :
    decodeActOutput (encActOutput (some [])) = some [] ∧
    decodeActOutput (encActOutput none) = none ∧
    decodeActOutput [false, true] = none ∧
    decodeActOutput (encActOutput (some [false])) = some [false] := by decide

/-- A two-step fixture which uses the second coin as its success tag. -/
noncomputable def clockedCoin (steps : ℕ) : ActMachine where
  tapes := 0
  State := Bool
  stateFinite := inferInstance
  machine := {
    initial := false
    tr state _ _ _ coin :=
      if state then .step ⟨0, Fin.elim0, some coin, none⟩ Empty.elim Empty.elim
      else .step ⟨0, Fin.elim0, none, some true⟩ Empty.elim Empty.elim }
  clock := Polynomial.C steps

/-- The clock limits the supplied tape, and the used coin is the one at the second step. -/
theorem clocked_coin_replay :
    (clockedCoin 1).time 2 4 = 1 ∧
    (clockedCoin 1).replay 2 two.pp [false, true] [true, true] 4 [false, true] = none ∧
    (clockedCoin 2).replay 2 two.pp [false, true] [true, true] 4 [false, true] = some [] ∧
    (clockedCoin 2).replay 2 two.pp [false, true] [true, true] 4 [true, false] = none := by
  simp only [ActMachine.replay, ActMachine.time, clockedCoin, Polynomial.eval_C]
  decide +kernel

theorem zero_clock_run :
    ProbComp.eval ((clockedCoin 0).run 2 two.pp [false, true] [true, true] 4) = PMF.pure none := by
  rw [ActMachine.run, ProbComp.eval_map, ActMachine.runEncoded, Turing.MultiTapePTM.runClosed_eq_map]
  simp [ActMachine.time, clockedCoin, Turing.MultiTapePTM.runClosedConfigFrom,
    Turing.MultiTapePTM.runConfigFrom]
  rfl

theorem zero_clock_does_not_halt :
    ¬ (clockedCoin 0).HaltsOn 2 two.pp [false, true] [true, true] 4 := by
  simp [ActMachine.HaltsOn, ActMachine.time, clockedCoin, Turing.MultiTapePTM.runClosedConfigFrom,
    Turing.MultiTapePTM.runConfigFrom]
  refine ⟨_, Set.mem_singleton _, ?_⟩
  change some false ≠ none
  decide

open scoped ENNReal

theorem family_raw_halting_at_two (F : ActionFamily) (actor point : List Bool)
    (ha : actor.length = 2) (hp : point.length = (F.description 2 (by decide)).pointBits) :
    F.actMachine.HaltsOn 2 (F.description 2 (by decide)).pp actor point 3 :=
  F.actHalted 2 (by decide) actor point 3 ha hp (by decide)

theorem family_action_at_two (F : ActionFamily)
    (g : (F.description 2 (by decide)).Group) (x : (F.description 2 (by decide)).Point) :
    let D := F.description 2 (by decide)
    let law := ProbComp.eval (F.actMachine.runEncoded 2 D.pp (D.groupWord g) (D.pointWord x) 3)
    (∀ out ∈ law.support,
      out = encActOutput none ∨ out = encActOutput (some (D.pointWord (D.act g x)))) ∧
      law (encActOutput none) ≤ 1 / 8 := by
  simpa only [show (2 : ℝ≥0∞) ^ 3 = 8 by norm_num] using F.actSpec 2 (by decide) g x 3 (by decide)

/-- The typed action forwards the supplied public word and decodes a canonical successful point. -/
theorem typed_action_at_two (F : ActionFamily) :
    let D := F.description 2 (by decide)
    ∀ (g : D.Group) (x : D.Point),
      ProbComp.eval (F.actMachine.run 2 [false, true] (D.groupWord g) (D.pointWord x) 3) =
        PMF.pure (some (D.pointWord (D.act g x))) →
      ProbComp.eval (F.runAct (by decide) [false, true] g x 3) = PMF.pure (some (D.act g x)) := by
  intro D g x h
  rw [ActionFamily.runAct, ProbComp.eval_map, h, PMF.pure_map]
  have decode : D.pointOfWord (D.pointWord (D.act g x)) = some (D.act g x) := by
    unfold GroupAction.pointOfWord
    have valid : ∃ y : D.Point, D.pointWord y = D.pointWord (D.act g x) := ⟨_, rfl⟩
    rw [dite_eq_left valid]
    congr 1
    apply D.pointEncoding.injective
    simp [GroupAction.pointWord]
  exact congrArg PMF.pure decode

end LevelledHE.Sanity.P2.Family

end
