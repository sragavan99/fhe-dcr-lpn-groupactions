module

public import LevelledHE.Lib.GTransition.Comparison
import CslibFrontier.Computability.Circuit.Boolean.Word

@[expose] public section

namespace LevelledHE.Lib.GLevelledAlt

open G G.TransitionArithmetic P2
open Lib.GTransition (readWire setWire readWire_set_same readWire_set_other cnot_apply flip_apply
  reversible_foldl_reverse xorLessThan_apply xorLessThan_wellFormed swapRegisters_wellFormed)

private def plusCarry (b : ℕ) : ℕ := 1 + 2 * b + (b + 1)
private def wrapCarry (b : ℕ) : ℕ := plusCarry b + (b + 1)
private def validFlag (b : ℕ) : ℕ := wrapCarry b + (b + 1)
private def belowFlag (b : ℕ) : ℕ := validFlag b + 1
private def activeFlag (b : ℕ) : ℕ := belowFlag b + 1
private def addFlag (b : ℕ) : ℕ := activeFlag b + 1
private def wrapFlag (b : ℕ) : ℕ := addFlag b + 1

private def nextCarryGates (input constant work i : ℕ) : List ReversibleGate :=
  if constant.testBit i then orInto (input + i) (work + i) (work + i + 1)
  else [.toffoli (input + i) (work + i) (work + i + 1)]

private theorem carries_eq (b input constant work : ℕ) :
    carries b input constant work = (List.range b).flatMap (nextCarryGates input constant work) := rfl

private theorem nextCarryGates_wellFormed {n input work i constant : ℕ}
    (h₁ : input + i < work + i) (h₂ : work + i + 1 < n) :
    ∀ g ∈ nextCarryGates input constant work i, g.WellFormed n := by
  intro g hg
  unfold nextCarryGates at hg
  split at hg <;> simp only [orInto, List.mem_cons, List.not_mem_nil, or_false] at hg
  · rcases hg with rfl | rfl | rfl <;> simp only [ReversibleGate.WellFormed] <;> omega
  · subst g
    simp only [ReversibleGate.WellFormed]
    omega

private theorem carries_wellFormed {n b input constant work : ℕ}
    (h₁ : input < work) (h₂ : work + b < n) :
    ∀ g ∈ carries b input constant work, g.WellFormed n := by
  intro g hg
  rw [carries_eq, List.mem_flatMap] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have := List.mem_range.mp hi
  exact nextCarryGates_wellFormed (by omega) (by omega) g hg

private def modularFlags (b : ℕ) : List ReversibleGate :=
  [.toffoli 0 (validFlag b) (activeFlag b), .toffoli (activeFlag b) (belowFlag b) (addFlag b),
    .flip (belowFlag b), .toffoli (activeFlag b) (belowFlag b) (wrapFlag b), .flip (belowFlag b)]

private def modularCompute (b order offset : ℕ) : List ReversibleGate :=
  xorLessThan b 1 order (1 + 2 * b) (validFlag b) ++
    xorLessThan b 1 (order - offset) (1 + 2 * b) (belowFlag b) ++ modularFlags b ++
    carries b 1 offset (plusCarry b) ++ carries b 1 (2 ^ b - (order - offset)) (wrapCarry b)

private def modularCopyBit (b order offset i : ℕ) : List ReversibleGate :=
  let target := 1 + b + i
  [.cnot (1 + i) target, .toffoli (addFlag b) (plusCarry b + i) target,
    .toffoli (wrapFlag b) (wrapCarry b + i) target] ++
    (if offset.testBit i then [.cnot (addFlag b) target] else []) ++
    (if (2 ^ b - (order - offset)).testBit i then [.cnot (wrapFlag b) target] else [])

private def modularCopy (b order offset : ℕ) : List ReversibleGate :=
  (List.range b).flatMap (modularCopyBit b order offset)

private theorem xorModularAddition_eq (b order offset : ℕ) :
    xorModularAddition b order offset 1 (1 + b) (1 + 2 * b) =
      modularCompute b order offset ++ modularCopy b order offset ++
        (modularCompute b order offset).reverse := rfl

private theorem flags_wellFormed (b : ℕ) :
    ∀ g ∈ modularFlags b, g.WellFormed (trialTestQubits b) := by
  intro g hg
  simp only [modularFlags, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ReversibleGate.WellFormed, trialTestQubits, plusCarry, wrapCarry, validFlag,
      belowFlag, activeFlag, addFlag, wrapFlag] <;> omega

private theorem compute_wellFormed (b order offset : ℕ) :
    ∀ g ∈ modularCompute b order offset, g.WellFormed (trialTestQubits b) := by
  intro g hg
  simp only [modularCompute, List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg)
  · apply xorLessThan_wellFormed (by omega) ?_ ?_ ?_ g hg <;>
      simp only [trialTestQubits, validFlag, wrapCarry, plusCarry] <;> omega
  · apply xorLessThan_wellFormed (by omega) ?_ ?_ ?_ g hg <;>
      simp only [trialTestQubits, belowFlag, validFlag, wrapCarry, plusCarry] <;> omega
  · exact flags_wellFormed b g hg
  · apply carries_wellFormed ?_ ?_ g hg <;>
      simp only [trialTestQubits, plusCarry] <;> omega
  · apply carries_wellFormed ?_ ?_ g hg <;>
      simp only [trialTestQubits, wrapCarry, plusCarry] <;> omega

private theorem copy_wellFormed (b order offset : ℕ) :
    ∀ g ∈ modularCopy b order offset, g.WellFormed (trialTestQubits b) := by
  intro g hg
  change g ∈ (List.range b).flatMap _ at hg
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  have hi' := List.mem_range.mp hi
  cases h₁ : offset.testBit i <;>
  cases h₂ : (2 ^ b - (order - offset)).testBit i <;>
    simp [modularCopyBit, h₁, h₂] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ReversibleGate.WellFormed, trialTestQubits, plusCarry, wrapCarry, validFlag,
      belowFlag, activeFlag, addFlag, wrapFlag] <;> omega

private theorem modularAddition_wellFormed (b order offset : ℕ) :
    ∀ g ∈ xorModularAddition b order offset 1 (1 + b) (1 + 2 * b),
      g.WellFormed (trialTestQubits b) := by
  intro g hg
  simp only [xorModularAddition_eq, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact compute_wellFormed b order offset g hg
  · exact copy_wellFormed b order offset g hg
  · exact compute_wellFormed b order offset g hg

theorem controlledTranslation_wellFormed (b order constant : ℕ) :
    ∀ g ∈ (controlledTranslation b order constant).gates, g.WellFormed (trialTestQubits b) := by
  intro g hg
  simp only [controlledTranslation, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact modularAddition_wellFormed b order _ g hg
  · exact swapRegisters_wellFormed (by unfold trialTestQubits; omega)
      (by unfold trialTestQubits; omega) (by omega) g hg
  · exact modularAddition_wellFormed b order _ g hg

private abbrev runGates {n : ℕ} (gates : List ReversibleGate) (w : QWord n) : QWord n :=
  gates.foldl (fun w g => g.apply w) w

private theorem toffoli_apply {n c d t : ℕ} (w : QWord n) :
    (ReversibleGate.toffoli c d t).apply w =
      setWire w t (readWire w t ^^ (readWire w c && readWire w d)) := by
  funext i
  by_cases hi : i.val = t
  · subst t
    simp [ReversibleGate.apply, setWire, readWire, i.isLt]
  · simp [ReversibleGate.apply, setWire, hi]

private theorem setWire_twice {n i : ℕ} (w : QWord n) (a b : Bool) :
    setWire (setWire w i a) i b = setWire w i b := by
  funext j
  by_cases h : j.val = i <;> simp [setWire, h]

private theorem orInto_apply {n c d t : ℕ} (w : QWord n)
    (ht : t < n) (hc : c ≠ t) (hd : d ≠ t) :
    runGates (orInto c d t) w = setWire w t (readWire w t ^^ (readWire w c || readWire w d)) := by
  simp only [orInto, List.foldl_cons, List.foldl_nil, cnot_apply, toffoli_apply,
    readWire_set_same _ ht, readWire_set_other _ hc, readWire_set_other _ hd, setWire_twice]
  cases readWire w t <;> cases readWire w c <;> cases readWire w d <;> rfl

private theorem nextCarryGates_apply {n input constant work i : ℕ} (w : QWord n)
    (hsep : input < work) (hWork : work + i + 1 < n) :
    runGates (nextCarryGates input constant work i) w =
      setWire w (work + i + 1) (readWire w (work + i + 1) ^^
        Bool.atLeastTwo (readWire w (input + i)) (constant.testBit i) (readWire w (work + i))) := by
  unfold nextCarryGates
  cases hc : constant.testBit i
  · simp only [Bool.false_eq_true, ite_false, List.foldl_cons, List.foldl_nil,
      toffoli_apply, Bool.atLeastTwo_false_mid]
  · simp only [ite_true, Bool.atLeastTwo_true_mid]
    exact orInto_apply w hWork (by omega) (by omega)

private theorem carries_wire {n b input work constant : ℕ} (w : QWord n) (a c : BitVec b)
    (hsep : input + b ≤ work) (hWork : work + b < n)
    (hc : ∀ i < b, constant.testBit i = c.getLsbD i)
    (hIn : ∀ i < b, readWire w (input + i) = a.getLsbD i)
    (hZero : ∀ i ≤ b, readWire w (work + i) = false) :
    ∀ k ≤ b, ∀ j,
      readWire (runGates (carries k input constant work) w) j =
        if work < j ∧ j ≤ work + k then BitVec.carry (j - work) a c false else readWire w j := by
  intro k hk
  induction k with
  | zero =>
    intro j
    simp [carries, show ¬(work < j ∧ j ≤ work) by omega]
  | succ k ih =>
    intro j
    have hk' : k < b := by omega
    have hw : work + k + 1 < n := by omega
    have hsep' : input < work := by omega
    let prev := runGates (carries k input constant work) w
    simp only [carries_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton, runGates, List.foldl_append]
    rw [← carries_eq]
    change readWire (runGates (nextCarryGates input constant work k) prev) j = _
    rw [nextCarryGates_apply _ hsep' hw]
    by_cases hj : j = work + k + 1
    · subst j
      rw [readWire_set_same _ hw, ite_eq_left (by omega : work < work + k + 1 ∧ work + k + 1 ≤ work + (k + 1))]
      have hPrevNext : readWire prev (work + k + 1) = false := by
        rw [show readWire prev (work + k + 1) = _ from ih hk'.le _,
          ite_eq_right (by omega : ¬(work < work + k + 1 ∧ work + k + 1 ≤ work + k))]
        exact hZero (k + 1) hk
      have hPrevIn : readWire prev (input + k) = a.getLsbD k := by
        rw [show readWire prev (input + k) = _ from ih hk'.le _,
          ite_eq_right (by omega : ¬(work < input + k ∧ input + k ≤ work + k))]
        exact hIn k hk'
      have hPrevCarry : readWire prev (work + k) = BitVec.carry k a c false := by
        rw [show readWire prev (work + k) = _ from ih hk'.le _]
        by_cases hk0 : k = 0
        · subst k
          simpa using hZero 0 (Nat.zero_le b)
        · rw [ite_eq_left (by omega : work < work + k ∧ work + k ≤ work + k), Nat.add_sub_cancel_left]
      rw [hPrevNext, hPrevIn, hPrevCarry, Bool.false_xor, hc _ hk']
      change Bool.atLeastTwo (a.getLsbD k) (c.getLsbD k) (BitVec.carry k a c false) =
        BitVec.carry (work + k + 1 - work) a c false
      rw [show work + k + 1 - work = k + 1 by omega, BitVec.carry_succ]
    · rw [readWire_set_other _ hj]
      exact (ih hk'.le j).trans (if_congr (by omega) rfl rfl)

private theorem flags_wire {b : ℕ} (w : QWord (trialTestQubits b))
    (ha : readWire w (activeFlag b) = false)
    (hd : readWire w (addFlag b) = false) (hw : readWire w (wrapFlag b) = false)
    (j : ℕ) :
    readWire (runGates (modularFlags b) w) j =
      if j = activeFlag b then readWire w 0 && readWire w (validFlag b)
      else if j = addFlag b then
        (readWire w 0 && readWire w (validFlag b)) && readWire w (belowFlag b)
      else if j = wrapFlag b then
        (readWire w 0 && readWire w (validFlag b)) && !readWire w (belowFlag b)
      else readWire w j := by
  simp only [modularFlags, runGates, List.foldl_cons, List.foldl_nil, toffoli_apply, flip_apply]
  by_cases h₁ : j = activeFlag b <;>
    by_cases h₂ : j = addFlag b <;>
    by_cases h₃ : j = wrapFlag b <;>
    by_cases h₄ : j = belowFlag b <;>
    try (exfalso; simp only [wrapFlag, addFlag, activeFlag, belowFlag] at *; omega)
  all_goals try subst j
  all_goals simp (disch := (simp only [trialTestQubits, wrapFlag, addFlag, activeFlag, belowFlag,
      validFlag, wrapCarry, plusCarry] at *; omega)) only
      [readWire_set_same, readWire_set_other, ha, hd, hw, Bool.false_xor, Bool.not_not, ite_true, ite_eq_right]

private theorem runGates_append {n : ℕ} (a b : List ReversibleGate) (w : QWord n) :
    runGates (a ++ b) w = runGates b (runGates a w) := List.foldl_append

private theorem readWire_set_cases {n target j : ℕ} (w : QWord n) (bit : Bool) (h : target < n) :
    readWire (setWire w target bit) j = if j = target then bit else readWire w j := by
  by_cases hj : j = target
  · subst j
    simp [h]
  · simp [hj]

private theorem modularCompares_apply {b order offset a : ℕ}
    (w : QWord (trialTestQubits b)) (ha : a < 2^b)
    (hIn : ∀ i < b, readWire w (1 + i) = a.testBit i)
    (hZero : ∀ i, 1 + 2 * b ≤ i → readWire w i = false) :
    runGates (xorLessThan b 1 order (1 + 2 * b) (validFlag b) ++
      xorLessThan b 1 (order - offset) (1 + 2 * b) (belowFlag b)) w =
        setWire (setWire w (validFlag b) (decide (a < order))) (belowFlag b)
          (decide (a < order - offset)) := by
  have hWork : 1 + 2 * b + b < trialTestQubits b := by unfold trialTestQubits; omega
  have hvEnd : 1 + 2 * b + b < validFlag b := by unfold validFlag wrapCarry plusCarry; omega
  have hbEnd : 1 + 2 * b + b < belowFlag b := Nat.lt_trans hvEnd (Nat.lt_succ_self _)
  have hVZero := hZero (validFlag b) (by unfold validFlag wrapCarry plusCarry; omega)
  have hBZero := hZero (belowFlag b) (by unfold belowFlag validFlag wrapCarry plusCarry; omega)
  simp only [runGates, List.foldl_append]
  rw [xorLessThan_apply (bound := order) w ha (by omega) hWork (Or.inr (by omega)) (Or.inr hvEnd) hIn
    (fun i _ => hZero _ (by omega)), hVZero, Bool.false_xor]
  rw [xorLessThan_apply (bound := order - offset) _ ha (by omega) hWork (Or.inr (by omega)) (Or.inr hbEnd)]
  · rw [readWire_set_other _ (by unfold belowFlag; omega), hBZero, Bool.false_xor]
  · intro i hi
    rw [readWire_set_other _ (by unfold validFlag wrapCarry plusCarry; omega), hIn i hi]
  · intro i hi
    rw [readWire_set_other _ (by omega), hZero _ (by omega)]

private def comparedBits {b : ℕ} (w : QWord (trialTestQubits b)) (order offset a j : ℕ) : Bool :=
  if j = validFlag b then decide (a < order)
  else if j = belowFlag b then decide (a < order - offset)
  else readWire w j

private def flagsBits {b : ℕ} (w : QWord (trialTestQubits b)) (order offset a j : ℕ) : Bool :=
  let control := readWire w 0 && decide (a < order)
  if j = activeFlag b then control
  else if j = addFlag b then control && decide (a < order - offset)
  else if j = wrapFlag b then control && !decide (a < order - offset)
  else comparedBits w order offset a j

private theorem compute_wire {b order offset a : ℕ}
    (w : QWord (trialTestQubits b)) (ha : a < 2^b)
    (hIn : ∀ i < b, readWire w (1 + i) = a.testBit i)
    (hZero : ∀ i, 1 + 2 * b ≤ i → readWire w i = false) (j : ℕ) :
    readWire (runGates (modularCompute b order offset) w) j =
      if wrapCarry b < j ∧ j ≤ wrapCarry b + b then
        BitVec.carry (j - wrapCarry b) (BitVec.ofNat b a) (BitVec.ofNat b (2^b - (order - offset))) false
      else if plusCarry b < j ∧ j ≤ plusCarry b + b then
        BitVec.carry (j - plusCarry b) (BitVec.ofNat b a) (BitVec.ofNat b offset) false
      else flagsBits w order offset a j := by
  let n := trialTestQubits b
  let cmp := setWire (setWire w (validFlag b) (decide (a < order))) (belowFlag b)
    (decide (a < order - offset))
  let flagged := runGates (modularFlags b) cmp
  have hCmp (j : ℕ) : readWire cmp j = comparedBits w order offset a j := by
    unfold cmp comparedBits
    simp only [readWire_set_cases _ _ (show belowFlag b < n by
        dsimp only [n, trialTestQubits, belowFlag, validFlag, wrapCarry, plusCarry]; omega),
      readWire_set_cases _ _ (show validFlag b < n by
        dsimp only [n, trialTestQubits, validFlag, wrapCarry, plusCarry]; omega)]
    by_cases hv : j = validFlag b
    · subst j
      simp only [ite_eq_right (show validFlag b ≠ belowFlag b by unfold belowFlag; omega), ite_true]
    · simp [hv]
  have hFlags (j : ℕ) : readWire flagged j = flagsBits w order offset a j := by
    unfold flagged flagsBits
    rw [flags_wire]
    · simp only [hCmp, comparedBits]
      simp (disch := (simp only [validFlag, belowFlag, wrapCarry, plusCarry] at *; omega)) only
        [ite_eq_right, ite_true]
    · rw [hCmp]
      simp (disch := (simp only [activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only
        [comparedBits, ite_eq_right, hZero]
    · rw [hCmp]
      simp (disch := (simp only [addFlag, activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only
        [comparedBits, ite_eq_right, hZero]
    · rw [hCmp]
      simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only [comparedBits, ite_eq_right, hZero]
  have hFlagInput (i : ℕ) (hi : i < b) : readWire flagged (1 + i) = (BitVec.ofNat b a).getLsbD i := by
    rw [hFlags]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only [flagsBits, comparedBits, ite_eq_right, hIn i hi, BitVec.getLsbD,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
  have hPlusZero (i : ℕ) (hi : i ≤ b) : readWire flagged (plusCarry b + i) = false := by
    rw [hFlags]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only [flagsBits, comparedBits, ite_eq_right, hZero]
  have hWrapZero (i : ℕ) (hi : i ≤ b) : readWire flagged (wrapCarry b + i) = false := by
    rw [hFlags]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag, wrapCarry, plusCarry] at *; omega)) only [flagsBits, comparedBits, ite_eq_right, hZero]
  let plus := runGates (carries b 1 offset (plusCarry b)) flagged
  have hPlus (j : ℕ) : readWire plus j =
      if plusCarry b < j ∧ j ≤ plusCarry b + b then
        BitVec.carry (j - plusCarry b) (BitVec.ofNat b a) (BitVec.ofNat b offset) false
      else flagsBits w order offset a j := by
    have hw : plusCarry b + b < n := by dsimp only [n, trialTestQubits, plusCarry]; omega
    have hs : 1 + b ≤ plusCarry b := by unfold plusCarry; omega
    simpa only [hFlags] using
      carries_wire (constant := offset) flagged (BitVec.ofNat b a) (BitVec.ofNat b offset) hs hw
        (fun i hi => by simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi]) hFlagInput hPlusZero b (Nat.le_refl _) j
  have hPlusInput (i : ℕ) (hi : i < b) : readWire plus (1 + i) = (BitVec.ofNat b a).getLsbD i := by
    rw [hPlus, ite_eq_right (by unfold plusCarry; omega)]
    rw [← hFlags]
    exact hFlagInput i hi
  have hPlusWrap (i : ℕ) (hi : i ≤ b) : readWire plus (wrapCarry b + i) = false := by
    rw [hPlus, ite_eq_right (by unfold wrapCarry; omega), ← hFlags]
    exact hWrapZero i hi
  unfold modularCompute
  simp only [runGates_append]
  rw [← runGates_append (xorLessThan b 1 order _ _) (xorLessThan b 1 (order - offset) _ _),
    modularCompares_apply w ha hIn hZero]
  change readWire (runGates (carries b 1 (2^b - (order - offset)) (wrapCarry b)) plus) j = _
  have hw : wrapCarry b + b < n := by dsimp only [n, trialTestQubits, wrapCarry, plusCarry]; omega
  have hs : 1 + b ≤ wrapCarry b := by unfold wrapCarry plusCarry; omega
  simpa only [hPlus] using
    carries_wire (constant := 2^b - (order - offset)) plus (BitVec.ofNat b a)
      (BitVec.ofNat b (2^b - (order - offset))) hs hw
      (fun i hi => by simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi]) hPlusInput hPlusWrap b (Nat.le_refl _) j

private def copyBitValue {b : ℕ} (w : QWord (trialTestQubits b)) (order offset i : ℕ) : Bool :=
  readWire w (1 + i) ^^
    ((readWire w (addFlag b) &&
      (readWire w (plusCarry b + i) ^^ offset.testBit i)) ^^
    (readWire w (wrapFlag b) &&
      (readWire w (wrapCarry b + i) ^^ (2 ^ b - (order - offset)).testBit i)))

private theorem modularCopyBit_apply {b order offset i : ℕ}
    (w : QWord (trialTestQubits b)) (hi : i < b) :
    runGates (modularCopyBit b order offset i) w =
      setWire w (1 + b + i) (readWire w (1 + b + i) ^^ copyBitValue w order offset i) := by
  cases h₁ : offset.testBit i <;>
    cases h₂ : (2^b - (order - offset)).testBit i <;>
    simp (disch := (simp only [trialTestQubits, wrapFlag, addFlag, activeFlag, belowFlag,
      validFlag, wrapCarry, plusCarry] at *; omega)) only
      [modularCopyBit, copyBitValue, h₁, h₂, Bool.false_eq_true, ite_false, ite_true,
        List.append_nil, List.cons_append, List.nil_append, runGates, List.foldl_cons, List.foldl_nil,
        cnot_apply, toffoli_apply, setWire_twice, readWire_set_same, readWire_set_other] <;>
    cases readWire w (1 + b + i) <;> cases readWire w (1 + i) <;>
    cases readWire w (addFlag b) <;> cases readWire w (wrapFlag b) <;>
    cases readWire w (plusCarry b + i) <;> cases readWire w (wrapCarry b + i) <;> rfl

private theorem modularCopy_wire {b order offset : ℕ} (w : QWord (trialTestQubits b)) :
    ∀ k ≤ b, ∀ j, readWire (runGates ((List.range k).flatMap (modularCopyBit b order offset)) w) j =
      if 1 + b ≤ j ∧ j < 1 + b + k then readWire w j ^^ copyBitValue w order offset (j - (1 + b))
      else readWire w j := by
  intro k hk
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    have hk' : k < b := by omega
    let prev := runGates ((List.range k).flatMap (modularCopyBit b order offset)) w
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, runGates_append, modularCopyBit_apply _ hk']
    change readWire (setWire prev (1 + b + k)
      (readWire prev (1 + b + k) ^^ copyBitValue prev order offset k)) j = _
    by_cases hj : j = 1 + b + k
    · subst j
      have hOld : readWire prev (1 + b + k) = readWire w (1 + b + k) := by
        rw [show readWire prev (1 + b + k) = _ from ih hk'.le _, ite_eq_right (by omega)]
      have hBit : copyBitValue prev order offset k = copyBitValue w order offset k := by
        unfold copyBitValue
        have unchanged (j : ℕ) (hj : ¬(1 + b ≤ j ∧ j < 1 + b + k)) :
            readWire prev j = readWire w j :=
          (ih hk'.le j).trans (ite_eq_right hj)
        rw [unchanged (1 + k) (by omega),
          unchanged (addFlag b) (by unfold addFlag activeFlag belowFlag validFlag wrapCarry plusCarry; omega),
          unchanged (wrapFlag b) (by unfold wrapFlag addFlag activeFlag belowFlag validFlag wrapCarry plusCarry; omega),
          unchanged (plusCarry b + k) (by unfold plusCarry; omega),
          unchanged (wrapCarry b + k) (by unfold wrapCarry plusCarry; omega)]
      rw [readWire_set_same _ (by unfold trialTestQubits; omega), ite_eq_left (by omega), hOld, hBit,
        Nat.add_sub_cancel_left]
    · rw [readWire_set_other _ hj]
      exact (ih hk'.le j).trans (if_congr (by omega) rfl rfl)

private def modularValue (control : Bool) (order offset a : ℕ) : ℕ :=
  if control && decide (a < order) then (a + offset) % order else a

private theorem sumBit {b a c i : ℕ} (hi : i < b) :
    ((a + c) % 2 ^ b).testBit i =
      (a.testBit i ^^ (BitVec.carry i (BitVec.ofNat b a) (BitVec.ofNat b c) false ^^ c.testBit i)) := by
  simpa only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
    Bool.xor_comm (c.testBit i)] using
      BitVec.getLsbD_add hi (BitVec.ofNat b a) (BitVec.ofNat b c)

private theorem copyBitValue_compute {b order offset a : ℕ}
    (w : QWord (trialTestQubits b)) (ha : a < 2^b) (horder : order ≤ 2^b)
    (hoffset : offset < order)
    (hIn : ∀ i < b, readWire w (1 + i) = a.testBit i)
    (hZero : ∀ i, 1 + 2 * b ≤ i → readWire w i = false) (i : ℕ) (hi : i < b) :
    copyBitValue (runGates (modularCompute b order offset) w) order offset i =
      (modularValue (readWire w 0) order offset a).testBit i := by
  have hCompute := compute_wire (order := order) (offset := offset) w ha hIn hZero
  have hPlus : readWire (runGates (modularCompute b order offset) w) (plusCarry b + i) =
      BitVec.carry i (BitVec.ofNat b a) (BitVec.ofNat b offset) false := by
    rw [hCompute, ite_eq_right (by unfold wrapCarry; omega)]
    by_cases h : i = 0
    · subst i
      simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
        wrapCarry, plusCarry] at *; omega)) only [Nat.add_zero, Nat.lt_irrefl, false_and,
        ite_false, flagsBits, comparedBits, ite_eq_right, hZero, BitVec.carry_zero]
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hWrap : readWire (runGates (modularCompute b order offset) w) (wrapCarry b + i) =
      BitVec.carry i (BitVec.ofNat b a) (BitVec.ofNat b (2^b - (order - offset))) false := by
    rw [hCompute]
    by_cases h : i = 0
    · subst i
      simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
        wrapCarry, plusCarry] at *; omega)) only [Nat.add_zero, Nat.lt_irrefl, false_and,
        ite_false, flagsBits, comparedBits, ite_eq_right, hZero, BitVec.carry_zero]
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  unfold copyBitValue
  rw [hPlus, hWrap]
  have hIn' : readWire (runGates (modularCompute b order offset) w) (1+i) = a.testBit i := by
    rw [hCompute]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
      wrapCarry, plusCarry] at *; omega)) only [flagsBits, comparedBits, ite_eq_right, hIn i hi]
  have hAdd : readWire (runGates (modularCompute b order offset) w) (addFlag b) =
      ((readWire w 0 && decide (a < order)) && decide (a < order - offset)) := by
    rw [hCompute]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
      wrapCarry, plusCarry] at *; omega)) only [flagsBits, ite_eq_right, ite_true]
  have hWrapFlag : readWire (runGates (modularCompute b order offset) w) (wrapFlag b) =
      ((readWire w 0 && decide (a < order)) && !decide (a < order - offset)) := by
    rw [hCompute]
    simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
      wrapCarry, plusCarry] at *; omega)) only [flagsBits, ite_eq_right, ite_true]
  rw [hIn', hAdd, hWrapFlag]
  unfold modularValue
  cases hActive : readWire w 0 && decide (a < order)
  · simp
  have hValid : a < order := of_decide_eq_true (Bool.and_eq_true_iff.mp hActive).2
  by_cases hBelow : a < order - offset
  · have hs : a + offset < order := by omega
    simp only [hBelow, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.xor_false, ite_true, Nat.mod_eq_of_lt hs]
    rw [← sumBit (b := b) hi, Nat.mod_eq_of_lt (hs.trans_le horder)]
  · have hz : (a + offset) % order = a - (order - offset) := by
      have h := Nat.mod_eq_sub_mod (a := a + offset) (b := order) (by omega)
      rw [h, Nat.mod_eq_of_lt (by omega), show a + offset - order = a - (order - offset) by omega]
    have hw : (a + (2^b - (order - offset))) % 2^b = a - (order - offset) := by
      rw [show a + (2^b - (order - offset)) = a - (order - offset) + 2^b by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hBelow, decide_false, Bool.true_and, Bool.false_and, Bool.not_false,
      Bool.false_xor, ite_true, hz]
    rw [← sumBit (b := b) hi, hw]

private theorem modularAddition_wire {b order offset a : ℕ}
    (w : QWord (trialTestQubits b)) (ha : a < 2^b) (horder : order ≤ 2^b)
    (hoffset : offset < order)
    (hIn : ∀ i < b, readWire w (1 + i) = a.testBit i)
    (hZero : ∀ i, 1 + 2 * b ≤ i → readWire w i = false) (j : ℕ) :
    readWire (runGates (xorModularAddition b order offset 1 (1+b) (1+2*b)) w) j =
      if 1+b ≤ j ∧ j < 1+2*b then
        readWire w j ^^ (modularValue (readWire w 0) order offset a).testBit (j-(1+b))
      else readWire w j := by
  let newWord : QWord (trialTestQubits b) := fun i =>
    if 1+b ≤ i.val ∧ i.val < 1+2*b then
      w i ^^ (modularValue (readWire w 0) order offset a).testBit (i.val-(1+b))
    else w i
  have hNew (j : ℕ) : readWire newWord j =
      if 1+b ≤ j ∧ j < 1+2*b then
        readWire w j ^^ (modularValue (readWire w 0) order offset a).testBit (j-(1+b))
      else readWire w j := by
    by_cases hj : j < trialTestQubits b
    · simp only [readWire, dite_eq_left hj, newWord]
    · simp only [readWire, dite_eq_right hj, ite_eq_right (show ¬(1+b ≤ j ∧ j < 1+2*b) by
        unfold trialTestQubits at hj; omega)]
  have hNewIn : ∀ i < b, readWire newWord (1+i) = a.testBit i := by
    intro i hi
    rw [hNew, ite_eq_right (by omega), hIn i hi]
  have hNewZero : ∀ i, 1+2*b ≤ i → readWire newWord i = false := by
    intro i hi
    rw [hNew, ite_eq_right (by omega), hZero i hi]
  let compute := modularCompute b order offset
  have hNewControl : readWire newWord 0 = readWire w 0 := by
    rw [hNew, ite_eq_right (by omega)]
  have hFold : runGates (modularCopy b order offset) (runGates compute w) =
      runGates compute newWord := by
    funext i
    have hcopy := modularCopy_wire (order := order) (offset := offset) (runGates compute w) b (Nat.le_refl b) i.val
    have hcw := compute_wire (order := order) (offset := offset) w ha hIn hZero i.val
    have hcn := compute_wire (order := order) (offset := offset) newWord ha hNewIn hNewZero i.val
    suffices readWire (runGates (modularCopy b order offset) (runGates compute w)) i.val =
        readWire (runGates compute newWord) i.val by
      simpa only [readWire, dite_eq_left i.isLt] using this
    rw [modularCopy, hcopy]
    by_cases hj : 1+b ≤ i.val ∧ i.val < 1+2*b
    · rw [ite_eq_left (by omega), copyBitValue_compute w ha horder hoffset hIn hZero _ (by omega)]
      change (readWire (runGates (modularCompute b order offset) w) i.val ^^ _) =
        readWire (runGates (modularCompute b order offset) newWord) i.val
      rw [hcw, hcn]
      simp (disch := (simp only [wrapFlag, addFlag, activeFlag, belowFlag, validFlag,
        wrapCarry, plusCarry] at *; omega)) only [flagsBits, comparedBits, ite_eq_right]
      rw [hNew, ite_eq_left hj]
    · rw [ite_eq_right (by omega)]
      change readWire (runGates (modularCompute b order offset) w) i.val =
        readWire (runGates (modularCompute b order offset) newWord) i.val
      rw [hcw, hcn]
      split <;> try rfl
      split <;> try rfl
      rw [flagsBits, flagsBits, hNewControl, comparedBits, comparedBits, hNew, ite_eq_right hj]
  rw [xorModularAddition_eq, runGates_append, runGates_append]
  change readWire (runGates compute.reverse (runGates (modularCopy b order offset)
    (runGates compute w))) j = _
  rw [hFold]
  have hCancel : runGates compute.reverse (runGates compute newWord) = newWord :=
    reversible_foldl_reverse compute (compute_wellFormed b order offset) newWord
  rw [hCancel, hNew]

private theorem registerSwap_wire {b : ℕ} (w : QWord (trialTestQubits b)) (j : ℕ) :
    readWire (runGates (swapRegisters b 1 (1+b)) w) j =
      if 1 ≤ j ∧ j < 1+b then readWire w (1+b+(j-1))
      else if 1+b ≤ j ∧ j < 1+2*b then readWire w (1+(j-(1+b)))
      else readWire w j := by
  by_cases hj : j < trialTestQubits b
  · have h := Lib.GTransition.swapRegisters_apply (count := b) (first := 1) (second := 1+b)
      w (by unfold trialTestQubits; omega) (by unfold trialTestQubits; omega) (Or.inl (by omega))
      ⟨j, hj⟩
    simpa only [readWire, dite_eq_left hj, show 1+b+b = 1+2*b by omega] using h
  · simp only [readWire, dite_eq_right hj,
      ite_eq_right (show ¬(1 ≤ j ∧ j < 1+b) by unfold trialTestQubits at hj; omega),
      ite_eq_right (show ¬(1+b ≤ j ∧ j < 1+2*b) by unfold trialTestQubits at hj; omega)]

private theorem modularValue_eq_val {order offset : ℕ} [NeZero order]
    (control : Bool) (g : ZMod order) (ho : offset < order) :
    modularValue control order offset g.val =
      (if control then g + (offset : ZMod order) else g).val := by
  cases control <;>
    simp [modularValue, g.val_lt, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt ho]

/-- The reversible translation shifts the valid actor register and clears every work wire. -/
theorem controlledTranslation_apply {b order constant : ℕ} [NeZero order]
    (hb : order ≤ 2 ^ b) (g : ZMod order) (w : QWord (trialTestQubits b))
    (hinput : ∀ i : Fin b, readWire w (1+i.val) = groupEncoding hb g i)
    (hzero : ∀ i, 1+b ≤ i → readWire w i = false) :
    let result := (controlledTranslation b order constant).gates.foldl (fun w g => g.apply w) w
    (readWire result 0 = readWire w 0) ∧
      (∀ i : Fin b, readWire result (1+i.val) =
        groupEncoding hb (if readWire w 0 then g - (constant : ZMod order) else g) i) ∧
      (∀ i, 1+b ≤ i → readWire result i = false) := by
  let backward := constant % order
  let forward := (order - backward) % order
  let control := readWire w 0
  let shifted := if control then g - (constant : ZMod order) else g
  have ho : 0 < order := Nat.pos_of_ne_zero (NeZero.ne _)
  have hBackward : backward < order := Nat.mod_lt _ ho
  have hForward : forward < order := Nat.mod_lt _ ho
  have hBackwardCast : (backward : ZMod order) = (constant : ZMod order) := by
    change ((constant % order : ℕ) : ZMod order) = _
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  have hForwardCast : (forward : ZMod order) = -(constant : ZMod order) := by
    have h : ((order - backward : ℕ) : ZMod order) + (backward : ZMod order) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hBackward.le, ZMod.natCast_self]
    unfold forward
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, ← hBackwardCast]
    exact eq_neg_of_add_eq_zero_left h
  let first := runGates (xorModularAddition b order forward 1 (1+b) (1+2*b)) w
  let swapped := runGates (swapRegisters b 1 (1+b)) first
  have hFirst (i : ℕ) : readWire first i =
      if 1+b ≤ i ∧ i < 1+2*b then readWire w i ^^ shifted.val.testBit (i-(1+b))
      else readWire w i := by
    have h := modularAddition_wire (offset := forward) w (g.val_lt.trans_le hb) hb hForward
      (fun i hi => hinput ⟨i, hi⟩) (fun i hi => hzero i (by omega)) i
    rw [modularValue_eq_val control g hForward, hForwardCast, ← sub_eq_add_neg] at h
    exact h
  have hSwappedControl : readWire swapped 0 = control := by
    change readWire (runGates (swapRegisters b 1 (1+b)) first) 0 = _
    rw [registerSwap_wire, ite_eq_right (by omega), ite_eq_right (by omega), hFirst, ite_eq_right (by omega)]
  have hSwappedInput (i : ℕ) (hi : i < b) : readWire swapped (1+i) = shifted.val.testBit i := by
    change readWire (runGates (swapRegisters b 1 (1+b)) first) (1+i) = _
    rw [registerSwap_wire, ite_eq_left (by omega), Nat.add_sub_cancel_left, hFirst, ite_eq_left (by omega),
      hzero _ (by omega), Bool.false_xor, Nat.add_sub_cancel_left]
  have hSwappedOutput (i : ℕ) (hi : i < b) : readWire swapped (1+b+i) = g.val.testBit i := by
    change readWire (runGates (swapRegisters b 1 (1+b)) first) (1+b+i) = _
    rw [registerSwap_wire, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hFirst, ite_eq_right (by omega)]
    exact hinput ⟨i, hi⟩
  have hSwappedWork (i : ℕ) (hi : 1+2*b ≤ i) : readWire swapped i = false := by
    change readWire (runGates (swapRegisters b 1 (1+b)) first) i = _
    rw [registerSwap_wire, ite_eq_right (by omega), ite_eq_right (by omega), hFirst,
      ite_eq_right (by omega), hzero _ (by omega)]
  have hRestore : modularValue (readWire swapped 0) order backward shifted.val = g.val := by
    rw [hSwappedControl, modularValue_eq_val _ shifted hBackward, hBackwardCast]
    unfold shifted
    cases control <;> simp
  let last := runGates (xorModularAddition b order backward 1 (1+b) (1+2*b)) swapped
  have hLast (i : ℕ) : readWire last i =
      if 1+b ≤ i ∧ i < 1+2*b then readWire swapped i ^^ g.val.testBit (i-(1+b))
      else readWire swapped i := by
    have h := modularAddition_wire (offset := backward) swapped (shifted.val_lt.trans_le hb)
      hb hBackward hSwappedInput hSwappedWork i
    rw [hRestore] at h
    exact h
  have hResult : runGates (controlledTranslation b order constant).gates w = last := by
    change runGates ((_ ++ _) ++ _) w = _
    rw [runGates_append, runGates_append]
  refine ⟨?_, ?_, ?_⟩
  · change readWire (runGates (controlledTranslation b order constant).gates w) 0 = _
    rw [hResult, hLast, ite_eq_right (by omega), hSwappedControl]
  · intro i
    change readWire (runGates (controlledTranslation b order constant).gates w) (1+i.val) = _
    rw [hResult, hLast, ite_eq_right (by have := i.isLt; omega), hSwappedInput _ i.isLt]
    rfl
  · intro i hi
    change readWire (runGates (controlledTranslation b order constant).gates w) i = _
    rw [hResult, hLast]
    by_cases hi' : i < 1+2*b
    · rw [ite_eq_left ⟨hi, hi'⟩]
      rw [show readWire swapped i = g.val.testBit (i-(1+b)) by
        nth_rw 1 [show i = 1+b+(i-(1+b)) by omega]
        exact hSwappedOutput _ (by omega)]
      exact Bool.xor_self _
    · rw [ite_eq_right (by omega), hSwappedWork _ (by omega)]

end LevelledHE.Lib.GLevelledAlt

end
