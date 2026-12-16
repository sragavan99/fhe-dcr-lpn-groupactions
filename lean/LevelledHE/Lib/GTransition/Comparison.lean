module

public import LevelledHE.Defs.G.Trial
public import Mathlib.Data.List.Range

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G G.TransitionArithmetic P2

/-- Read a wire by its natural address, with the same convention as reversible gates. -/
def readWire {n : ℕ} (w : QWord n) (i : ℕ) : Bool := if h : i < n then w ⟨i, h⟩ else false

/-- Replace the bit at the given wire address. -/
def setWire {n : ℕ} (w : QWord n) (i : ℕ) (bit : Bool) : QWord n := fun j => if j.val = i then bit else w j

@[simp] theorem readWire_set_same {n i : ℕ} (w : QWord n) (hi : i < n) (z : Bool) :
    readWire (setWire w i z) i = z := by simp [readWire, setWire, hi]

@[simp] theorem readWire_set_other {n i j : ℕ} (w : QWord n) (hji : j ≠ i) (z : Bool) :
    readWire (setWire w i z) j = readWire w j := by simp [readWire, setWire, hji]

private theorem setWire_twice {n i : ℕ} (w : QWord n) (a b : Bool) :
    setWire (setWire w i a) i b = setWire w i b := by
  funext j
  by_cases h : j.val = i <;> simp [setWire, h]

private theorem setWire_self {n i : ℕ} (w : QWord n) : setWire w i (readWire w i) = w := by
  funext j
  by_cases h : j.val = i
  · subst i
    simp [setWire, readWire, j.isLt]
  · simp [setWire, h]

private theorem setWire_comm {n i j : ℕ} (w : QWord n) (h : i ≠ j) (x y : Bool) :
    setWire (setWire w i x) j y = setWire (setWire w j y) i x := by
  funext k
  by_cases hi : k.val = i
  · simp [setWire, hi, h]
  · by_cases hj : k.val = j <;> simp [setWire, hi, hj, h.symm]

/-- Boolean semantics of a reversible NOT. -/
theorem flip_apply {n t : ℕ} (w : QWord n) :
    (ReversibleGate.flip t).apply w = setWire w t (!readWire w t) := by
  funext i
  by_cases hi : i.val = t
  · subst t
    simp [ReversibleGate.apply, setWire, readWire, i.isLt]
  · simp [ReversibleGate.apply, setWire, hi]

/-- Boolean semantics of a reversible controlled NOT. -/
theorem cnot_apply {n c t : ℕ} (w : QWord n) :
    (ReversibleGate.cnot c t).apply w = setWire w t (readWire w t ^^ readWire w c) := by
  funext i
  by_cases hi : i.val = t
  · subst t
    simp [ReversibleGate.apply, setWire, readWire, i.isLt]
  · simp [ReversibleGate.apply, setWire, hi]

private theorem toffoli_apply {n c d t : ℕ} (w : QWord n) :
    (ReversibleGate.toffoli c d t).apply w = setWire w t (readWire w t ^^ (readWire w c && readWire w d)) := by
  funext i
  by_cases hi : i.val = t
  · subst t
    simp [ReversibleGate.apply, setWire, readWire, i.isLt]
  · simp [ReversibleGate.apply, setWire, hi]

/-- Each individual well-formed reversible command is an involution on the register. -/
theorem reversible_involutive {n : ℕ} (g : ReversibleGate) (valid : g.WellFormed n) :
    Function.Involutive (g.apply : QWord n → QWord n) := by
  intro w
  cases g with
  | flip t =>
    have ht : t < n := valid
    rw [flip_apply, flip_apply, readWire_set_same _ ht, setWire_twice, Bool.not_not, setWire_self]
  | cnot c t =>
    obtain ⟨hc, ht, hct⟩ := valid
    rw [cnot_apply, cnot_apply, readWire_set_same _ ht, readWire_set_other _ hct,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, setWire_twice, setWire_self]
  | toffoli c d t =>
    obtain ⟨hc, hd, ht, hcd, hct, hdt⟩ := valid
    rw [toffoli_apply, toffoli_apply, readWire_set_same _ ht, readWire_set_other _ hct,
      readWire_set_other _ hdt, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, setWire_twice, setWire_self]

/-- A well-formed list of reversible commands is undone by applying the reversed list. -/
theorem reversible_foldl_reverse {n : ℕ} (gates : List ReversibleGate)
    (valid : ∀ g ∈ gates, g.WellFormed n) (w : QWord n) :
    gates.reverse.foldl (fun w g => g.apply w) (gates.foldl (fun w g => g.apply w) w) = w := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gates ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun g hg => valid g (List.mem_cons_of_mem _ hg))]
    exact reversible_involutive g (valid g (List.mem_cons_self ..)) w

private def compareStep (input bound work i : ℕ) : List ReversibleGate :=
  let bit := input + i
  let prior := work + i
  let next := prior + 1
  [.flip bit] ++
    (if bound.testBit i then orInto bit prior next else [.toffoli bit prior next]) ++ [.flip bit]

private theorem comparePrefixes_eq (b input bound work : ℕ) :
    comparePrefixes b input bound work = (List.range b).flatMap (compareStep input bound work) := rfl

private theorem compareStep_wellFormed {n x prev next : ℕ} (hx : x < prev) (hp : prev < next)
    (hn : next < n) (bit : Bool) :
    ∀ g ∈ ([.flip x] ++ (if bit then orInto x prev next else [.toffoli x prev next]) ++ [.flip x] :
      List ReversibleGate), g.WellFormed n := by
  intro g hg
  cases bit <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, orInto, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ReversibleGate.WellFormed] <;> omega

/-- All gates of the low-prefix comparison are within bounds on separated input and work
registers. -/
theorem comparePrefixes_wellFormed {b input bound work n : ℕ} (hsep : input + b ≤ work)
    (hwork : work + b < n) : ∀ g ∈ comparePrefixes b input bound work, g.WellFormed n := by
  intro g hg
  rw [comparePrefixes_eq, List.mem_flatMap] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hi' := List.mem_range.mp hi
  exact compareStep_wellFormed (by omega : input + i < work + i)
    (by omega : work + i < work + i + 1) (by omega : work + i + 1 < n) (bound.testBit i) g hg

private theorem compareStep_apply_local {n x prev next : ℕ} (hx : x < prev) (hp : prev < next)
    (hn : next < n) (bit : Bool) (w : QWord n) :
    ([.flip x] ++ (if bit then orInto x prev next else [.toffoli x prev next]) ++ [.flip x] :
      List ReversibleGate).foldl (fun w g => g.apply w) w =
      setWire w next (readWire w next ^^ (if bit then (!readWire w x || readWire w prev)
        else (!readWire w x && readWire w prev))) := by
  have hxN : x < n := by omega
  have hpx : prev ≠ x := by omega
  have hnx : next ≠ x := by omega
  have hnp : next ≠ prev := by omega
  cases bit
  · simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, flip_apply, toffoli_apply, readWire_set_same _ hxN,
      readWire_set_other _ hpx, readWire_set_other _ hnx, readWire_set_other _ hnx.symm, Bool.not_not]
    rw [setWire_comm _ hnx, setWire_twice, setWire_self]
  · simp only [ite_true, orInto, List.cons_append, List.nil_append,
      List.foldl_cons, List.foldl_nil, flip_apply, cnot_apply, toffoli_apply, readWire_set_same _ hxN,
      readWire_set_same _ hn, readWire_set_other _ hpx, readWire_set_other _ hnx,
      readWire_set_other _ hnx.symm, readWire_set_other _ hnp.symm, Bool.not_not, setWire_twice]
    rw [setWire_comm _ hnx, setWire_twice, setWire_self]
    cases readWire w next <;> cases readWire w x <;> cases readWire w prev <;> rfl

private theorem compare_mod_succ (a bound i : ℕ) :
    decide (a % 2 ^ (i + 1) < bound % 2 ^ (i + 1)) =
      if bound.testBit i then !a.testBit i || decide (a % 2 ^ i < bound % 2 ^ i)
      else !a.testBit i && decide (a % 2 ^ i < bound % 2 ^ i) := by
  have decomp (x : ℕ) : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x.testBit i).toNat := by
    rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
  rw [decomp a, decomp bound]
  have ha : a % 2 ^ i < 2 ^ i := Nat.mod_lt a (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  have hb : bound % 2 ^ i < 2 ^ i := Nat.mod_lt bound (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
  cases hA : a.testBit i <;> cases hB : bound.testBit i <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true,
      mul_zero, mul_one, add_zero, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
      Bool.true_and, Bool.false_and] <;>
    first
    | exact decide_eq_true (by omega)
    | exact decide_eq_false (by omega)
    | simp only [Nat.add_lt_add_iff_right]

private theorem comparePrefixes_entries {n b input bound work a : ℕ} (w : QWord n)
    (hsep : input + b ≤ work) (hwork : work + b < n)
    (ha : ∀ i < b, readWire w (input + i) = a.testBit i)
    (hz : ∀ i ≤ b, readWire w (work + i) = false) (k : ℕ) (hk : k ≤ b) (j : Fin n) :
    ((comparePrefixes k input bound work).foldl (fun w g => g.apply w) w) j =
      if work < j.val ∧ j.val ≤ work + k then decide (a % 2 ^ (j.val - work) < bound % 2 ^ (j.val - work))
      else w j := by
  induction k generalizing j with
  | zero =>
    simp [comparePrefixes]
  | succ k ih =>
    let prior := (comparePrefixes k input bound work).foldl (fun w g => g.apply w) w
    have hi₀ : input + k < work + k := by omega
    have hn₀ : work + k + 1 < n := by omega
    rw [comparePrefixes_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.foldl_append, ← comparePrefixes_eq]
    change ((compareStep input bound work k).foldl (fun w g => g.apply w) prior) j = _
    rw [compareStep, compareStep_apply_local hi₀ (by omega) hn₀]
    have readPrior (i : ℕ) (hi : i < n) : readWire prior i =
        if work < i ∧ i ≤ work + k then decide (a % 2 ^ (i - work) < bound % 2 ^ (i - work))
        else readWire w i := by
      simpa only [readWire, dite_eq_left hi, prior] using ih (by omega) ⟨i, hi⟩
    have readArg : readWire prior (input + k) = a.testBit k := by
      rw [readPrior _ (by omega), ite_eq_right (by omega), ha _ (by omega)]
    have readNext : readWire prior (work + k + 1) = false := by
      rw [readPrior _ hn₀, ite_eq_right (by omega)]
      simpa only [Nat.add_assoc] using hz (k + 1) hk
    have readCmp : readWire prior (work + k) = decide (a % 2 ^ k < bound % 2 ^ k) := by
      rw [readPrior _ (by omega)]
      by_cases hk₀ : k = 0
      · subst k
        have hz₀ := hz 0 (Nat.zero_le _)
        rw [Nat.add_zero, ite_eq_right (by omega), Nat.pow_zero, Nat.mod_one, Nat.mod_one]
        exact hz₀
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    unfold setWire
    by_cases hj : j.val = work + k + 1
    · rw [ite_eq_left hj, readNext, readArg, readCmp, Bool.false_xor, ← compare_mod_succ,
        ite_eq_left (by omega), show j.val - work = k + 1 by omega]
    · rw [ite_eq_right hj]
      have hh : (work < j.val ∧ j.val ≤ work + (k + 1)) ↔ work < j.val ∧ j.val ≤ work + k := by omega
      simpa only [hh] using ih (by omega) j

private def avoidsWire (wire : ℕ) : ReversibleGate → Prop
  | .flip target => target ≠ wire
  | .cnot control target => control ≠ wire ∧ target ≠ wire
  | .toffoli first second target => first ≠ wire ∧ second ≠ wire ∧ target ≠ wire

private theorem apply_setWire_of_avoids {n wire : ℕ} (g : ReversibleGate)
    (h : avoidsWire wire g) (w : QWord n) (z : Bool) :
    g.apply (setWire w wire z) = setWire (g.apply w) wire z := by
  cases g with
  | flip t =>
    have ht : t ≠ wire := h
    simp only [flip_apply, readWire_set_other _ ht]
    exact setWire_comm w ht.symm _ _
  | cnot c t =>
    obtain ⟨hc, ht⟩ := h
    simp only [cnot_apply, readWire_set_other _ hc, readWire_set_other _ ht]
    exact setWire_comm w ht.symm _ _
  | toffoli c d t =>
    obtain ⟨hc, hd, ht⟩ := h
    simp only [toffoli_apply, readWire_set_other _ hc, readWire_set_other _ hd, readWire_set_other _ ht]
    exact setWire_comm w ht.symm _ _

private theorem foldl_setWire_of_avoids {n wire : ℕ} (gates : List ReversibleGate)
    (h : ∀ g ∈ gates, avoidsWire wire g) (w : QWord n) (z : Bool) :
    gates.foldl (fun w g => g.apply w) (setWire w wire z) =
      setWire (gates.foldl (fun w g => g.apply w) w) wire z := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gates ih =>
    simp only [List.foldl_cons, apply_setWire_of_avoids g (h g (List.mem_cons_self ..))]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _

private theorem comparePrefixes_avoids {b input bound work target : ℕ}
    (hsep : input + b ≤ work) (htarget : target < input ∨ input + b ≤ target)
    (hwork : target < work ∨ work + b < target) :
    ∀ g ∈ comparePrefixes b input bound work, avoidsWire target g := by
  intro g hg
  rw [comparePrefixes_eq, List.mem_flatMap] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hi' := List.mem_range.mp hi
  unfold compareStep at hg
  cases hbit : bound.testBit i <;>
    simp only [hbit, Bool.false_eq_true, ite_false, ite_true, orInto, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [avoidsWire] <;> omega

/-- Comparison and uncomputation use only in-range gates with distinct controls and targets. -/
theorem xorLessThan_wellFormed {n b input bound work target : ℕ} (hsep : input + b ≤ work)
    (hwork : work + b < n) (htarget : target < n) (hdiff : work + b ≠ target) :
    ∀ g ∈ xorLessThan b input bound work target, g.WellFormed n := by
  intro g hg
  unfold xorLessThan at hg
  split at hg
  · simp only [List.mem_singleton] at hg
    subst g
    exact htarget
  · simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hg
    rcases hg with (hg | rfl) | hg
    · exact comparePrefixes_wellFormed hsep hwork g hg
    · exact ⟨hwork, htarget, hdiff⟩
    · exact comparePrefixes_wellFormed hsep hwork g hg

/-- With an initialized workspace, the comparison touches only the target wire. -/
theorem xorLessThan_apply {n b input bound work target a : ℕ} (w : QWord n) (ha : a < 2 ^ b)
    (hsep : input + b ≤ work) (hwork : work + b < n)
    (htarget : target < input ∨ input + b ≤ target)
    (htargetWork : target < work ∨ work + b < target)
    (hin : ∀ i < b, readWire w (input + i) = a.testBit i)
    (hzero : ∀ i ≤ b, readWire w (work + i) = false) :
    (xorLessThan b input bound work target).foldl (fun w g => g.apply w) w =
      setWire w target (readWire w target ^^ decide (a < bound)) := by
  unfold xorLessThan
  split
  · rename_i h
    simp only [List.foldl_cons, List.foldl_nil, flip_apply, decide_eq_true (ha.trans_le h), Bool.xor_true]
  · rename_i h
    have hb : bound < 2 ^ b := by omega
    let compare := comparePrefixes b input bound work
    let prior := compare.foldl (fun w g => g.apply w) w
    have hAvoid : ∀ g ∈ compare, avoidsWire target g :=
      comparePrefixes_avoids hsep htarget htargetWork
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, cnot_apply]
    change compare.reverse.foldl (fun w g => g.apply w)
      (setWire prior target (readWire prior target ^^ readWire prior (work + b))) = _
    have hCompare : readWire prior (work + b) = decide (a < bound) := by
      by_cases hb₀ : b = 0
      · subst b
        have hA : a = 0 := by simpa using ha
        have hB : bound = 0 := by simpa using hb
        subst a
        subst bound
        simpa [prior, compare, comparePrefixes] using hzero 0 (Nat.zero_le _)
      · unfold readWire
        rw [dite_eq_left hwork]
        have hEntry := comparePrefixes_entries (bound := bound) w hsep hwork hin hzero b (Nat.le_refl b)
          ⟨work + b, hwork⟩
        simp only [ite_eq_left (show work < work + b ∧ work + b ≤ work + b by omega),
          Nat.add_sub_cancel_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hEntry
        exact hEntry
    have hUncompute : compare.reverse.foldl (fun w g => g.apply w) prior = w :=
      reversible_foldl_reverse compare (comparePrefixes_wellFormed hsep hwork) w
    have hTarget : readWire prior target = readWire w target := by
      unfold readWire
      by_cases ht : target < n
      · rw [dite_eq_left ht, dite_eq_left ht]
        have hEntry := comparePrefixes_entries (bound := bound) w hsep hwork hin hzero b (Nat.le_refl b) ⟨target, ht⟩
        simpa only [Fin.val_mk, ite_eq_right (show ¬(work < target ∧ target ≤ work + b) by omega)]
          using hEntry
      · simp [ht]
    rw [hTarget, hCompare, foldl_setWire_of_avoids compare.reverse
      (fun g hg => hAvoid g (List.mem_reverse.mp hg)), hUncompute]

/-- Actor comparison fits within the proposal register, including its work bits. -/
theorem actorComparison_wellFormed (b order : ℕ) :
    ∀ g ∈ (actorComparison b order).gates, g.WellFormed (actorAttemptQubits b) := by
  unfold actorComparison actorAttemptQubits
  exact xorLessThan_wellFormed (by omega) (by omega) (by omega) (by omega)

/-- Actor comparison records precisely whether the actor is a canonical group representative. -/
theorem actorComparison_apply {b order a : ℕ} (w : QWord (actorAttemptQubits b)) (ha : a < 2 ^ b)
    (hin : ∀ i < b, readWire w i = a.testBit i)
    (hflag : readWire w b = false)
    (hzero : ∀ i ≤ b, readWire w (b + 1 + i) = false) :
    (actorComparison b order).gates.foldl (fun w g => g.apply w) w =
      setWire w b (decide (a < order)) := by
  unfold actorComparison
  rw [xorLessThan_apply w ha (by omega) (by unfold actorAttemptQubits; omega)
    (Or.inr (by omega)) (Or.inl (by omega)) (by simpa only [Nat.zero_add] using hin) hzero,
    hflag, Bool.false_xor]

private def swapStep (first second i : ℕ) : List ReversibleGate :=
  let x := first + i
  let y := second + i
  [.cnot x y, .cnot y x, .cnot x y]

private theorem swapRegisters_eq (count first second : ℕ) :
    swapRegisters count first second = (List.range count).flatMap (swapStep first second) := rfl

private theorem swapStep_apply {n x y : ℕ} (w : QWord n) (hx : x < n) (hy : y < n) (hne : x ≠ y) :
    ([.cnot x y, .cnot y x, .cnot x y] : List ReversibleGate).foldl (fun w g => g.apply w) w =
      setWire (setWire w x (readWire w y)) y (readWire w x) := by
  simp only [List.foldl_cons, List.foldl_nil, cnot_apply, readWire_set_same _ hx,
    readWire_set_same _ hy, readWire_set_other _ hne, readWire_set_other _ hne.symm]
  rw [setWire_comm _ hne.symm, setWire_twice]
  cases readWire w x <;> cases readWire w y <;> rfl

/-- A register swap on two separated in-bounds intervals uses well-formed CNOTs. -/
theorem swapRegisters_wellFormed {n count first second : ℕ} (hfirst : first + count ≤ n)
    (hsecond : second + count ≤ n) (hsep : first + count ≤ second ∨ second + count ≤ first) :
    ∀ g ∈ swapRegisters count first second, g.WellFormed n := by
  intro g hg
  rw [swapRegisters_eq, List.mem_flatMap] at hg
  obtain ⟨i, hi, hg⟩ := hg
  have hlt := List.mem_range.mp hi
  simp only [swapStep, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [ReversibleGate.WellFormed] <;> omega

/-- The three-CNOT swaps exchange the two selected intervals and fix the other wires. -/
theorem swapRegisters_apply {n count first second : ℕ} (w : QWord n) (hfirst : first + count ≤ n)
    (hsecond : second + count ≤ n) (hsep : first + count ≤ second ∨ second + count ≤ first)
    (j : Fin n) :
    ((swapRegisters count first second).foldl (fun w g => g.apply w) w) j =
      if first ≤ j.val ∧ j.val < first + count then readWire w (second + (j.val - first))
      else if second ≤ j.val ∧ j.val < second + count then readWire w (first + (j.val - second))
      else w j := by
  induction count generalizing j with
  | zero =>
    simp [swapRegisters, show ¬(first ≤ j.val ∧ j.val < first) by omega,
      show ¬(second ≤ j.val ∧ j.val < second) by omega]
  | succ k ih =>
    let prior := (swapRegisters k first second).foldl (fun w g => g.apply w) w
    have hf : first + k < n := by omega
    have hs : second + k < n := by omega
    have readPrior (r : ℕ) (hr : r < n) : readWire prior r =
        if first ≤ r ∧ r < first + k then readWire w (second + (r - first))
        else if second ≤ r ∧ r < second + k then readWire w (first + (r - second))
        else readWire w r := by
      simpa only [prior, readWire, dite_eq_left hr] using ih (by omega) (by omega) (by omega) ⟨r, hr⟩
    have readF : readWire prior (first + k) = readWire w (first + k) := by
      rw [readPrior _ hf, ite_eq_right (by omega), ite_eq_right (by omega)]
    have readS : readWire prior (second + k) = readWire w (second + k) := by
      rw [readPrior _ hs, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [swapRegisters_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.foldl_append, ← swapRegisters_eq]
    change ((swapStep first second k).foldl (fun w g => g.apply w) prior) j = _
    rw [swapStep, swapStep_apply prior hf hs (by omega), readF, readS]
    unfold setWire
    by_cases hj : j.val = second + k
    · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega),
         show j.val - second = k by omega]
    · rw [ite_eq_right hj]
      by_cases hi : j.val = first + k
      · rw [ite_eq_left hi, ite_eq_left (by omega), show j.val - first = k by omega]
      · rw [ite_eq_right hi]
        have hfi : (first ≤ j.val ∧ j.val < first + (k + 1)) ↔
            first ≤ j.val ∧ j.val < first + k := by omega
        have hsi : (second ≤ j.val ∧ j.val < second + (k + 1)) ↔
            second ≤ j.val ∧ j.val < second + k := by omega
        simpa only [hfi, hsi] using ih (by omega) (by omega) (by omega) j

end LevelledHE.Lib.GTransition

end
