module

public import LevelledHE.Lib.SESecurity.Modular
import LevelledHE.Sanity.Samplers

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith SE

/-- Bit `i` is retained exactly when `2^i ≤ m-1`. This also covers the
endpoint `m = 2^w`, whose mask has all `w` bits set. -/
private def rangeMask (w : ℕ) : NandCircuit w w :=
  Circuit.pi fun i : Fin w =>
    nandComp (wordCompare w) (nandWiring (Fin.addCases (fun j : Fin w => Sum.inr ((2 ^ (i : ℕ) - 1).testBit j)) Sum.inl))

private theorem rangeMask_size (w : ℕ) : (rangeMask w).size = w * (19 * (w + 1)) := by
  simp [rangeMask]

private theorem rangeMask_eval (w m : ℕ) (hm : 0 < m) (hmw : m ≤ 2 ^ w) :
    (rangeMask w).eval (bitsOf w (m - 1)) = fun i => decide (i.val < Nat.clog 2 m) := by
  funext i
  unfold rangeMask NandCircuit.eval
  rw [Circuit.eval_pi]
  let select : Fin (w + w) → Fin w ⊕ Bool := Fin.addCases (fun j : Fin w => Sum.inr ((2 ^ (i : ℕ) - 1).testBit j)) Sum.inl
  change (nandComp (wordCompare w) (nandWiring select)).eval (bitsOf w (m - 1)) 0 = _
  have hSelect : (nandWiring select).eval (bitsOf w (m - 1)) =
      Fin.append (bitsOf w (2 ^ (i : ℕ) - 1)) (bitsOf w (m - 1)) := by
    rw [nandWiring_eval]
    funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [select, Fin.addCases_left, Sum.elim_inr, id_eq, Fin.append_left]
      rfl
    | right j => simp only [select, Fin.addCases_right, Sum.elim_inl, Fin.append_right]
  have hPow : 2 ^ i.val ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) i.isLt.le
  rw [nandComp_eval, hSelect, wordCompare_eval _ _ _ (by omega) (by omega)]
  have hMask : (2 ^ i.val - 1 < m - 1) ↔ i.val < Nat.clog 2 m := by
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    have hpos := Nat.two_pow_pos i.val
    omega
  simp only [hMask]

private def drawTapeIndex (w n i : ℕ) (hi : i < n) (j : Fin w) : Fin (n * w) :=
  ⟨i * w + j.val, by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    omega⟩

private def maskedDraw (w n i : ℕ) (hi : i < n) : NandCircuit (w + (w + n * w)) w :=
  gateLayer andGate fun j =>
    ![Fin.castAdd 2 (Fin.natAdd w (Fin.castAdd (n * w) j)),
      Fin.castAdd 2 (Fin.natAdd w (Fin.natAdd w (drawTapeIndex w n i hi j)))]

private theorem maskedDraw_size (w n i : ℕ) (hi : i < n) : (maskedDraw w n i hi).size = 2 * w := by
  simp [maskedDraw, Nat.mul_comm]

private def readDraw (w n m i : ℕ) (hi : i < n) (coins : Fin (n * w) → Bool) : ℕ :=
  Nat.ofBits fun j : Fin w => decide (j.val < Nat.clog 2 m) && coins (drawTapeIndex w n i hi j)

private theorem maskedDraw_eval (w n m i : ℕ) (hi : i < n) (coins : Fin (n * w) → Bool) :
    (maskedDraw w n i hi).eval (Fin.append (bitsOf w (m - 1))
      (Fin.append (fun j : Fin w => decide (j.val < Nat.clog 2 m)) coins)) =
      bitsOf w (readDraw w n m i hi coins) := by
  funext j
  simp only [maskedDraw, NandCircuit.eval, gate_layer_eval, and_gate_eval, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_left, Fin.append_right, bitsOf, readDraw,
    Nat.testBit_ofBits_lt _ _ j.isLt]

private theorem readDraw_eq_natOfBits (w n m i : ℕ) (hi : i < n) (hm : m ≤ 2 ^ w)
    (coins : Fin (n * w) → Bool) :
    readDraw w n m i hi coins =
      natOfBits (((List.ofFn coins).drop (i * w)).take (Nat.clog 2 m)) := by
  let k := Nat.clog 2 m
  have hk : k ≤ w := (Nat.clog_le_iff_le_pow (by decide)).mpr hm
  have hLen : (((List.ofFn coins).drop (i * w)).take k).length = k := by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    exact min_eq_left (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < Nat.clog 2 m
  · have hjw : j < w := hj.trans_le hk
    have hj' : j < (((List.ofFn coins).drop (i * w)).take k).length := by rw [hLen]; exact hj
    rw [readDraw, natOfBits, Nat.testBit_ofBits_lt _ _ hjw, Nat.testBit_ofBits_lt _ _ hj']
    simp only [decide_eq_true hj, Bool.true_and, List.get_eq_getElem,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, drawTapeIndex]
  · have hj' : (((List.ofFn coins).drop (i * w)).take k).length ≤ j := by rw [hLen]; exact Nat.le_of_not_gt hj
    rw [natOfBits, Nat.testBit_ofBits_ge _ _ hj']
    by_cases hjw : j < w
    · simp only [readDraw, Nat.testBit_ofBits_lt _ _ hjw, decide_eq_false hj, Bool.false_and]
    · exact Nat.testBit_ofBits_ge _ _ (by omega)

private def rangeSearch (w n : ℕ) : (j : ℕ) → j ≤ n → NandCircuit (w + (w + n * w)) w
  | 0, _ => nandWiring (fun _ => Sum.inr false)
  | j + 1, hj =>
    let draw := maskedDraw w n (n - (j + 1)) (by omega)
    let bound : NandCircuit (w + (w + n * w)) w := nandWiring (Sum.inl ∘ Fin.castAdd (w + n * w))
    let reject := nandComp (wordCompare w) (bound.append draw)
    let later := rangeSearch w n j (by omega)
    nandComp (wordSelect w) (draw.append (later.append reject))

private theorem rangeSearch_size (w n j : ℕ) (hj : j ≤ n) :
    (rangeSearch w n j hj).size = j * (8 * w + 19 * (w + 1)) := by
  induction j with
  | zero => simp [rangeSearch]
  | succ j ih =>
    simp only [rangeSearch, nandComp_size, Circuit.size_append, maskedDraw_size, wordCompare_size,
      nandWiring_size, Nat.zero_add, wordSelect_size, ih]
    rw [Nat.add_mul j 1, Nat.one_mul]
    omega

private def rangeFrom (w n m start count : ℕ) (coins : Fin (n * w) → Bool) : ℕ :=
  ((List.range' start count).findSome? fun i =>
    let r := natOfBits (((List.ofFn coins).drop (i * w)).take (Nat.clog 2 m))
    if r < m then some r else none).getD 0

private theorem rangeSearch_eval (w n m j : ℕ) (hj : j ≤ n) (hm : 0 < m) (hmw : m ≤ 2 ^ w)
    (coins : Fin (n * w) → Bool) :
    (rangeSearch w n j hj).eval (Fin.append (bitsOf w (m - 1))
      (Fin.append (fun k : Fin w => decide (k.val < Nat.clog 2 m)) coins)) =
      bitsOf w (rangeFrom w n m (n - j) j coins) := by
  induction j with
  | zero =>
    simp only [rangeSearch, nandWiring_eval, Sum.elim_inr, id_eq, rangeFrom, List.range'_zero,
      List.findSome?_nil, Option.getD_none]
    funext k
    exact (Nat.zero_testBit _).symm
  | succ j ih =>
    let i := n - (j + 1)
    have hi : i < n := by dsimp only [i]; omega
    let r := readDraw w n m i hi coins
    have hr : r < 2 ^ w := Nat.ofBits_lt_two_pow _
    have hbound : m - 1 < 2 ^ w := by omega
    have hDraw := maskedDraw_eval w n m i hi coins
    have hEval := ih (by omega : j ≤ n)
    simp only [rangeSearch, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
      Sum.elim_inl, Fin.append_left]
    rw [hDraw, hEval]
    have hcmp : (wordCompare w).eval (Fin.append (bitsOf w (m - 1)) (bitsOf w r)) =
        (fun _ => decide (m - 1 < r)) := by
      funext b
      have hb : b = 0 := Fin.ext (by omega)
      subst b
      exact wordCompare_eval _ _ _ hbound hr
    change (wordSelect w).eval (Fin.append (bitsOf w r)
      (Fin.append (bitsOf w (rangeFrom w n m (n - j) j coins))
        ((wordCompare w).eval (Fin.append (bitsOf w (m - 1)) (bitsOf w r))))) = _
    rw [hcmp, wordSelect_eval]
    have hStart : i + 1 = n - j := by dsimp only [i]; omega
    have hRead := readDraw_eq_natOfBits w n m i hi hmw coins
    unfold rangeFrom
    rw [List.range'_succ]
    change (if decide (m - 1 < r) then
      bitsOf w (((List.range' (n - j) j).findSome? _).getD 0) else bitsOf w r) =
      bitsOf w (((i :: List.range' (i + 1) j).findSome? _).getD 0)
    rw [hStart]
    have hRead' : r = natOfBits (((List.ofFn coins).drop (i * w)).take (Nat.clog 2 m)) := hRead
    by_cases h : r < m
    · have hRej : ¬m - 1 < r := by omega
      simp only [hRej, decide_false, Bool.false_eq_true, ite_false, List.findSome?_cons,
        ← hRead', h, ite_true, Option.getD_some]
    · have hRej : m - 1 < r := by omega
      simp only [hRej, decide_true, ite_true, List.findSome?_cons, ← hRead', h, ite_false]

/-- The tape-driven sampler implementing the exact first-acceptance rule in the frozen statement. -/
@[no_expose] def simCappedRange (t : ℕ) : NandCircuit (simWordWidth t + cappedRangeCoinCount t) (simWordWidth t) :=
  let w := simWordWidth t
  let n := t ^ 2
  let bound : NandCircuit (w + n * w) w := nandWiring (Sum.inl ∘ Fin.castAdd (n * w))
  let tape : NandCircuit (w + n * w) (n * w) := nandWiring (Sum.inl ∘ Fin.natAdd w)
  let mask := nandComp (rangeMask w) bound
  nandComp (rangeSearch w n n le_rfl) (bound.append (mask.append tape))

theorem simCappedRange_size (t : ℕ) :
    (simCappedRange t).size =
      simWordWidth t * (19 * (simWordWidth t + 1)) +
        t ^ 2 * (8 * simWordWidth t + 19 * (simWordWidth t + 1)) := by
  simp only [simCappedRange, cappedRangeCoinCount, nandComp_size, Circuit.size_append,
    nandWiring_size, Nat.zero_add, Nat.add_zero, rangeMask_size, rangeSearch_size]

theorem simCappedRange_eval (t m : ℕ) (hm : 0 < m) (hmw : m ≤ 2 ^ simWordWidth t)
    (coins : Fin (cappedRangeCoinCount t) → Bool) :
    (simCappedRange t).eval (Fin.append (bitsOf (simWordWidth t) (m - 1)) coins) =
      bitsOf (simWordWidth t) (cappedRangeWithCoins t m (List.ofFn coins)) := by
  unfold cappedRangeCoinCount at coins
  simp only [simCappedRange, cappedRangeCoinCount, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
    Sum.elim_inl, Fin.append_left, Fin.append_right, rangeMask_eval _ _ hm hmw,
    rangeSearch_eval _ _ _ _ le_rfl hm hmw]
  simp only [rangeFrom, Nat.sub_self, cappedRangeWithCoins, List.range_eq_range']

end LevelledHE.Lib.SESecurity

end
