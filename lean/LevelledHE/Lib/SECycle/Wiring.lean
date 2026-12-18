module

public import LevelledHE.Defs.SE.ClosedCycle
public import LevelledHE.Lib.FHE.CycleFormat

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Turing.MultiTapeTM

private def wireValue (w : List Bool) {n : ℕ} (x : Bool ⊕ Fin n) : Bool :=
  Sum.elim id (fun j => w.getD j false) (x : Bool ⊕ ℕ)

theorem fixedWiring_congr {n k : ℕ} {f g : List Bool → List Bool}
    (hf : SE.IsFixedWiring n k f) (hg : ∀ w : List Bool, w.length = n → f w = g w) :
    SE.IsFixedWiring n k g := by
  obtain ⟨wire, hwire⟩ := hf
  exact ⟨wire, fun w hw => (hg w hw).symm.trans (hwire w hw)⟩

theorem fixedWiring_slice (n start count : ℕ) (h : start + count ≤ n) :
    SE.IsFixedWiring n count (fun w => (w.drop start).take count) := by
  refine ⟨fun i => .inr ⟨start + i.val, by have := i.isLt; omega⟩, fun w hw => ?_⟩
  apply List.ext_getElem
  · simp [hw, min_eq_left (show count ≤ n - start by omega)]
  · intro i hi hi'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hi0 : i < count := by simpa only [List.length_ofFn] using hi'
    have hidx : start + i < w.length := by omega
    change w[start + i] = w.getD (start + i) false
    rw [List.getD_eq_getElem]

theorem fixedWiring_take (n k : ℕ) (hk : k ≤ n) :
    SE.IsFixedWiring n k (fun w => w.take k) := by
  simpa only [List.drop_zero] using fixedWiring_slice n 0 k (by simpa using hk)

theorem fixedWiring_drop (n k : ℕ) : SE.IsFixedWiring n (n - k) (fun w => w.drop k) := by
  by_cases hk : k ≤ n
  · apply fixedWiring_congr (fixedWiring_slice n k (n - k) (by omega))
    intro w hw
    exact List.take_of_length_le (by simp [hw])
  · refine ⟨Fin.elim0 ∘ Fin.cast (by omega : n - k = 0), ?_⟩
    intro w hw
    change w.drop k = _
    rw [List.drop_eq_nil_of_le (by omega)]
    exact (List.eq_nil_of_length_eq_zero (by simp; omega)).symm

theorem fixedWiring_id (n : ℕ) : SE.IsFixedWiring n n id := by
  apply fixedWiring_congr (fixedWiring_take n n (le_refl _))
  intro w hw
  exact List.take_of_length_le hw.le

theorem fixedWiring_const (n : ℕ) (bs : List Bool) :
    SE.IsFixedWiring n bs.length (fun _ => bs) := by
  refine ⟨fun i => .inl (bs.get i), fun _ _ => ?_⟩
  exact (List.ofFn_get bs).symm

theorem fixedWiring_append {n a b : ℕ} {f g : List Bool → List Bool}
    (hf : SE.IsFixedWiring n a f) (hg : SE.IsFixedWiring n b g) :
    SE.IsFixedWiring n (a + b) (fun w => f w ++ g w) := by
  obtain ⟨wf, hf⟩ := hf
  obtain ⟨wg, hg⟩ := hg
  refine ⟨Fin.append wf wg, fun w hw => ?_⟩
  change f w ++ g w = List.ofFn (fun i => wireValue w (Fin.append wf wg i))
  have hfw : f w = List.ofFn (fun i => wireValue w (wf i)) := hf w hw
  have hgw : g w = List.ofFn (fun i => wireValue w (wg i)) := hg w hw
  rw [hfw, hgw]
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem fixedWiring_comp {n a b : ℕ} {f g : List Bool → List Bool}
    (hf : SE.IsFixedWiring n a f) (hg : SE.IsFixedWiring a b g) :
    SE.IsFixedWiring n b (g ∘ f) := by
  obtain ⟨wf, hf⟩ := hf
  obtain ⟨wg, hg⟩ := hg
  refine ⟨fun i => Sum.elim Sum.inl wf (wg i), fun w hw => ?_⟩
  have hl : (f w).length = a := by rw [hf w hw, List.length_ofFn]
  change g (f w) = List.ofFn (fun i => wireValue w (Sum.elim Sum.inl wf (wg i)))
  have hgw : g (f w) = List.ofFn (fun i => wireValue (f w) (wg i)) := hg (f w) hl
  rw [hgw]
  congr 1
  funext i
  cases wg i with
  | inl c => rfl
  | inr j =>
    change (f w).getD j.val false = wireValue w (wf j)
    have hfw : f w = List.ofFn (fun i => wireValue w (wf i)) := hf w hw
    rw [hfw, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getElem_ofFn]

theorem fixedWiring_reformat (t J : ℕ) :
    SE.IsFixedWiring (SE.keyCycleViewWidth t J) (SE.closedViewWidth t J)
      (SE.keyCycleReformat t) := by
  let n := SE.keyCycleViewWidth t J
  have hk : 12 * t ≤ n := by
    unfold n SE.keyCycleViewWidth
    omega
  have ht := fixedWiring_take n (12 * t) hk
  have hflag : SE.IsFixedWiring n 1 (fun _ => [true]) := fixedWiring_const n [true]
  have h := fixedWiring_append (fixedWiring_append hflag ht)
    (fixedWiring_append hflag (fixedWiring_id n))
  convert h using 1
  · unfold n SE.closedViewWidth SE.keyCycleViewWidth
    omega
  · rfl

theorem fixedWiring_unformat (t J : ℕ) :
    SE.IsFixedWiring (SE.closedViewWidth t J) (SE.keyCycleViewWidth t J)
      (SE.keyCycleUnformat t) := by
  let n := SE.closedViewWidth t J
  have hk : 1 + 12 * t ≤ n := by
    unfold n SE.closedViewWidth
    omega
  have h := fixedWiring_append (fixedWiring_slice n 1 (12 * t) hk) (fixedWiring_drop n (2 + 24 * t))
  convert h using 1
  · unfold n SE.closedViewWidth SE.keyCycleViewWidth
    omega
  · rfl

theorem keyCycleReformat_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleReformat a.1 a.2)
      (encProd encUnary encBits) encBits := by
  unfold SE.keyCycleReformat
  polytime

theorem keyCycleUnformat_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleUnformat a.1 a.2)
      (encProd encUnary encBits) encBits := by
  unfold SE.keyCycleUnformat
  polytime

/-- Adapt Part I's `cycleUnformat_reformat` to the flag bits and repeated public block. -/
theorem keyCycleUnformat_reformat {t : ℕ} {w : List Bool} (h : 12 * t ≤ w.length) :
    SE.keyCycleUnformat t (SE.keyCycleReformat t w) = w := by
  let k := 12 * t
  change k ≤ w.length at h
  have hk : (w.take k).length = k := by simp [min_eq_left h]
  unfold SE.keyCycleUnformat SE.keyCycleReformat
  rw [show 2 + 24 * t = (1 + 24 * t) + 1 by omega]
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
  change (w.take k ++ true :: w).take k ++ (w.take k ++ true :: w).drop (1 + 24 * t) = w
  rw [List.take_left' hk, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show 1 + 24 * t - (w.take k).length = k + 1 by dsimp [k] at *; omega,
    List.drop_succ_cons]
  exact List.take_append_drop k w

theorem keyCycleReformat_length {t J : ℕ} {w : List Bool}
    (hw : w.length = SE.keyCycleViewWidth t J) :
    (SE.keyCycleReformat t w).length = SE.closedViewWidth t J := by
  have h : 12 * t ≤ w.length := by rw [hw, SE.keyCycleViewWidth]; omega
  simp only [SE.keyCycleReformat, SE.closedViewWidth, List.length_append,
    List.length_cons, List.length_take]
  rw [min_eq_left h, hw, SE.keyCycleViewWidth]
  omega

end LevelledHE.Lib.SECycle

end
