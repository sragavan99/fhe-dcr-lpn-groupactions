module

public import LevelledHE.Defs.G.Trial
public import LevelledHE.Defs.G.Transition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib G Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)

private theorem roundDown_binary :
    ComputableInPolyTime roundDown encRat encIntBin := by
  have h := intBin_neg.comp (rat_floor.comp (rat_neg.comp (rat_sub' id' (const (1 / 2)))))
  exact h.of_enc_eq fun x => congrArg encIntBin (by
    change ⌈x - 1 / 2⌉ = -⌊-(x - 1 / 2)⌋
    rw [Int.floor_neg, neg_neg])

private theorem turnDistance_polyTime :
    ComputableInPolyTime rationalTurnDistance encRat encRat := by
  have hr := rat_sub' id' (rat_intCast.comp roundDown_binary)
  refine (ite' (rat_lt' hr (const 0)) (rat_neg.comp hr) hr).of_enc_eq fun x =>
    congrArg encRat (by
      simp only [rationalTurnDistance, Function.comp_apply, decide_eq_true_eq]
      split
      · rename_i h
        exact abs_of_neg h
      · rename_i h
        exact abs_of_nonneg (le_of_not_gt h))

def axisCode (cosine sine : ℚ) : ℕ :=
  let first : ℕ × ℚ := if cosine < sine then (1, sine) else (0, cosine)
  let second := if first.2 < -cosine then (2, -cosine) else first
  if second.2 < -sine then 3 else second.1

private theorem axisCode_le (cosine sine : ℚ) : axisCode cosine sine ≤ 3 := by
  unfold axisCode
  dsimp only
  split <;> repeat' first | split | norm_num

private theorem axisCode_eq (cosine sine : ℚ) : (axisCode cosine sine : ℚ) / 4 = trialAxis cosine sine := by
  unfold axisCode trialAxis
  simp only [List.foldl_cons, List.foldl_nil]
  split
  all_goals simp
  all_goals split
  all_goals simp
  all_goals split
  all_goals norm_num

private abbrev encRationalPair := encProd encRat encRat

private theorem axisCode_binary :
    ComputableInPolyTime (fun x : ℚ × ℚ => axisCode x.1 x.2) encRationalPair encNat := by
  have hf := fst encRat encRat
  have hs := snd encRat encRat
  have hc := rat_neg.comp hf
  have hn := rat_neg.comp hs
  have hfirst := ite' (rat_lt' hf hs) ((const 1 (encOut := encNat)).prod hs) ((const 0).prod hf)
  have hsecond := ite' (rat_lt' hfirst.snd' hc) ((const 2).prod hc) hfirst
  exact (ite' (rat_lt' hsecond.snd' hn) (const 3) hsecond.fst').of_enc_eq fun x =>
    congrArg encNat (by simp only [axisCode, Function.comp_apply, decide_eq_true_eq])

def dyadicValue (x : ℕ × ℕ) : ℚ := (x.1 : ℚ) / x.2

def unwindStep (target : ℚ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let first := dyadicValue state / 2
  let second := first + 1 / 2
  let num := if rationalTurnDistance (first - target) ≤ rationalTurnDistance (second - target)
    then state.1 else state.1 + state.2
  (num, 2 * state.2)

private def unwindValue (target next : ℚ) : ℚ :=
  let first := next / 2
  let second := first + 1 / 2
  if rationalTurnDistance (first - target) ≤ rationalTurnDistance (second - target) then first else second

private theorem unwindStep_value (target : ℚ) (state : ℕ × ℕ) (h : 0 < state.2) :
    dyadicValue (unwindStep target state) = unwindValue target (dyadicValue state) := by
  unfold unwindStep unwindValue dyadicValue
  dsimp only
  have hd : (state.2 : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  split
  · push_cast
    ring
  · push_cast
    field_simp

private theorem unwindStep_den (target : ℚ) (state : ℕ × ℕ) :
    (unwindStep target state).2 = 2 * state.2 := rfl

private theorem unwindStep_num_le (target : ℚ) (state : ℕ × ℕ) (h : state.1 ≤ state.2) :
    (unwindStep target state).1 ≤ (unwindStep target state).2 := by
  unfold unwindStep
  dsimp only
  split <;> omega

private theorem unwind_fold_eq (targets : List ℚ) (state : ℕ × ℕ) (h : 0 < state.2) :
    dyadicValue (targets.foldl (fun s target => unwindStep target s) state) =
      targets.foldl (fun s target => unwindValue target s) (dyadicValue state) := by
  induction targets generalizing state with
  | nil => rfl
  | cons target targets ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, unwindStep_value _ _ h]
    rw [unwindStep_den]
    omega

private abbrev encDyadic := encProd encNat encNat

private theorem dyadicValue_polyTime : ComputableInPolyTime dyadicValue encDyadic encRat :=
  rat_div' (rat_natCast.comp (fst encNat encNat)) (rat_natCast.comp (snd encNat encNat))

private theorem unwindStep_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℚ => unwindStep x.2 x.1)
      (encProd encDyadic encRat) encDyadic := by
  have hs := fst encDyadic encRat
  have ht := snd encDyadic encRat
  have hfirst := rat_div' (dyadicValue_polyTime.comp hs) (const 2)
  have hsecond := rat_add' hfirst (const (1 / 2))
  have htest := rat_le' (turnDistance_polyTime.comp (rat_sub' hfirst ht))
    (turnDistance_polyTime.comp (rat_sub' hsecond ht))
  refine ((ite' htest hs.fst' (binary_add' hs.fst' hs.snd')).prod
    (binary_mul' (const 2) hs.snd')).of_enc_eq fun x => congrArg encDyadic ?_
  simp only [unwindStep, Function.comp_apply, decide_eq_true_eq]

private abbrev encMeans := encList encRationalPair
private abbrev encEstimateInput := encProd encUnary encMeans

def axisAt (means : List (ℚ × ℚ)) (i : ℕ) : ℕ :=
  let axes := means.getD i (0, 0)
  axisCode axes.1 axes.2

private theorem axisAt_binary :
    ComputableInPolyTime (fun x : List (ℚ × ℚ) × ℕ => axisAt x.1 x.2)
      (encProd encMeans encUnary) encNat := by
  have hm := fst encMeans encUnary
  have hi := snd encMeans encUnary
  exact axisCode_binary.comp (listGetDWithInput hm hi (0, 0))

def targets (b : ℕ) (means : List (ℚ × ℚ)) : List ℚ :=
  (List.range b).reverse.map (fun i => (axisAt means i : ℚ) / 4)

private theorem targets_polyTime :
    ComputableInPolyTime (fun x : ℕ × List (ℚ × ℚ) => targets x.1 x.2)
      encEstimateInput (encList encRat) := by
  have hx := fst encUnary encMeans
  have hi := (listReverse encUnary).comp (range.comp hx)
  exact mapWith (rat_div' (rat_natCast.comp axisAt_binary) (const 4)) (snd encUnary encMeans) hi

def estimateDyadic (b : ℕ) (means : List (ℚ × ℚ)) : ℕ × ℕ :=
  (targets b means).foldl (fun s target => unwindStep target s) (axisAt means b, 4)

private theorem estimateDyadic_polyTime :
    ComputableInPolyTime (fun x : ℕ × List (ℚ × ℚ) => estimateDyadic x.1 x.2)
      encEstimateInput encDyadic := by
  have hfirst := axisAt_binary.comp ((snd encUnary encMeans).prod (fst encUnary encMeans))
  have hinit := hfirst.prod (const 4 (encOut := encNat))
  let invariant (_ : ℕ × List (ℚ × ℚ)) (consumed : List ℚ) (state : ℕ × ℕ) :=
    state.1 ≤ state.2 ∧ state.2 ≤ 4 * 2 ^ consumed.length
  have hsize : PolyBounded (fun x : ℕ × List (ℚ × ℚ) => (encEstimateInput x).length)
      (fun x => 3 * (x.1 + 3) + 1) := by
    have hb : PolyBounded (fun x : ℕ × List (ℚ × ℚ) => (encEstimateInput x).length)
        (fun x => x.1) := by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using
        (fst encUnary encMeans).polyBounded_length
    exact (((PolyBounded.const 3).mul (hb.add (PolyBounded.const 3))).add (PolyBounded.const 1))
  refine (foldl_spec (step := fun s target => unwindStep target s) targets_polyTime hinit unwindStep_polyTime invariant ?_ ?_ hsize ?_).1
  · intro x
    refine ⟨(axisCode_le _ _).trans (by decide : 3 ≤ 4), ?_⟩
    exact le_rfl
  · intro x consumed state target hp hs
    refine ⟨unwindStep_num_le _ _ hs.1, ?_⟩
    rw [unwindStep_den, List.length_append, List.length_singleton, pow_succ']
    calc
      2 * state.2 ≤ 2 * (4 * 2 ^ consumed.length) := Nat.mul_le_mul_left _ hs.2
      _ = _ := by ring
  · intro x consumed state hp hs
    have he := hp.length_le
    simp only [targets, List.length_reverse, List.length_map, List.length_range] at he
    have hp1 : 4 * 2 ^ consumed.length ≤ 4 * 2 ^ x.1 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two he)
    have hp2 : 4 * 2 ^ x.1 < 2 ^ (x.1 + 3) := by
      rw [pow_add, Nat.mul_comm (2 ^ x.1)]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 4 < 2 ^ 3) (by positivity)
    have hd : (encNat state.2).length ≤ x.1 + 3 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (hs.2.trans_lt (hp1.trans_lt hp2))
    have hn : (encNat state.1).length ≤ x.1 + 3 := (length_encNat_mono hs.1).trans hd
    simp only [length_encProd]
    omega

private theorem finRange_vals (b : ℕ) : (List.finRange b).map Fin.val = List.range b := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem estimateDyadic_value (b : ℕ) (means : List (ℚ × ℚ)) :
    dyadicValue (estimateDyadic b means) =
      estimateTurns b (fun i => means[i.val]?.getD (0, 0)) := by
  unfold estimateDyadic
  rw [unwind_fold_eq _ _ (by change 0 < 4; decide)]
  simp only [targets, dyadicValue, axisAt, List.getD, Nat.cast_ofNat]
  rw [axisCode_eq]
  unfold estimateTurns
  rw [← finRange_vals b, ← List.map_reverse, List.foldl_map, List.foldl_map]
  congr 1
  funext s i
  dsimp only [unwindValue, Function.comp_apply]
  rw [axisCode_eq, Fin.val_castSucc]

/-- The integer label before casting to the cyclic group, with binary work throughout. -/
def estimatedInt (b order : ℕ) (means : List (ℚ × ℚ)) : ℤ :=
  roundDown ((order : ℚ) * dyadicValue (estimateDyadic b means))

theorem estimatedInt_cast (b order : ℕ) (means : List (ℚ × ℚ)) :
    (estimatedInt b order means : ZMod order) =
      estimateLabel b order (fun i => means[i.val]?.getD (0, 0)) := by
  simp only [estimatedInt, estimateDyadic_value, estimateLabel]

theorem estimatedInt_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List (ℚ × ℚ) => estimatedInt x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encNat (encList (encProd encRat encRat)))) encIntBin := by
  have hb := fst encUnary (encProd encNat encMeans)
  have hx := snd encUnary (encProd encNat encMeans)
  have hd := dyadicValue_polyTime.comp (estimateDyadic_polyTime.comp (hb.prod hx.snd'))
  have hp := rat_mul' (rat_natCast.comp hx.fst') hd
  refine (roundDown_binary.comp hp).of_enc_eq ?_
  intro x
  rfl

/-- Natural value of a signed representative for any order, including zero. -/
def phaseLabelValue (z : ℤ) (order : ℕ) : ℕ :=
  if order = 0 then z.natAbs else res z order

theorem phaseLabelValue_eq (z : ℤ) (order : ℕ) :
    phaseLabelValue z order = (z : ZMod order).val := by
  cases order with
  | zero => rfl
  | succ order =>
    simp only [phaseLabelValue, Nat.succ_ne_zero, ite_false, res, ← ZMod.val_intCast, Int.toNat_natCast]

theorem phaseLabelValue_polyTime :
    ComputableInPolyTime (fun x : ℤ × ℕ => phaseLabelValue x.1 x.2) (encProd encIntBin encNat) encNat := by
  have ho := snd encIntBin encNat
  have hz := fst encIntBin encNat
  exact (ite' (ho.decide_eq' (const 0)) (intBin_natAbs.comp hz) intBin_emodNat).of_enc_eq fun x =>
    congrArg encNat (by simp only [phaseLabelValue, res, Function.comp_apply, decide_eq_true_eq])

/-- Decide the Phase filter from an ordinary signed integer representative. -/
theorem phaseFilter_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℤ × ℚ => phaseFilter (order := x.2.1) x.1 x.2.2.1 x.2.2.2)
      (encProd encUnary (encProd encNat (encProd encIntBin encRat))) encBool := by
  have h := id' (encIn := encProd encUnary (encProd encNat (encProd encIntBin encRat)))
  have hJ := unary_to_binary.comp h.fst'
  have ho := h.snd'.fst'
  have hx := h.snd'.snd'
  have hnum := rat_num.comp hx.snd'
  have hden := rat_den.comp hx.snd'
  have hval := phaseLabelValue_polyTime.comp (hx.fst'.prod ho)
  have hi := intBin_sub'
    (intBin_mul' (intBin_natCast.comp hden) (intBin_natCast.comp hval))
    (intBin_mul' (intBin_natCast.comp ho) hnum)
  have hscale := binary_mul' ho hden
  have hr := intBin_emodNat' hi hscale
  have hdiff := binary_sub' hscale hr
  have hmin := ite' (binary_le' hr hdiff) hr hdiff
  have hJscale := binary_mul' (const (2 ^ 14)) hJ
  refine (binary_le' (binary_mul' hJscale hmin) (binary_add' hscale (binary_mul' hJscale hden))).of_enc_eq ?_
  intro x
  rw [phaseFilter]
  have hv := phaseLabelValue_eq x.2.2.1 x.2.1
  simp only [Function.comp_apply, decide_eq_true_eq, hv, res]
  by_cases h : res ((x.2.2.2.den : ℤ) * (x.2.2.1 : ZMod x.2.1).val -
      (x.2.1 : ℤ) * x.2.2.2.num) (x.2.1 * x.2.2.2.den) ≤
      x.2.1 * x.2.2.2.den - res ((x.2.2.2.den : ℤ) * (x.2.2.1 : ZMod x.2.1).val -
        (x.2.1 : ℤ) * x.2.2.2.num) (x.2.1 * x.2.2.2.den)
  · simp only [res] at h
    simp only [h, ite_true, min_eq_left]
  · simp only [res] at h
    simp only [h, ite_false, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

end LevelledHE.Lib.GSetupAlt
end
