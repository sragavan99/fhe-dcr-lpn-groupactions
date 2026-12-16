module

public import LevelledHE.Lib.EfficiencyAlt.EvalSchedule

/-! Eval using the numeric schedule, with an exact agreement theorem for every typed input. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Circuits

abbrev WireBundles := List (List ℕ)

def initialWireBundles (t N n gates : ℕ) (cs : List (List Bool)) : WireBundles :=
  (List.range n).map (fun i => [readInputResidue t N (cs.getD i [])]) ++ List.replicate gates []

/-- Run the scheduled lane calls for one wire. -/
noncomputable def evalScheduledWire (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out k w : ℕ)
    (node : ScheduledNode) (prev : WireBundles) : DrawComp (List ℕ) :=
  match node with
  | none => pure []
  | some (nand, operands) =>
    let lanes := if w = out ∧ k + 1 = L then (S.prm lam).nu else nuL lam L
    (List.range lanes).mapM fun _ =>
      S.lane lam ek k (if nand then .nand else .ident) (operands.map fun i => prev.getD i [])

/-- Every entry is visited in order. An inactive entry stores an empty bundle without a lane call. -/
noncomputable def evalScheduledLayer (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out k : ℕ)
    (row : List ScheduledNode) (prev : WireBundles) : DrawComp WireBundles :=
  (List.range row.length).mapM fun w => evalScheduledWire S lam ek L out k w (row.getD w none) prev

/-- Starting with the ciphertext inputs, fold the selected rows in increasing layer order. -/
noncomputable def evalScheduledLayers (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L out n g : ℕ)
    (rows : List (List ScheduledNode)) (cs : List (List Bool)) (k : ℕ) : DrawComp WireBundles :=
  (List.range k).foldlM (fun prev j => evalScheduledLayer S lam ek L out j (rows.getD j []) prev)
    (initialWireBundles (S.prm lam).t (ek.boundary.getD 0 0) n g cs)

section Agreement

variable {n : ℕ} (C : Circuit nandSignature n 1)

private theorem initialWireBundles_getD (t N : ℕ) (cs : List (List Bool)) (w : Wire n C.size) :
    (initialWireBundles t N n C.size cs).getD w.toNat [] =
      match w with
      | .input i => [readInputResidue t N (cs.getD i [])]
      | .gate _ => [] := by
  cases w with
  | input i =>
    simp only [initialWireBundles, Wire.toNat_input, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp)]
    simp
  | gate g =>
    simp only [initialWireBundles, Wire.toNat_gate, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp

theorem length_scheduleRow (L k : ℕ) :
    (scheduleRow (evalScheduleData L n C.code) k).length = n + C.size := by
  simp only [scheduleRow, evalScheduleData, List.length_map, List.length_range]
  rw [Circuit.length_code_fst]

theorem scheduleRow_getD (L k : ℕ) (w : Wire n C.size) :
    (scheduleRow (evalScheduleData L n C.code) k).getD w.toNat none =
      scheduledNode (evalScheduleData L n C.code) (k + 1) w.toNat := by
  have hw : w.toNat < n + C.code.1.length := by
    rw [Circuit.length_code_fst]
    exact w.toNat_lt
  simp [scheduleRow, evalScheduleData, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show w.toNat < (List.range (n + C.code.1.length)).length by simpa using hw)]

theorem evalSchedule_getD (L k : ℕ) (hk : k < L) :
    (evalSchedule (L, ⟨n, C⟩)).getD k [] = scheduleRow (evalScheduleData L n C.code) k := by
  simp [evalSchedule, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k < (List.range L).length by simpa using hk)]

/-- A numeric row has exactly the lane calls, order, and operand bundles of `evalLayer`. -/
theorem evalScheduledLayer_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L k : ℕ)
    (prev : WireBundles) :
    (fun b (w : Wire n C.size) => b.getD w.toNat []) <$>
      evalScheduledLayer S lam ek L (outWire C).toNat k
        (scheduleRow (evalScheduleData L n C.code) k) prev =
      S.evalLayer lam ek L C k (fun w => prev.getD w.toNat []) := by
  classical
  let row := scheduleRow (evalScheduleData L n C.code) k
  have hentry (w : Wire n C.size) :
      evalScheduledWire S lam ek L (outWire C).toNat k w.toNat (row.getD w.toNat none) prev =
        (if IsNode C L w (k + 1) then S.nodeBundle lam ek L C k (fun u => prev.getD u.toNat []) w
          else pure []) := by
    unfold evalScheduledWire
    dsimp only [row]
    rw [scheduleRow_getD, scheduledNode_eq]
    by_cases hn : IsNode C L w (k + 1)
    · rw [ite_eq_left hn, ite_eq_left hn]
      have hwire : w.toNat = (outWire C).toNat ↔ w = outWire C :=
        ⟨fun h => Wire.toNat_injective h, congrArg Wire.toNat⟩
      simp only [LevelledSetup.nodeBundle, LevelledSetup.laneCount, hwire,
        List.map_map, Function.comp_def]
      cases nodeType C w (k + 1) <;> rfl
    · rw [ite_eq_right hn, ite_eq_right hn]
  have hmap : evalScheduledLayer S lam ek L (outWire C).toNat k row prev =
      (wireList C).mapM (fun w =>
        if IsNode C L w (k + 1) then S.nodeBundle lam ek L C k (fun u => prev.getD u.toNat []) w
        else pure []) := by
    unfold evalScheduledLayer
    rw [show row.length = n + C.size from length_scheduleRow C L k,
      ← wireList_map_toNat C, List.mapM_map]
    congr 1
    funext w
    exact hentry w
  rw [hmap]
  simp only [LevelledSetup.evalLayer, map_eq_bind_pure_comp, Function.comp_def, wireList_idxOf]

/-- Agreement for every requested prefix of the schedule, irrespective of the circuit's depth. -/
theorem evalScheduledLayers_eq (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (L : ℕ)
    (cs : List (List Bool)) {k : ℕ} (hk : k ≤ L) :
    (fun b (w : Wire n C.size) => b.getD w.toNat []) <$>
      evalScheduledLayers S lam ek L (outWire C).toNat n C.size (evalSchedule (L, ⟨n, C⟩)) cs k =
      S.evalLayers lam ek L C cs k := by
  induction k with
  | zero =>
    simp only [evalScheduledLayers, List.range_zero, List.foldlM_nil, map_pure,
      LevelledSetup.evalLayers]
    congr 1
    funext w
    exact initialWireBundles_getD C _ _ cs w
  | succ k ih =>
    have hlt : k < L := by omega
    have ih := ih (Nat.le_of_lt hlt)
    simp only [evalScheduledLayers, List.range_succ, List.foldlM_append, List.foldlM_cons,
      List.foldlM_nil, bind_pure, map_bind, LevelledSetup.evalLayers] at ih ⊢
    rw [← ih, bind_map_left]
    simp only [evalSchedule_getD C L k hlt, evalScheduledLayer_eq C]

end Agreement

open Classical in
/-- Eval with the positive layers read from the numeric schedule. The tests and degenerate
branches retain the same order and values as Eval on all typed inputs. -/
noncomputable def evalBySchedule (S : LevelledSetup) (lam : ℕ) (evk : EvaluationKey)
    (C : EvalCircuit) (cs : List (List Bool)) : DrawComp (List Bool) :=
  if S.Tests lam then
    let t := (S.prm lam).t
    let ν := (S.prm lam).nu
    match evk with
    | .key ek =>
      let L := ek.boundary.length - 1
      let out := (outWire C.2).toNat
      if L = 0 then
        pure (if out < C.1 then
          (List.replicate ν (readInputResidue t (ek.boundary.getD 0 0) (cs.getD out []))).flatMap
            (writeBits (4 * t))
          else List.replicate (4 * t * ν) false)
      else do
        let bundles ← evalScheduledLayers S lam ek L out C.1 C.2.size (evalSchedule (L, C)) cs L
        let values := bundles.getD out []
        pure ((List.ofFn fun k : Fin ν => values.getD k 0).flatMap (writeBits (4 * t)))
    | _ => pure (List.replicate (4 * t * ν) false)
  else pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0]

/-- The numeric schedule preserves all Eval branches and the exact distribution of lane calls. -/
theorem evalBySchedule_eq (S : LevelledSetup) (lam : ℕ) (evk : EvaluationKey)
    (C : EvalCircuit) (cs : List (List Bool)) : evalBySchedule S lam evk C cs = S.eval lam evk C cs := by
  unfold evalBySchedule LevelledSetup.eval
  split
  · cases evk with
    | empty | zero => rfl
    | key ek =>
      by_cases h : ek.boundary.length - 1 = 0
      · simp only [h, ite_true]
        cases hwo : outWire C.2 with
        | input i => simp [i.isLt]
        | gate g => simp
      · simp only [h, ite_false]
        rw [← evalScheduledLayers_eq C.2 S lam ek _ cs (Nat.le_refl _), bind_map_left]
  · rfl

end LevelledHE.Lib.EfficiencyAlt

end
