module

public import LevelledHE.Lib.EvalScheduleAlt.EvalScheduleLoop
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineSupport
public import LevelledHE.Statements.lem_admissible
import LevelledHE.Lib.EfficiencyAlt.EvalKeyShape
import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.Decoder.Arithmetic
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Lib.Lanes.LaneBounds
import LevelledHE.Sanity.LevelledMachines
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Supported Eval requests meet the prepared Lane machine's premises. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalScheduleSupport.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt

private theorem scheduledNode_operand_count {n : ℕ} (C : Circuit nandSignature n 1)
    (L k : ℕ) (w : Wire n C.size) {nand : Bool} {ops : List ℕ}
    (h : scheduledNode (evalScheduleData L n C.code) k w.toNat = some (nand, ops)) :
    ops.length = if nand then 2 else 1 := by
  classical
  rw [scheduledNode_eq] at h
  by_cases hn : IsNode C L w k
  · rw [ite_eq_left hn, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases w with
    | input i => rfl
    | gate g =>
      by_cases h : layerOf C (.gate g) = k <;> simp [nodeType, operandWires, h]
  · rw [ite_eq_right hn] at h
    cases h

/-- Every lane action comes from a real row of the schedule and reads the required number of operands. -/
theorem evalActions_lane_arity {L : ℕ} (C : EvalCircuit) (nu nuInternal : ℕ)
    {k : ℕ} {nand : Bool} {ops : List ℕ}
    (h : EvalAction.lane k nand ops ∈ evalActions nu nuInternal L (outWire C.2).toNat
      (evalSchedule (L, C))) :
    k < L ∧ ops.length = if nand then 2 else 1 := by
  rw [evalActions, List.mem_flatMap] at h
  obtain ⟨j, hj, ha⟩ := h
  have hjL := List.mem_range.mp hj
  obtain ⟨n, c⟩ := C
  rw [evalSchedule_getD _ _ _ hjL, actionsForLayer, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp ha
    have hwire : i < n + c.size := by
      have hi' := List.mem_range.mp hi
      rwa [length_scheduleRow] at hi'
    let wire : Wire n c.size := Wire.ofNat i hwire
    have hnum : wire.toNat = i := Wire.toNat_ofNat _ _
    have hlook : (scheduleRow (evalScheduleData L n c.code) j).getD i none =
        scheduledNode (evalScheduleData L n c.code) (j + 1) wire.toNat := by
      conv_lhs => rw [← hnum]
      exact scheduleRow_getD c L j wire
    rw [hlook, actionsForWire.eq_def, List.mem_append] at hmem
    rcases hmem with hm | hm
    · cases hnode : scheduledNode (evalScheduleData L n c.code) (j + 1) wire.toNat with
      | none => simp [hnode] at hm
      | some spec =>
        obtain ⟨b, args⟩ := spec
        rw [hnode] at hm
        have he := List.eq_of_mem_replicate hm
        obtain ⟨rfl, rfl, rfl⟩ := EvalAction.lane.inj he
        exact ⟨hjL, scheduledNode_operand_count c L (k + 1) wire hnode⟩
    · simp at hm
  · simp at ha

/-- Only the lane actions require the supported-input premises of the lane machine. -/
structure EvalPlanSupported (S : LevelledSetup) (p : EvalActionPlan) : Prop where
  width_eq : p.width = (S.tp p.lam).t
  levels_pos : 0 < p.levels
  lane : ∀ k b ops, EvalAction.lane k b ops ∈ p.actions → ∀ s,
    LaneSupported S (evalLaneInput p.lam p.width p.levels p.key s k b ops)

def PreparedEvalSupported (S : LevelledSetup) : PreparedEval → Prop
  | .immediate _ => True
  | .ordinary p => EvalPlanSupported S p

/-- The real key comes from KeyGen, and every scheduled action has an ordinary Eval lane input. -/
theorem prepareEval_supported (ha : Statements.lem_admissible) (S : LevelledSetup)
    {L : ℕ} {a : EvalInput} (h : a ∈ S.EvalSupported L) :
    PreparedEvalSupported S (prepareEval S a) := by
  classical
  obtain ⟨lam, evk, C, cs⟩ := a
  obtain ⟨keys, hkeys, hkey, _, _, _⟩ := h
  by_cases hT : S.Tests lam
  · have hp : (S.paramTable lam).testsPass = true := by simp [LevelledSetup.paramTable, hT]
    cases evk with
    | empty | zero => simp [prepareEval, hp, PreparedEvalSupported]
    | key ek =>
      by_cases hz : ek.boundary.length - 1 = 0
      · simp [prepareEval, hp, hz, PreparedEvalSupported]
      · simp only [prepareEval, hp, ite_true, hz, ite_false, PreparedEvalSupported]
        refine ⟨rfl, Lanes.gamma_pos S.alpha S.theta S.delta' lam, ?_⟩
        intro k b ops haction s
        let L' := ek.boundary.length - 1
        have ha' : (S.tp lam).Admissible := ((ha S.alpha S.theta S.delta' lam).2 hT).1
        obtain ⟨hL, hall⟩ := keyGen_evalKey_shape S lam L ek keys hT ha' hkeys hkey
        have hL' : L' = L := by simp [L', hL]
        have hmem : EvalAction.lane k b ops ∈
            evalActions (S.prm lam).nu (nuL lam L') L' (outWire C.2).toNat
              (evalSchedule (L', C)) := haction
        obtain ⟨hk, _⟩ := evalActions_lane_arity C _ _ hmem
        obtain ⟨hmod, hRows, hWell, hChain, hBits⟩ := hall k (hL' ▸ hk)
        refine ⟨hT, Lanes.modulus_pos hmod, hRows, hWell, ?_, ?_⟩
        · intro j hj
          exact hChain j (hRows.symm ▸ hj)
        · simpa only [evalLaneInput, preparePositiveEval, List.headD_eq_getD] using hBits
  · have hp : (S.paramTable lam).testsPass = false := by simp [LevelledSetup.paramTable, hT]
    simp only [prepareEval, hp, Bool.false_eq_true, ite_false, PreparedEvalSupported]

/-- The prepared Lane output occupies at most one scheme ciphertext word. -/
theorem evalPlan_lane_output_length {S : LevelledSetup} {p : EvalActionPlan} (hp : EvalPlanSupported S p)
    {k : ℕ} {b : Bool} {ops : List ℕ} (hm : EvalAction.lane k b ops ∈ p.actions) (s : EvalActionState) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (preparedLane S (evalLaneInput p.lam p.width p.levels p.key s k b ops))).support) :
    (encNat c).length ≤ 4 * p.width := by
  let a := evalLaneInput p.lam p.width p.levels p.key s k b ops
  have h : LaneSupported S a := hp.lane k b ops hm s
  have hlevels : 0 < a.levels := hp.levels_pos
  have hi : a.levels - 1 < a.transitions.length := by
    rw [h.transitions_length]
    omega
  have hLast := h.transitions_wellFormed (a.transitions.getD (a.levels - 1) default)
    (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have hmod : IsModulus a.width (a.transitions.getD (a.levels - 1) default).N' := by
    change IsModulus p.width _
    rw [hp.width_eq]
    exact hLast.2.1
  have hlt := prepared_lane_output_lt S a hlevels (Lanes.modulus_pos hmod) hc
  have hwidth : 1 ≤ a.width := by
    change 1 ≤ p.width
    rw [hp.width_eq]
    exact (by decide : 1 ≤ 64).trans h.tests.t_ge
  have hsq := Decoder.modulus_sq_lt_two_pow hwidth hmod
  exact (length_encNat_eq_size c).trans_le (Nat.size_le.mpr (hlt.trans hsq))

/-- The input size used by the Eval clause of the efficiency statement. -/
def evalInputSize (L : ℕ) (a : EvalInput) : ℕ :=
  (L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1)

private theorem evalMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y hxy
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp hxy) (hq hxy)
  | monomial n c =>
    intro x y hxy
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _)

/-- Read every input bit, including the key and the dead gates, within a polynomial in the
frozen Eval size bound. -/
theorem encEvalInput_length_le (ha : Statements.lem_admissible) (S : LevelledSetup) :
    ∃ q : Polynomial ℕ, ∀ L (a : EvalInput), a ∈ S.EvalSupported L →
      (encEvalInput a).length ≤ q.eval (evalInputSize L a) := by
  obtain ⟨p, hp⟩ := Efficiency.exists_polynomial_encEvaluationKey_length_le ha S
  obtain ⟨ct, dt, ht⟩ := (Efficiency.polyBounded_t S).exists_le
  let X := Polynomial.X (R := ℕ)
  let C := Polynomial.C (R := ℕ)
  let r : Polynomial ℕ := C ct * (X + 1) ^ dt
  refine ⟨C 3 + C 2 * X + C 2 * (X * p) + C 74 * X ^ 2 + X * (C 8 * r + 1), ?_⟩
  intro L a h
  obtain ⟨lam, ek, c, cs⟩ := a
  obtain ⟨keys, hkeys, hkey, _, hlen, hcs⟩ := h
  let x := evalInputSize L (lam, ek, c, cs)
  let csize := c.1 + c.2.size + 1
  have hxs : csize ≤ x := by
    change csize ≤ (L + 1) ^ 2 * csize * (lam + 1)
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hxL : L + 1 ≤ x := by
    change L + 1 ≤ (L + 1) ^ 2 * csize * (lam + 1)
    have hs : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact hs.trans ((Nat.le_mul_of_pos_right _ (by dsimp [csize]; positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hxl : lam ≤ x := by
    change lam ≤ (L + 1) ^ 2 * csize * (lam + 1)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp [csize]; positivity))
  have hk : (encEvaluationKey ek).length ≤ x * p.eval x := by
    rw [← hkey]
    exact (hp lam L keys hkeys).trans (Nat.mul_le_mul hxL (evalMonotone p hxl))
  have hc : (encNandCircuit c).length ≤ 37 * x ^ 2 :=
    (Sanity.LevelledMachines.length_encNandCircuit_le c).trans
      (Nat.mul_le_mul_left 37 (Nat.pow_le_pow_left hxs 2))
  have hword : (S.prm lam).t ≤ r.eval x := by
    apply (ht lam).trans
    simpa [r, X, C] using Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (Nat.add_le_add_right hxl 1) dt)
  have hct : (encList encBits cs).length ≤ x * (8 * r.eval x + 1) := by
    refine (length_encList_le encBits cs (b := 4 * (S.prm lam).t) hcs).trans ?_
    rw [hlen]
    have hcx : c.1 ≤ x := (by dsimp [csize]; omega : c.1 ≤ csize).trans hxs
    have hword' := Nat.mul_le_mul_left 8 hword
    exact Nat.mul_le_mul hcx (by omega)
  change (encEvalInput (lam, ek, c, cs)).length ≤
    (C 3 + C 2 * X + C 2 * (X * p) + C 74 * X ^ 2 + X * (C 8 * r + 1)).eval x
  simp only [encEvalInput, length_encProd, encUnary_apply, List.length_replicate, X, C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  omega

end LevelledHE.Lib.EvalScheduleAlt

end
