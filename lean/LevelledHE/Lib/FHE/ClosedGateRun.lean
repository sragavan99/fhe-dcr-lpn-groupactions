module

public import LevelledHE.Lib.FHE.ClosedGateStep
public import LevelledHE.Lib.FHEGrowthAlt.ClosedStateGrowth
import Mathlib.Tactic.Linarith

/-! The gate countdown retains its key while its numeric store grows by at most one bundle per step. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Probability Turing.MultiTapeTM
open Lib.EfficiencyAlt Lib.FHEEvalScheduleAlt Lib.FHEGrowthAlt

private def gateGrowth (s : ClosedGateState) : ℕ :=
  2 * ((4 * (encNat s.key.N).length + 1) * s.laneCount) + 1

private theorem closedGateRun_prefix (S : LevelledSetup) (s : ClosedGateState)
    (hs : ClosedGateSupported S s) (i : ℕ) (hi : i ≤ s.indices.length)
    (x : ClosedGateState) (hx : x ∈ (ProbComp.eval (OracleComp.iterate i (closedGateStep S) s)).support) :
    ClosedGateSupported S x ∧ x.indices.length + i = s.indices.length ∧
      x.key = s.key ∧ x.laneCount = s.laneCount ∧
      (encClosedGateState x).length ≤ (encClosedGateState s).length + i * gateGrowth s := by
  induction i generalizing x with
  | zero =>
    rw [OracleComp.iterate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst x
    simp [hs]
  | succ i ih =>
    rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨hyS, hyCount, hyKey, hyLanes, hyLen⟩ := ih (Nat.le_of_succ_le hi) y hy
    cases hIndices : y.indices with
    | nil =>
      simp only [hIndices, List.length_nil, Nat.zero_add] at hyCount
      omega
    | cons g gs =>
      obtain ⟨B, hB, hRange, rfl⟩ := closedGateStep_cons_mem S hIndices hyS hx
      refine ⟨hyS, ?_, hyKey, hyLanes, ?_⟩
      · simp only [hIndices, List.length_cons] at hyCount
        change gs.length + (i + 1) = s.indices.length
        omega
      · have hSub : gs.Sublist y.indices := by rw [hIndices]; exact List.sublist_cons_self _ _
        have hUpdate := closedGateState_update_length_of_residues y gs hSub (y.arity + 2 + g)
          B hB hRange
        change _ ≤ (encClosedGateState y).length + gateGrowth y at hUpdate
        have hGrowth : gateGrowth y = gateGrowth s := by simp only [gateGrowth, hyKey, hyLanes]
        rw [hGrowth] at hUpdate
        calc
          _ ≤ (encClosedGateState y).length + gateGrowth s := hUpdate
          _ ≤ (encClosedGateState s).length + i * gateGrowth s + gateGrowth s :=
            Nat.add_le_add_right hyLen _
          _ = (encClosedGateState s).length + (i + 1) * gateGrowth s := by ring

theorem closedGateRun_support (S : LevelledSetup) {s x : ClosedGateState}
    (hs : ClosedGateSupported S s) (hx : x ∈
      (ProbComp.eval (OracleComp.iterate s.indices.length (closedGateStep S) s)).support) :
    ClosedGateSupported S x :=
  (closedGateRun_prefix S s hs _ le_rfl x hx).1

private theorem gateGrowth_le (s : ClosedGateState) :
    gateGrowth s ≤ 11 * ((encClosedGateState s).length + 1) ^ 2 := by
  obtain ⟨_, hL, hN⟩ := closedGateState_fields_le s
  let n := (encClosedGateState s).length
  have hFirst : 4 * (encNat s.key.N).length + 1 ≤ 4 * n + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 hN) _
  calc
    gateGrowth s ≤ 2 * ((4 * n + 1) * n) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hFirst hL)) _
    _ ≤ 11 * (n + 1) ^ 2 := by nlinarith [Nat.zero_le n, Nat.zero_le (n * n)]

/-- The gate loop has a polynomial clock in the length of its initial encoded state. -/
theorem closedGateRun_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedGateState encClosedGateState
      (fun s => OracleComp.iterate s.indices.length (closedGateStep S) s)
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ s => q.eval (encClosedGateState s).length) := by
  obtain ⟨r, hStep⟩ := closedGateStep_tidy S hBundle
  refine tidy_countdown_polynomial (B := Polynomial.C 12 * (Polynomial.X + 1) ^ 3)
    hStep closedGateStep_test_polyTime encClosedGateState_ne_nil (closedGateStep_decreases S)
    (fun s _ => (closedGateState_fields_le s).1) ?_
  intro s hs i hi x hx
  obtain ⟨hxS, _, _, _, hxLen⟩ := closedGateRun_prefix S s hs i hi x hx
  refine ⟨hxS, hxLen.trans ?_⟩
  let n := (encClosedGateState s).length
  have hi' : i ≤ n := hi.trans (closedGateState_fields_le s).1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  change n + i * gateGrowth s ≤ 12 * (n + 1) ^ 3
  calc
    n + i * gateGrowth s ≤ n + n * (11 * (n + 1) ^ 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul hi' (gateGrowth_le s)) _
    _ ≤ 12 * (n + 1) ^ 3 := by
      nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

end LevelledHE.Lib.FHE

end
