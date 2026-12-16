module

public import LevelledHE.Lib.MajorityAlt.ExactClosedBundle
public import LevelledHE.Lib.FHE.ClosedGateRun
import LevelledHE.Lib.Efficiency.DrawnComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open ClosedMachineAlt EfficiencyAlt FHEEvalScheduleAlt FHEGrowthAlt FHE

noncomputable def exactGateStep (S : LevelledSetup) (s : ClosedGateState) :
    ProbComp ClosedGateState :=
  if s.indices.isEmpty then pure s
  else gateStateStore s <$> exactClosedBundle S (gateBundleInput s)

private theorem gateBundleInput_polyTime :
    ComputableInPolyTime gateBundleInput encClosedGateState encClosedBundleInput := by
  have h := id' (encIn := encClosedGateState)
  have hg := encClosedGateState_gates_polyTime h
  have hb := encClosedGateState_bundles_polyTime h
  have hi := (headD (encA := encUnary) (encL := encList encUnary) 0).comp
    (encClosedGateState_indices_polyTime h)
  have hw := (listGetDWithInput hg hi (.nand, [])).snd'
  have hwu := listGetDWithInput hw (const 0) 0
  have hwv := listGetDWithInput hw (const 1) 0
  have hu := listGetD_binary (encA := encList encNat) [] hb hwu
  have hv := listGetD_binary (encA := encList encNat) [] hb hwv
  have hops := cons' hu (cons' hv (const []))
  exact (encClosedGateState_laneCount_polyTime h).prod
    ((encClosedGateState_lam_polyTime h).prod
      ((encClosedGateState_key_polyTime h).prod
        ((const NodeType.nand (encOut := encClosedNodeType)).prod hops)))

private theorem gateStateStore_polyTime :
    ComputableInPolyTime (fun a : ClosedGateState × List ℕ => gateStateStore a.1 a.2)
      (encProd encClosedGateState (encList encNat)) encClosedGateState := by
  have hs := fst encClosedGateState (encList encNat)
  have hB := snd encClosedGateState (encList encNat)
  have harity := encClosedGateState_arity_polyTime hs
  have hi := encClosedGateState_indices_polyTime hs
  have hg := (headD (encA := encUnary) (encL := encList encUnary) 0).comp hi
  have hidx := unary_add' (unary_add' harity (const 2)) hg
  have hnew := listSetWithInput (encList encNat) (encClosedGateState_bundles_polyTime hs) hidx hB
  exact encClosedGateState_mk_polyTime
    (encClosedGateState_lam_polyTime hs) (encClosedGateState_key_polyTime hs) harity
    (encClosedGateState_gates_polyTime hs) ((tail (encA := encUnary)).comp hi)
    (encClosedGateState_laneCount_polyTime hs) (encClosedGateState_outWire_polyTime hs)
    (encClosedGateState_finalCount_polyTime hs) hnew

theorem exactGateStep_decreases (S : LevelledSetup) (s : ClosedGateState)
    (h : 0 < s.indices.length) (x : ClosedGateState)
    (hx : x ∈ (ProbComp.eval (exactGateStep S s)).support) :
    x.indices.length + 1 = s.indices.length := by
  cases hi : s.indices with
  | nil => simp [hi] at h
  | cons g gs =>
    simp only [exactGateStep, hi, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    obtain ⟨B, _, rfl⟩ := hx
    simp only [gateStateStore, hi, List.tail_cons, List.length_cons]

/-- Both the pure stop case and the active gate case have one tidy machine. -/
theorem exactGateStep_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (exactClosedBundle S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ r : Polynomial ℕ, TidyTimedOn encClosedGateState encClosedGateState (exactGateStep S)
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ a => r.eval (encClosedGateState a).length) := by
  let U : Unit → Set ClosedGateState := fun _ => {s | ClosedGateSupported S s}
  obtain ⟨q, hpre⟩ := hBundle.preprocess_polytime (U := U) gateBundleInput_polyTime
    (fun _ _ h => h)
  obtain ⟨r, hpair⟩ := hpre.pair (id' (encIn := encClosedGateState))
  have hpair' : TidyTimedOn encClosedGateState (encProd encClosedGateState (encList encNat))
      (fun s => (fun B => (s, B)) <$> exactClosedBundle S (gateBundleInput s)) U
      (fun _ a => (r + q).eval (encClosedGateState a).length) := by
    simpa only [Polynomial.eval_add] using hpair
  obtain ⟨v, hstore⟩ := hpair'.map_polytime gateStateStore_polyTime
  have hstore' : TidyTimedOn encClosedGateState encClosedGateState
      (fun s => gateStateStore s <$> exactClosedBundle S (gateBundleInput s)) U
      (fun _ a => v.eval (encClosedGateState a).length) :=
    hstore.congr fun _ => by simp only [Functor.map_map]
  obtain ⟨_, hstop⟩ := TidyTimedOn.of_polyTime (U := U) (id' (encIn := encClosedGateState))
  have ht := (listIsEmpty (encA := encUnary)).comp
    (encClosedGateState_indices_polyTime (id' (encIn := encClosedGateState)))
  exact TidyTimedOn.cond_polynomial ht hstop hstore' (fun _ a ha => by split <;> exact ha)

/-- The support relation exposes the exact replacement and the range of the sampled bundle. -/
theorem exactGateStep_cons_mem (S : LevelledSetup) {s x : ClosedGateState} {g : ℕ}
    {gs : List ℕ} (hi : s.indices = g :: gs) (hs : ClosedGateSupported S s)
    (hx : x ∈ (ProbComp.eval (exactGateStep S s)).support) :
    ∃ B : List ℕ, B.length = s.laneCount ∧ (∀ c ∈ B, c < s.key.N ^ 2) ∧
      x = {s with indices := gs, bundles := s.bundles.set (s.arity + 2 + g) B} := by
  simp only [exactGateStep, hi, List.isEmpty_cons, Bool.false_eq_true, ite_false,
    ProbComp.eval_map, PMF.mem_support_map_iff] at hx
  obtain ⟨B, hB, rfl⟩ := hx
  have hb := exactClosedBundle_support S (gateBundleInput s) hs hB
  exact ⟨B, hb.1, hb.2, by simp only [gateStateStore, hi, List.tail_cons, List.headD_cons]⟩

/-- The full gate countdown agrees with the ordered fold of the closed circuit evaluator. -/
theorem exactGateRun_eval (S : LevelledSetup) (s : ClosedGateState) :
    ProbComp.eval (OracleComp.iterate s.indices.length (exactGateStep S) s) =
      (ProbComp.eval ((s.indices.foldlM
        (closedCodeStep S s.lam (s.key.toPublic (S.tp s.lam)) s.arity s.laneCount s.gates)
        s.bundles).run)).map (fun B => {s with indices := [], bundles := B}) := by
  have hh (is : List ℕ) (s : ClosedGateState) :
      ProbComp.eval (OracleComp.iterate is.length (exactGateStep S) {s with indices := is}) =
        (ProbComp.eval ((is.foldlM
          (closedCodeStep S s.lam (s.key.toPublic (S.tp s.lam)) s.arity s.laneCount s.gates)
          s.bundles).run)).map (fun B => {s with indices := [], bundles := B}) := by
    induction is generalizing s with
    | nil =>
      simp only [List.length_nil, OracleComp.iterate_zero, ProbComp.eval_pure, List.foldlM_nil,
        Lib.Efficiency.drawRun_pure, PMF.pure_map]
    | cons g gs ih =>
      simp only [List.length_cons, OracleComp.iterate_succ_bind, exactGateStep,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_map, List.foldlM_cons, Lib.Efficiency.drawRun_bind, PMF.map_bind]
      let a : ClosedGateState := {s with indices := g :: gs}
      rw [show ProbComp.eval (exactClosedBundle S (gateBundleInput a)) =
        ProbComp.eval (S.closedGateBundle s.lam (s.key.toPublic (S.tp s.lam))
          .nand (closedCodeOperands s.gates s.bundles g) s.laneCount).run from
            congrArg ProbComp.eval (exactClosedBundle_eq S (gateBundleInput a))]
      simp only [closedCodeStep, Lib.Efficiency.drawRun_bind, Lib.Efficiency.drawRun_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1
      funext B
      let b : ClosedGateState := {s with bundles := s.bundles.set (s.arity + 2 + g) B}
      exact ih b
  exact hh s.indices s

private def gateGrowth (s : ClosedGateState) : ℕ :=
  2 * ((4 * (encNat s.key.N).length + 1) * s.laneCount) + 1

private theorem exactGateRun_prefix (S : LevelledSetup) (s : ClosedGateState)
    (hs : ClosedGateSupported S s) (i : ℕ) (hi : i ≤ s.indices.length)
    (x : ClosedGateState) (hx : x ∈ (ProbComp.eval (OracleComp.iterate i (exactGateStep S) s)).support) :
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
      obtain ⟨B, hB, hRange, rfl⟩ := exactGateStep_cons_mem S hIndices hyS hx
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

theorem exactGateRun_support (S : LevelledSetup) {s x : ClosedGateState}
    (hs : ClosedGateSupported S s) (hx : x ∈
      (ProbComp.eval (OracleComp.iterate s.indices.length (exactGateStep S) s)).support) :
    ClosedGateSupported S x :=
  (exactGateRun_prefix S s hs _ le_rfl x hx).1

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
theorem exactGateRun_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (exactClosedBundle S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedGateState encClosedGateState
      (fun s => OracleComp.iterate s.indices.length (exactGateStep S) s)
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ s => q.eval (encClosedGateState s).length) := by
  obtain ⟨r, hStep⟩ := exactGateStep_tidy S hBundle
  refine tidy_countdown_polynomial (B := Polynomial.C 12 * (Polynomial.X + 1) ^ 3)
    hStep closedGateStep_test_polyTime encClosedGateState_ne_nil (exactGateStep_decreases S)
    (fun s _ => (closedGateState_fields_le s).1) ?_
  intro s hs i hi x hx
  obtain ⟨hxS, _, _, _, hxLen⟩ := exactGateRun_prefix S s hs i hi x hx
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

end LevelledHE.Lib.MajorityAlt

end
