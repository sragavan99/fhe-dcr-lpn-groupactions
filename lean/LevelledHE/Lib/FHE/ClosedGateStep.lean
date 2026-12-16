module

public import LevelledHE.Lib.FHE.ClosedOuterInput
public import LevelledHE.Lib.FHEEvalScheduleAlt.Bundle
public import LevelledHE.Lib.FHE.ClosedCountdown
import LevelledHE.Lib.Efficiency.DrawnComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Probability.PMF.Bind

/-! One scheduled gate runs its bundle sampler and replaces that gate's store slot. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.ClosedMachineAlt Lib.EfficiencyAlt Lib.FHEEvalScheduleAlt

def gateBundleInput (s : ClosedGateState) : ClosedBundleInput :=
  (s.laneCount, s.lam, s.key, .nand, closedCodeOperands s.gates s.bundles (s.indices.headD 0))

def gateStateStore (s : ClosedGateState) (B : List ℕ) : ClosedGateState :=
  {s with
    indices := s.indices.tail
    bundles := s.bundles.set (s.arity + 2 + s.indices.headD 0) B }

noncomputable def closedGateStep (S : LevelledSetup) (s : ClosedGateState) :
    ProbComp ClosedGateState :=
  if s.indices.isEmpty then pure s
  else gateStateStore s <$> closedBundleProgram S (gateBundleInput s)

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

theorem closedGateStep_test_polyTime :
    ComputableInPolyTime (fun s : ClosedGateState => if s.indices.length = 0 then [] else [true])
      encClosedGateState encBits := by
  have hi := encClosedGateState_indices_polyTime (id' (encIn := encClosedGateState))
  have htest := (listIsEmpty (encA := encUnary)).comp hi
  refine (ComputableInPolyTime.ite (encMid := encBits) htest (const []) (const [true])).of_enc_eq ?_
  rintro ⟨lam, key, arity, gates, indices, count, out, final, bundles⟩
  cases indices <;> rfl

theorem encClosedGateState_ne_nil (s : ClosedGateState) : encClosedGateState s ≠ [] := by
  intro h
  have h' : delimit (encUnary s.lam) ++ _ = [] := h
  exact delimit_ne_nil _ ((List.append_eq_nil_iff.mp h').1)

theorem closedGateStep_decreases (S : LevelledSetup) (s : ClosedGateState)
    (h : 0 < s.indices.length) (x : ClosedGateState)
    (hx : x ∈ (ProbComp.eval (closedGateStep S s)).support) :
    x.indices.length + 1 = s.indices.length := by
  cases hi : s.indices with
  | nil => simp [hi] at h
  | cons g gs =>
    simp only [closedGateStep, hi, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    obtain ⟨B, _, rfl⟩ := hx
    simp only [gateStateStore, hi, List.tail_cons, List.length_cons]

/-- Both the pure stop case and the active gate case have one tidy machine. -/
theorem closedGateStep_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hBundle : TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length)) :
    ∃ r : Polynomial ℕ, TidyTimedOn encClosedGateState encClosedGateState (closedGateStep S)
      (fun _ : Unit => {s | ClosedGateSupported S s})
      (fun _ a => r.eval (encClosedGateState a).length) := by
  let U : Unit → Set ClosedGateState := fun _ => {s | ClosedGateSupported S s}
  obtain ⟨q, hpre⟩ := hBundle.preprocess_polytime (U := U) gateBundleInput_polyTime
    (fun _ _ h => h)
  obtain ⟨r, hpair⟩ := hpre.pair (id' (encIn := encClosedGateState))
  have hpair' : TidyTimedOn encClosedGateState (encProd encClosedGateState (encList encNat))
      (fun s => (fun B => (s, B)) <$> closedBundleProgram S (gateBundleInput s)) U
      (fun _ a => (r + q).eval (encClosedGateState a).length) := by
    simpa only [Polynomial.eval_add] using hpair
  obtain ⟨v, hstore⟩ := hpair'.map_polytime gateStateStore_polyTime
  have hstore' : TidyTimedOn encClosedGateState encClosedGateState
      (fun s => gateStateStore s <$> closedBundleProgram S (gateBundleInput s)) U
      (fun _ a => v.eval (encClosedGateState a).length) :=
    hstore.congr fun _ => by simp only [Functor.map_map]
  obtain ⟨_, hstop⟩ := TidyTimedOn.of_polyTime (U := U) (id' (encIn := encClosedGateState))
  have ht := (listIsEmpty (encA := encUnary)).comp
    (encClosedGateState_indices_polyTime (id' (encIn := encClosedGateState)))
  exact TidyTimedOn.cond_polynomial ht hstop hstore' (fun _ a ha => by split <;> exact ha)

/-- The support relation exposes the exact replacement and the range of the sampled bundle. -/
theorem closedGateStep_cons_mem (S : LevelledSetup) {s x : ClosedGateState} {g : ℕ}
    {gs : List ℕ} (hi : s.indices = g :: gs) (hs : ClosedGateSupported S s)
    (hx : x ∈ (ProbComp.eval (closedGateStep S s)).support) :
    ∃ B : List ℕ, B.length = s.laneCount ∧ (∀ c ∈ B, c < s.key.N ^ 2) ∧
      x = {s with indices := gs, bundles := s.bundles.set (s.arity + 2 + g) B} := by
  simp only [closedGateStep, hi, List.isEmpty_cons, Bool.false_eq_true, ite_false,
    ProbComp.eval_map, PMF.mem_support_map_iff] at hx
  obtain ⟨B, hB, rfl⟩ := hx
  have hb := closed_bundle_program_support S (gateBundleInput s) hs hB
  exact ⟨B, hb.1, hb.2, by simp only [gateStateStore, hi, List.tail_cons, List.headD_cons]⟩

/-- The full gate countdown agrees with the ordered fold of the closed circuit evaluator. -/
theorem closedGateRun_eval (S : LevelledSetup) (s : ClosedGateState) (hs : ClosedGateSupported S s) :
    ProbComp.eval (OracleComp.iterate s.indices.length (closedGateStep S) s) =
      (ProbComp.eval ((s.indices.foldlM
        (closedCodeStep S s.lam (s.key.toPublic (S.tp s.lam)) s.arity s.laneCount s.gates)
        s.bundles).run)).map (fun B => {s with indices := [], bundles := B}) := by
  have hh (is : List ℕ) (s : ClosedGateState) (hs : ClosedGateSupported S s) :
      ProbComp.eval (OracleComp.iterate is.length (closedGateStep S) {s with indices := is}) =
        (ProbComp.eval ((is.foldlM
          (closedCodeStep S s.lam (s.key.toPublic (S.tp s.lam)) s.arity s.laneCount s.gates)
          s.bundles).run)).map (fun B => {s with indices := [], bundles := B}) := by
    induction is generalizing s with
    | nil =>
      simp only [List.length_nil, OracleComp.iterate_zero, ProbComp.eval_pure, List.foldlM_nil,
        Lib.Efficiency.drawRun_pure, PMF.pure_map]
    | cons g gs ih =>
      simp only [List.length_cons, OracleComp.iterate_succ_bind, closedGateStep,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_map, List.foldlM_cons, Lib.Efficiency.drawRun_bind, PMF.map_bind]
      let a : ClosedGateState := {s with indices := g :: gs}
      rw [show ProbComp.eval (closedBundleProgram S (gateBundleInput a)) =
        ProbComp.eval (S.closedGateBundle s.lam (s.key.toPublic (S.tp s.lam))
          .nand (closedCodeOperands s.gates s.bundles g) s.laneCount).run from
            closed_bundle_program_eval S (gateBundleInput a) hs]
      simp only [closedCodeStep, Lib.Efficiency.drawRun_bind, Lib.Efficiency.drawRun_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      congr 1
      funext B
      let b : ClosedGateState := {s with bundles := s.bundles.set (s.arity + 2 + g) B}
      exact ih b hs
  exact hh s.indices s hs

end LevelledHE.Lib.FHE

end
