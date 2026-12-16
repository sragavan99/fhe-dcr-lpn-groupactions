module

public import LevelledHE.Lib.ClosedMachineAlt.Soundness
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy
import LevelledHE.Lib.FHEEvalScheduleAlt.LaneBound
import LevelledHE.Lib.FHE.ClosedCountdown
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Cslib.Foundations.Data.Polynomial.Monotone

/-! Repeated calls to the same closed lane create one bundle in draw order. -/

@[expose] public section

namespace LevelledHE.Lib.FHEEvalScheduleAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ClosedMachineAlt EfficiencyAlt ComputableInPolyTime

/-- A unary number of lanes and the common request for all the lanes. -/
abbrev ClosedBundleInput := ℕ × ClosedLaneInput

abbrev encClosedBundleInput : ClosedBundleInput ↪ List Bool :=
  encProd encUnary encClosedLaneInput

/-- Calls in the bundle must use supported lane data. -/
def ClosedBundleSupported (S : LevelledSetup) (a : ClosedBundleInput) : Prop :=
  ClosedLaneSupported S a.2

/-- Make independent calls to the closed lane machine and return their results in order. -/
noncomputable def closedBundleProgram (S : LevelledSetup) (a : ClosedBundleInput) : ProbComp (List ℕ) :=
  (List.range a.1).mapM fun _ => closedLaneProgram S a.2

/-- Each call has the draw law of the original capped lane. -/
theorem closed_bundle_program_eval (S : LevelledSetup) (a : ClosedBundleInput)
    (ha : ClosedBundleSupported S a) :
    ProbComp.eval (closedBundleProgram S a) =
      ProbComp.eval (S.closedGateBundle a.2.1 (a.2.2.1.toPublic (S.tp a.2.1))
        a.2.2.2.1 a.2.2.2.2 a.1).run := by
  simp only [closedBundleProgram, LevelledSetup.closedGateBundle, Efficiency.drawRun_mapM,
    ProbComp.eval_mapM, Function.comp_def, closed_lane_program_eval S a.2 ha]

private theorem closedBundle_support_rel (S : LevelledSetup) (a : ClosedBundleInput) {B : List ℕ}
    (hB : B ∈ (ProbComp.eval (closedBundleProgram S a)).support) :
    List.Forall₂ (fun _ c => c ∈ (ProbComp.eval (closedLaneProgram S a.2)).support) (List.range a.1) B :=
  (ProbComp.mem_support_mapM_iff _ _ _).mp hB

/-- The supported bundle has a residue for each requested lane. -/
theorem closed_bundle_program_support (S : LevelledSetup) (a : ClosedBundleInput)
    (ha : ClosedBundleSupported S a) {B : List ℕ}
    (hB : B ∈ (ProbComp.eval (closedBundleProgram S a)).support) :
    B.length = a.1 ∧ ∀ c ∈ B, c < a.2.2.1.N ^ 2 := by
  have hrel := closedBundle_support_rel S a hB
  refine ⟨hrel.length_eq.symm.trans List.length_range, ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hs := Sanity.Chain.forall₂_getElem hrel i (hrel.length_eq.symm ▸ hi) hi
  rw [closed_lane_program_eval S a.2 ha] at hs
  exact closedLane_data_lt S a.2.1 a.2.2.1 (Lanes.modulus_pos ha.2.1.1)
    ha.2.2 a.2.2.2.1 a.2.2.2.2 hs

private abbrev BundleState := ClosedBundleInput × List ℕ

private abbrev encBundleState : BundleState ↪ List Bool :=
  encProd encClosedBundleInput (encList encNat)

private def bundleCommit (x : BundleState) (c : ℕ) : BundleState :=
  ((x.1.1 - 1, x.1.2), x.2 ++ [c])

private noncomputable def bundleStep (S : LevelledSetup) (x : BundleState) : ProbComp BundleState :=
  bundleCommit x <$> closedLaneProgram S x.1.2

private theorem bundleIterate_eq (S : LevelledSetup) (x : BundleState) (n : ℕ) :
    OracleComp.iterate n (bundleStep S) x =
      (fun B => ((x.1.1 - n, x.1.2), x.2 ++ B)) <$> closedBundleProgram S (n, x.1.2) := by
  induction n with
  | zero => simp [closedBundleProgram]
  | succ n ih =>
    rw [OracleComp.iterate_succ, ih]
    simp only [closedBundleProgram, List.range_succ, List.mapM_append, bundleStep, bind_map_left,
      List.mapM_cons, List.mapM_nil, bind_pure_comp, map_pure, Functor.map_map, map_bind]
    apply congrArg (fun next => closedBundleProgram S (n, x.1.2) >>= next)
    funext B
    apply congrArg (fun write => write <$> closedLaneProgram S x.1.2)
    funext c
    simp only [bundleCommit, Nat.sub_sub, List.append_assoc]

private def bundleStart (a : ClosedBundleInput) : BundleState := (a, [])

private theorem bundleStart_polytime : ComputableInPolyTime bundleStart encClosedBundleInput encBundleState :=
  id'.prod (const [])

private theorem bundleCommit_polytime :
    ComputableInPolyTime (fun a : BundleState × ℕ => bundleCommit a.1 a.2)
      (encProd encBundleState encNat) encBundleState := by
  have h := fst encBundleState encNat
  have hc := snd encBundleState encNat
  exact ((unary_sub' h.fst'.fst' (const 1)).prod h.fst'.snd').prod
    (listAppend' h.snd' (cons' hc (const [])))

private theorem bundleTest_polytime :
    ComputableInPolyTime (fun x : BundleState => if x.1.1 = 0 then [] else [true])
      encBundleState encBits := by
  have hn := (fst encClosedBundleInput (encList encNat)).fst'
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite (hn.decide_eq' (const 0))
    (const (encOut := encBits) []) (const [true])

private theorem bundleStep_decreases (S : LevelledSetup) (x : BundleState) (hx : 0 < x.1.1)
    (y : BundleState) (hy : y ∈ (ProbComp.eval (bundleStep S x)).support) :
    y.1.1 + 1 = x.1.1 := by
  rw [bundleStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  obtain ⟨c, _, rfl⟩ := hy
  change x.1.1 - 1 + 1 = x.1.1
  omega

private theorem encBundleState_ne_nil (x : BundleState) : encBundleState x ≠ [] := by
  apply List.ne_nil_of_length_pos
  change 0 < (encProd encClosedBundleInput (encList encNat) x).length
  simp only [length_encProd]
  omega

private theorem bundleRemaining_le (x : BundleState) : x.1.1 ≤ (encBundleState x).length := by
  change x.1.1 ≤ (encProd (encProd encUnary encClosedLaneInput) (encList encNat) x).length
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- A reusable lane machine with a supported clock polynomial in the request length. -/
def ClosedLaneMachine (S : LevelledSetup) : Prop :=
  ∃ p : Polynomial ℕ, TidyTimedOn encClosedLaneInput encNat (closedLaneProgram S)
    (fun _ : Unit => {a | ClosedLaneSupported S a}) (fun _ a => p.eval (encClosedLaneInput a).length)

private theorem bundleStep_tidy (S : LevelledSetup) (hLane : ClosedLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encBundleState encBundleState (bundleStep S)
      (fun _ : Unit => {x | ClosedBundleSupported S x.1})
      (fun _ x => p.eval (encBundleState x).length) := by
  obtain ⟨_, hLane⟩ := hLane
  obtain ⟨q, hRead⟩ := hLane.preprocess_polytime
    (U := fun _ : Unit => {x : BundleState | ClosedBundleSupported S x.1})
    (fst encClosedBundleInput (encList encNat) |>.snd') (fun _ _ hx => hx)
  obtain ⟨r, hPair⟩ := hRead.pair (id' (encIn := encBundleState))
  have hPair' : TidyTimedOn encBundleState (encProd encBundleState encNat)
      (fun x => (fun c => (x, c)) <$> closedLaneProgram S x.1.2)
      (fun _ : Unit => {x | ClosedBundleSupported S x.1})
      (fun _ x => (r + q).eval (encBundleState x).length) := by
    simpa only [Polynomial.eval_add] using hPair
  obtain ⟨s, hWrite⟩ := hPair'.map_polytime bundleCommit_polytime
  exact ⟨s, hWrite.congr fun x => by simp only [bundleStep, Functor.map_map]⟩

private noncomputable def bundleSizeBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.X * (2 * p + 1)

private theorem bundlePrefix_bounded (S : LevelledSetup) (x : BundleState)
    (hx : ClosedBundleSupported S x.1) {p : Polynomial ℕ}
    (hp : TidyTimedOn encClosedLaneInput encNat (closedLaneProgram S)
      (fun _ : Unit => {a | ClosedLaneSupported S a}) (fun _ a => p.eval (encClosedLaneInput a).length))
    {i : ℕ} (hi : i ≤ x.1.1) {y : BundleState}
    (hy : y ∈ (ProbComp.eval (OracleComp.iterate i (bundleStep S) x)).support) :
    ClosedBundleSupported S y.1 ∧
      (encBundleState y).length ≤ (bundleSizeBound p).eval (encBundleState x).length := by
  obtain ⟨a, previous⟩ := x
  rw [bundleIterate_eq, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  obtain ⟨B, hB, rfl⟩ := hy
  have hrel := closedBundle_support_rel S (i, a.2) hB
  let n := (encBundleState (a, previous)).length
  have hLaneLen : (encClosedLaneInput a.2).length ≤ n := by
    change (encClosedLaneInput a.2).length ≤
      (encProd (encProd encUnary encClosedLaneInput) (encList encNat) (a, previous)).length
    simp only [length_encProd]
    omega
  have hBlen : B.length ≤ n :=
    (hrel.length_eq.symm.trans List.length_range).le.trans
      (hi.trans (bundleRemaining_le (a, previous)))
  have hBval (c : ℕ) (hc : c ∈ B) : (encNat c).length ≤ p.eval n := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hs := Sanity.Chain.forall₂_getElem hrel j (hrel.length_eq.symm ▸ hj) hj
    exact (hp.length_le () a.2 hx _ hs).trans (Polynomial.eval_mono p hLaneLen)
  have hBcode := length_encList_le encNat B hBval
  have hcode : (encClosedBundleInput (a.1 - i, a.2)).length ≤ (encClosedBundleInput a).length := by
    simp only [encClosedBundleInput, length_encProd, encUnary_apply, List.length_replicate]
    omega
  refine ⟨hx, ?_⟩
  change (encBundleState ((a.1 - i, a.2), previous ++ B)).length ≤ (bundleSizeBound p).eval n
  rw [length_encProd encClosedBundleInput (encList encNat)]
  simp only [encList_append, List.length_append, ← Nat.add_assoc]
  simp only [bundleSizeBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  have hn : 2 * (encClosedBundleInput a).length + 1 + (encList encNat previous).length = n :=
    (length_encProd encClosedBundleInput (encList encNat) (a, previous)).symm
  have hbound := hBcode.trans (Nat.mul_le_mul_right (2 * p.eval n + 1) hBlen)
  have hfront := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcode) 1)
    (encList encNat previous).length
  exact Nat.add_le_add (hfront.trans_eq hn) hbound

private theorem bundleReadout_tidy (S : LevelledSetup) {p : Polynomial ℕ}
    (hLoop : TidyTimedOn encBundleState encBundleState
      (fun x => OracleComp.iterate x.1.1 (bundleStep S) x)
      (fun _ : Unit => {x | ClosedBundleSupported S x.1})
      (fun _ x => p.eval (encBundleState x).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => q.eval (encClosedBundleInput a).length) := by
  obtain ⟨_, hFinish⟩ := hLoop.map_polytime (snd encClosedBundleInput (encList encNat))
  obtain ⟨q, hWhole⟩ := hFinish.preprocess_polytime
    (U := fun _ : Unit => {a | ClosedBundleSupported S a}) bundleStart_polytime
    (fun _ _ ha => ha)
  refine ⟨q, hWhole.congr fun a => congrArg ProbComp.eval ?_⟩
  rw [bundleIterate_eq]
  simp only [bundleStart, List.nil_append, Functor.map_map]
  exact id_map _

/-- The unary lane count and the bounded growth of the accumulated results give a polynomial bundle
clock in the encoded request length. -/
theorem closedBundle_tidy (S : LevelledSetup) (hLane : ClosedLaneMachine S) :
    ∃ p : Polynomial ℕ, TidyTimedOn encClosedBundleInput (encList encNat) (closedBundleProgram S)
      (fun _ : Unit => {a | ClosedBundleSupported S a})
      (fun _ a => p.eval (encClosedBundleInput a).length) := by
  obtain ⟨_, hStep⟩ := bundleStep_tidy S hLane
  obtain ⟨p, hp⟩ := hLane
  obtain ⟨_, hLoop⟩ := FHE.tidy_countdown_polynomial (remaining := fun x : BundleState => x.1.1)
    (B := bundleSizeBound p) hStep bundleTest_polytime encBundleState_ne_nil (bundleStep_decreases S)
    (fun x _ => bundleRemaining_le x)
    (fun x hx _ hi _ hy => bundlePrefix_bounded S x hx hp hi hy)
  exact bundleReadout_tidy S hLoop

end LevelledHE.Lib.FHEEvalScheduleAlt

end
