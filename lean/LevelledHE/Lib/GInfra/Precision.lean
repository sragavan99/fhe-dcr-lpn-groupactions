module

public import LevelledHE.Lib.GInfra.Coherent
public import LevelledHE.Defs.G.Scheme
public import CslibFrontier.Probability.PMF.Event

@[expose] public section

namespace LevelledHE.Lib.GInfra

open Cslib Cslib.Probability Cslib.Quantum Matrix LevelledHE.G
open P2 (Density QWord)
open scoped ENNReal Kronecker

/-- With the classical record forgotten, a finite draw of density matrices is their weighted
mixture, with the trivial outcome register retained. -/
private theorem recordedState_finite_draw {T X : Type*} [Fintype T] [Fintype X] [DecidableEq X]
    (p : PMF T) (post : T → Density X) :
    P2.PrimitiveCode.recordedState (p.map (fun t => ((), post t))) =
      ∑ t, ((p t).toReal : ℂ) • ((Density.basis ()).tensor (post t)).val := by
  classical
  ext x y
  obtain ⟨⟨⟩, i⟩ := x
  obtain ⟨⟨⟩, j⟩ := y
  simp only [P2.PrimitiveCode.recordedState, Matrix.of_apply, ite_true, Matrix.sum_apply,
    Matrix.smul_apply, P2.Density.tensor, Matrix.kronecker_apply, Sanity.P2.Quantum.basis_entry,
    and_self, one_mul, smul_eq_mul]
  let term (t : T) (s : Density X) := if post t = s then ((p t).toReal : ℂ) * (post t).val i j else 0
  have hpoint (s : Density X) : (((p.map (fun t => ((), post t))) ((), s)).toReal : ℂ) * s.val i j =
      ∑ t, term t s := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum, Complex.ofReal_sum, Finset.sum_mul]
    · apply Finset.sum_congr rfl
      intro t _
      by_cases h : post t = s
      · simp [term, h]
      · simp [term, h, Ne.symm h]
    · intro t _
      by_cases h : post t = s
      · simp [h, PMF.apply_ne_top]
      · simp [Ne.symm h]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (f := term)]
  · exact Finset.sum_congr rfl fun t _ => tsum_ite_eq' (post t) _
  · exact fun t _ => (hasSum_ite_eq (post t) (((p t).toReal : ℂ) * (post t).val i j)).summable.congr (fun s => by simp [term, eq_comm])

private theorem recordedState_single {X : Type*} [Fintype X] [DecidableEq X]
    (state : Density X) :
    P2.PrimitiveCode.recordedState (PMF.pure ((), state)) = ((Density.basis ()).tensor state).val := by
  have h := recordedState_finite_draw (PMF.pure ()) (fun _ => state)
  simpa only [PMF.pure_map, Finset.univ_unique, Finset.sum_singleton, PMF.pure_apply_self,
    ENNReal.toReal_one, Complex.ofReal_one, one_smul] using h

private theorem traceDistance_recorded_finite_le {T X : Type*} [Fintype T] [Fintype X] [DecidableEq X]
    (p : PMF T) (post : T → Density X) (ideal : Density X)
    (bad : Set T) (good : ∀ t, t ∉ bad → post t = ideal) :
    traceDistance (P2.PrimitiveCode.recordedState (p.map (fun t => ((), post t))))
        (P2.PrimitiveCode.recordedState (PMF.pure ((), ideal))) ≤ (p.toOuterMeasure bad).toReal := by
  classical
  rw [recordedState_finite_draw, recordedState_single, PMF.toOuterMeasure_apply_toReal]
  let A := fun t => ((Density.basis ()).tensor (post t)).val
  let B := ((Density.basis ()).tensor ideal).val
  have hnorm : (∑ t : T, ((p t).toReal : ℂ)) = 1 := by exact_mod_cast PMF.sum_toReal p
  have hB : (∑ t : T, ((p t).toReal : ℂ) • B) = B := by rw [← Finset.sum_smul, hnorm, one_smul]
  change traceDistance (∑ t, ((p t).toReal : ℂ) • A t) B ≤ _
  rw [← hB]
  refine (traceDistance_sum_smul_le Finset.univ (fun t => (p t).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) A (fun _ => B)).trans ?_
  apply Finset.sum_le_sum
  intro t _
  by_cases h : t ∈ bad
  · rw [ite_eq_left h]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (traceDistance_le_one
      ((Density.basis ()).tensor (post t)).property ((Density.basis ()).tensor ideal).property)
      (ENNReal.toReal_nonneg (a := p t))
  · simp [A, B, good t h, h]

set_option backward.isDefEq.respectTransparency false in
/-- Each fresh-tape call differs from the exact action by at most the bad-tape probability.
The reference register and the supported input may be entangled. -/
theorem fixedSchedule_ofCoh_hasError {b : ℕ} (F : ActionFamily) (D : GroupAction b)
    (validDescription : F.ValidDescription D) (bound : CohBound F.coh (F.tapeBits b) D) :
    (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)).HasError (D := D) (actionError b) := by
  classical
  intro R _ _ ρ supported
  let U := PMF.uniformOfFintype (Fin (F.tapeBits b) → Bool)
  let tapes := fun t : Fin (F.tapeBits b) → Bool => List.ofFn t
  let bad := {t | ¬ (F.coh (D.pp, tapes t)).GoodFor D}
  let post t :=
    reversiblePost (F.coh (D.pp, tapes t))
      (F.cohWellFormed b D.pp D _ validDescription (List.length_ofFn (f := t))) ρ
  let ideal := ρ.applyUnitary (onFirst D.coherentGate)
  have hgood (t : Fin (F.tapeBits b) → Bool) (h : t ∉ bad) : post t = ideal := by
    have hg : F.GoodTape D (tapes t) := ⟨List.length_ofFn, not_not.mp h⟩
    have eq₁ := implementation_runWithRecord_good D (F.coh (D.pp, tapes t))
      (F.cohWellFormed b D.pp D _ validDescription hg.1) hg.2 ρ supported
    rw [implementation_runWithRecord_eq_pure] at eq₁
    have hin : ((([] : List Bool), (Fin.elim0 : QWord 0)), post t) ∈
        (PMF.pure (([], Fin.elim0), ideal)).support := by
      rw [← eq₁]
      simp [post]
    simpa using hin
  have hbound : (U.toOuterMeasure bad).toReal ≤ actionError b := by
    unfold CohBound at bound
    simp only [BitString.eval_sampleList, BitString.uniformList, PMF.toOuterMeasure_map_apply] at bound
    exact bound
  let forget := fun result : List Bool × Density (QWord (b + D.pointBits + D.pointBits) × R) =>
    ((), result.2)
  have hactual :
      ((FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)).runLocal D.coherentGate ρ).map forget =
        U.map (fun t => ((), post t)) := by
    simp only [FixedSchedule.ofCoh, FixedSchedule.runLocal, BitString.eval_sampleList,
      BitString.uniformList, PMF.bind_map, PMF.map_bind]
    conv_rhs => rw [PMF.map]
    congr 1
    funext t
    dsimp only [Function.comp_apply]
    rw [dite_eq_left (F.cohWellFormed b D.pp D (tapes t) validDescription (by simp [tapes])),
      implementation_runWithRecord_eq_pure, PMF.pure_map, PMF.pure_map]
  change traceDistance (P2.PrimitiveCode.recordedState
      (((FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)).runLocal D.coherentGate ρ).map forget))
    (P2.PrimitiveCode.recordedState ((PMF.pure ([], ideal)).map forget)) ≤ actionError b
  rw [hactual, PMF.pure_map]
  exact (traceDistance_recorded_finite_le U post ideal bad hgood).trans hbound

/-- Inspection installs the same tape width and generator used by the precision estimate. -/
theorem evalSchedule_ofCoh_at {b : ℕ} (F : ActionFamily) (D : GroupAction b)
    (validDescription : F.ValidDescription D) :
    EvalSchedule.ofCoh F b D.pointBits D.pp = FixedSchedule.ofCoh F b D.pointBits D.pp
      (F.tapeBits b) := by
  simp only [EvalSchedule.ofCoh, F.inspectSpec b D.pp D validDescription, Option.map_some,
    Option.getD_some]

/-- An Eval procedure whose semantic description comes from the family inherits the precision
of the family's installed schedule. -/
theorem installedPrecision {α : Type} (F : ActionFamily) (proc : EvalProcedure α)
    (qualified : ∀ d ∈ proc.semantic,
      F.description proc.b proc.pp = some d.val ∧ CohBound F.coh (F.tapeBits proc.b) d.val) :
    proc.ScheduleHasError (EvalSchedule.ofCoh F) := by
  obtain ⟨b, width, pp, semantics, raw⟩ := proc
  right
  dsimp only
  cases hs : semantics with
  | none => trivial
  | some d =>
    obtain ⟨D, hwidth⟩ := d
    have hd := qualified ⟨D, hwidth⟩ (by simp [hs])
    change F.description b pp = some D ∧ CohBound F.coh (F.tapeBits b) D at hd
    obtain ⟨hdesc, hbound⟩ := hd
    have hpp := F.descriptionWord b pp D hdesc
    subst pp
    subst width
    change (EvalSchedule.ofCoh F b D.pointBits D.pp).HasError (D := D) (actionError b)
    rw [evalSchedule_ofCoh_at F D hdesc]
    exact fixedSchedule_ofCoh_hasError F D hdesc hbound

/-- Attaching the raw description by `ofRaw` supplies the semantic-description premise
automatically. -/
theorem installedPrecision_ofRaw {α : Type} (F : ActionFamily) (b width : ℕ) (pp : List Bool)
    (raw : P2.Procedure b width α)
    (bound : ∀ D, F.description b pp = some D → CohBound F.coh (F.tapeBits b) D) :
    (EvalProcedure.ofRaw F b width pp raw).ScheduleHasError (EvalSchedule.ofCoh F) := by
  apply installedPrecision
  intro d hd
  change d ∈ (F.description b pp).bind (fun D =>
    if h : D.pointBits = width then some ⟨D, h⟩ else none) at hd
  change F.description b pp = some d.val ∧ CohBound F.coh (F.tapeBits b) d.val
  cases hsem : F.description b pp with
  | none => simp [hsem] at hd
  | some D =>
    by_cases hw : D.pointBits = width
    · have h : ⟨D, hw⟩ = d := by simpa [hsem, hw] using hd
      subst d
      exact ⟨rfl, bound D hsem⟩
    · simp [hsem, hw] at hd

end LevelledHE.Lib.GInfra
end
