module

public import LevelledHE.Lib.EfficiencyAlt.P1KeyGenMachineAgreement
public import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-! Strict polynomial-time fair-coin machines for the frozen KeyGen law.
Adapted from the first version's `KeyGenMachine` module. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime
open Efficiency (drawRun_bind drawRun_pure drawRun_mapM isPPTOn_drawModulus)

private noncomputable def keyGenBoundaryDraw (a : KeyGenDrawInput) :
    DrawComp (List (Option KeyGenFactors)) :=
  (List.range (a.layers + 1)).mapM fun _ => drawModulus a.t a.v

private noncomputable def keyGenInnerDraw (a : KeyGenDrawInput) :
    DrawComp (List (List (Option KeyGenFactors))) :=
  (List.range a.layers).mapM fun _ =>
    (List.range a.gamma).mapM fun _ => drawModulus a.t a.v

private noncomputable def keyGenDraws
    (transition : KeyGenTransitionInput → ProbComp KeyGenTransition) (a : KeyGenDrawInput) :
    ProbComp Keys := do
  let boundary ← (keyGenBoundaryDraw a).run
  let inner ← (keyGenInnerDraw a).run
  (keyGenFactorTables (boundary, inner)).elim (pure Keys.dummy)
    fun factors => keyGenAfterFactors transition (a, factors)

set_option maxHeartbeats 650000 in
private theorem isPPTOn_keyGenModuli {n : KeyGenDrawInput → ℕ}
    (hn : ComputableInPolyTime n encKeyGenDrawInput encUnary) :
    IsPPTOn encKeyGenDrawInput (encList (encSilentOption encKeyGenFactors))
      (fun a => ((List.range (n a)).mapM fun _ => drawModulus a.t a.v).run) := by
  let ei := encProd encKeyGenDrawInput encNat
  have harg : ComputableInPolyTime (fun a : KeyGenDrawInput × ℕ => (a.1.t, a.1.v))
      ei (encProd encUnary encUnary) := by
    polytime [ei, encKeyGenDrawInput, KeyGenDrawInput.t, KeyGenDrawInput.v]
  have hsample : IsPPTOn ei (encSilentOption encKeyGenFactors)
      (fun a : KeyGenDrawInput × ℕ => (drawModulus a.1.t a.1.v).run) :=
    isPPTOn_drawModulus.preprocess (prepare := fun a : KeyGenDrawInput × ℕ => (a.1.t, a.1.v)) harg
  have hdraw := IsPPTOn.mapMWith (input := encKeyGenDrawInput)
    (element := encNat) (output := encSilentOption encKeyGenFactors)
    (program := fun (a : KeyGenDrawInput) (_ : ℕ) => (drawModulus a.t a.v).run)
    (list := fun a => List.range (n a)) hsample (range_binary.comp hn)
  exact hdraw.congr fun a => by simp only [drawRun_mapM]

private abbrev BoundaryDraw := List (Option KeyGenFactors)
private abbrev encBoundaryDraw : BoundaryDraw ↪ List Bool :=
  encList (encSilentOption encKeyGenFactors)
private abbrev InnerDraw := List BoundaryDraw
private abbrev encInnerDraw : InnerDraw ↪ List Bool := encList encBoundaryDraw
private abbrev AfterBoundary := KeyGenDrawInput × BoundaryDraw
private abbrev encAfterBoundary : AfterBoundary ↪ List Bool :=
  encProd encKeyGenDrawInput encBoundaryDraw
private abbrev AfterInner := AfterBoundary × InnerDraw
private abbrev encAfterInner : AfterInner ↪ List Bool := encProd encAfterBoundary encInnerDraw

set_option maxHeartbeats 650000 in
private theorem isPPTOn_keyGenDraws
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition) :
    IsPPTOn encKeyGenDrawInput encKeys (keyGenDraws transition) := by
  have hL : ComputableInPolyTime KeyGenDrawInput.layers encKeyGenDrawInput encUnary :=
    by polytime [encKeyGenDrawInput, KeyGenDrawInput.layers]
  have hgamma : ComputableInPolyTime KeyGenDrawInput.gamma encKeyGenDrawInput encUnary :=
    by polytime [encKeyGenDrawInput, KeyGenDrawInput.gamma]
  have hb : IsPPTOn encKeyGenDrawInput encBoundaryDraw (fun a => (keyGenBoundaryDraw a).run) :=
    isPPTOn_keyGenModuli (unary_add' hL (.const 1))
  have hrows := (isPPTOn_keyGenModuli hgamma).preprocess (fst encKeyGenDrawInput encNat)
  have hi : IsPPTOn encKeyGenDrawInput encInnerDraw (fun a => (keyGenInnerDraw a).run) :=
    (IsPPTOn.mapMWith (program := fun (a : KeyGenDrawInput) (_ : ℕ) =>
      ((List.range a.gamma).mapM fun _ => drawModulus a.t a.v).run) hrows
      (range_binary.comp hL)).congr fun a => by
        simp only [keyGenInnerDraw, drawRun_mapM, Function.comp_apply]
  have htables : ComputableInPolyTime
      (fun p : AfterInner => keyGenFactorTables (p.1.2, p.2))
      encAfterInner (encSilentOption encKeyGenFactorTables) :=
    polyTime_keyGenFactorTables.comp ((fst encAfterBoundary encInnerDraw).snd'.prod
      (snd encAfterBoundary encInnerDraw))
  have hprep : ComputableInPolyTime (fun p : AfterInner × KeyGenFactorTables => (p.1.1.1, p.2))
      (encProd encAfterInner encKeyGenFactorTables) encKeyGenState :=
    (fst encAfterInner encKeyGenFactorTables).fst'.fst'.prod (snd _ _)
  have hcont := IsPPTOn.optionElim
    (onSome := fun (p : AfterInner) factors => keyGenAfterFactors transition (p.1.1, factors))
    htables
    (ComputableInPolyTime.const (encIn := encAfterInner) (encOut := encKeys) Keys.dummy).isPPTOn
    ((isPPTOn_keyGenAfterFactors htransition).preprocess hprep)
  have hstep := (hi.preprocess (fst encKeyGenDrawInput encBoundaryDraw)).bind_with
    (second := fun (p : AfterBoundary) (inner : InnerDraw) =>
      (keyGenFactorTables (p.2, inner)).elim (pure Keys.dummy)
        fun factors => keyGenAfterFactors transition (p.1, factors))
    hcont
  exact hb.bind_with (second := fun a boundary => do
    let inner ← (keyGenInnerDraw a).run
    (keyGenFactorTables (boundary, inner)).elim (pure Keys.dummy)
      fun factors => keyGenAfterFactors transition (a, factors)) hstep

private noncomputable def keyGenPrepare (S : LevelledSetup) (p : ℕ × ℕ) : KeyGenDrawInput :=
  (p.1, p.2, (S.paramTable p.1).t, (S.paramTable p.1).Gamma, logLam p.1)

private theorem unary_gamma_at_lambda (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.paramTable lam).Gamma) encUnary encUnary := by
  have ht := Efficiency.unary_t_at_lambda S htable
  have ha := (unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' ht (const 1)))
  exact unary_add' (unary_mul' (const 9) ((unary_pow 3).comp ha)) (const 1)

private theorem polyTime_packKeyGenInput {t gamma v : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hg : ComputableInPolyTime gamma encUnary encUnary)
    (hv : ComputableInPolyTime v encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2, t p.1, gamma p.1, v p.1))
      encKeyGenInput encKeyGenDrawInput := by
  have hlam := fst encUnary encUnary
  have hL := snd encUnary encUnary
  exact hlam.prod (hL.prod ((ht.comp hlam).prod ((hg.comp hlam).prod (hv.comp hlam))))

private theorem polyTime_keyGenPrepare (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (keyGenPrepare S) encKeyGenInput encKeyGenDrawInput := by
  have ht : ComputableInPolyTime (fun lam => (S.paramTable lam).t) encUnary encUnary :=
    Efficiency.unary_t_at_lambda S htable
  have hg := unary_gamma_at_lambda S htable
  exact polyTime_packKeyGenInput ht hg Efficiency.unary_logLam

open Classical in
set_option maxHeartbeats 650000 in
private theorem eval_keyGenDraws_eq (S : LevelledSetup)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : KeyGenTransitionLaw S transition) (lam L : ℕ) (hTests : S.Tests lam) :
    ProbComp.eval (keyGenDraws transition (keyGenPrepare S (lam, L))) =
      ProbComp.eval (S.keyGen lam L).run := by
  simp only [keyGenDraws, LevelledSetup.keyGen, ite_eq_left hTests, drawRun_bind, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  refine PMF.bind_congr_on_support _ _ _ fun i hi => ?_
  cases hb' : b.mapM id with
  | none => simp [keyGenFactorTables, hb', drawRun_pure]
  | some boundary =>
    cases hi' : i.mapM (·.mapM id) with
    | none => simp [keyGenFactorTables, hb', hi', drawRun_pure]
    | some inner =>
      have htable : keyGenFactorTables (b, i) = some (boundary, inner) := by
        simp [keyGenFactorTables, hb', hi']
      have hvalid : KeyGenValidFactors L (S.prm lam).Gamma (boundary, inner) :=
        keyGenValidFactors_of_support (t := (S.prm lam).t) (v := logLam lam) (raw := (b, i))
          hb hi htable
      simp only [htable, Option.elim_some]
      rw [eval_keyGenAfterFactors_eq S htransition hTests hvalid]
      have hmod (i h : ℕ) :
          modOf (keyGenInner ((lam, L, (S.prm lam).t, (S.prm lam).Gamma, logLam lam),
            (boundary, inner)) i h) =
            if h < (S.prm lam).Gamma then modOf ((inner.getD i []).getD h (0, 0))
            else modOf (boundary.getD (i + 1) (0, 0)) := by
        change modOf (if h < (S.prm lam).Gamma then (inner.getD i []).getD h (0, 0)
          else boundary.getD (i + 1) (0, 0)) = _
        split <;> rfl
      simp only [keyGenFinish, keyGenPrepare, KeyGenDrawInput.layers, KeyGenDrawInput.t,
        KeyGenDrawInput.gamma, KeyGenDrawInput.lam, LevelledSetup.paramTable, keyGenBoundary]
      simp only [hmod]

open Classical in
/-- The setup test and transition sampler suffice for a strict KeyGen machine. The machine
executes the capped sampling law, including both prime tables before any failure branch. -/
theorem isPPTOn_keyGen (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition)
    (hlaw : KeyGenTransitionLaw S transition) :
    IsPPTOn encKeyGenInput encKeys (fun a : ℕ × ℕ => (S.keyGen a.1 a.2).run) := by
  have hyes := (isPPTOn_keyGenDraws htransition).preprocess (polyTime_keyGenPrepare S htable)
  have htest : ComputableInPolyTime (fun a : ℕ × ℕ => decide (S.Tests a.1)) encKeyGenInput encBool :=
    (encParamTable_testsPass_polyTime htable).comp (fst encUnary encUnary)
  refine (IsPPTOn.ite (condition := fun a => S.Tests a.1) htest hyes
    (ComputableInPolyTime.const (encOut := encKeys) Keys.clear).isPPTOn).congr fun a => ?_
  by_cases h : S.Tests a.1
  · rw [ite_eq_left h]
    exact eval_keyGenDraws_eq S hlaw a.1 a.2 h
  · rw [ite_eq_right h, LevelledSetup.keyGen, ite_eq_right h, drawRun_pure]

open Polynomial in
/-- KeyGen's unary input length fits the product bound in the efficiency statement. -/
theorem keyGen_timed (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition)
    (hlaw : KeyGenTransitionLaw S transition) :
    ∃ p : Polynomial ℕ,
      TimedOn encKeyGenInput encKeys
        (fun a : ℕ × ℕ => (S.keyGen a.1 a.2).run)
        (fun _ : Unit => Set.univ)
        (fun _ a => p.eval ((a.2 + 1) * (a.1 + 1))) := by
  obtain ⟨T, hbound, hmachine⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_keyGen S htable htransition hlaw)
  obtain ⟨c, d, hT⟩ := hbound.exists_le
  refine ⟨monomial d (c * 2 ^ d), T, hmachine, fun _ a _ => (hT a).trans ?_⟩
  have hlen : (encKeyGenInput a).length + 1 ≤ 2 * ((a.2 + 1) * (a.1 + 1)) := by
    simp only [encKeyGenInput, length_encProd, encUnary_apply, List.length_replicate]
    nlinarith only [Nat.zero_le (a.1 * a.2), Nat.zero_le a.2]
  dsimp only
  rw [eval_monomial, mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)

end LevelledHE.Lib.EfficiencyAlt

end
