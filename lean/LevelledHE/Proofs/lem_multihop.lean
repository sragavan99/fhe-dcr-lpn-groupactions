module

public import LevelledHE.Statements.lem_multihop
public import LevelledHE.Proofs.lem_closed_correct
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Proofs.lem_admissible
import LevelledHE.Lib.ClosedAlt.Adaptive
import LevelledHE.Lib.ClosedAlt.Keys
import LevelledHE.Lib.ClosedAlt.Words
import LevelledHE.Lib.Closed.EvalSupport
import LevelledHE.Lib.Lanes.Traversal
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus

/-! The finite-prefix first-bad-output argument for the closed scheme. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.ClosedAlt Lib.Closed Lib.Lanes

private theorem closedEval_bad_le (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed)
    (d : TransitionData) (hpub : key.pub = d.toPublic (S.tp lam))
    {N : ℕ} (hsrc : d.N = N) (hm : IsModulus (S.prm lam).t N)
    {m : ℕ} (C : NandCircuit m 1) (inputs : Fin m → List Bool) (bits : Fin m → Bool)
    (hgood : ∀ i, S.ClosedGood lam (.modulus N) (inputs i) (bits i)) :
    Pr[ProbComp.eval (DrawComp.run (S.closedEval lam (.key d) ⟨m, C⟩ (List.ofFn inputs))),
      {c | ¬ S.ClosedGood lam (.modulus N) c (NandCircuit.eval C bits 0)}] ≤ closedError lam := by
  classical
  let t := (S.prm lam).t
  let ν := (S.prm lam).nu
  have hkeyN : key.pub.N = N := by rw [hpub]; exact hsrc
  have hparse i : ∃ B, readClosedBundle t ν N (inputs i) = some B ∧ GoodBundle N B (bits i) := by
    obtain ⟨n, B, he, hr, hb⟩ := (hgood i).1 ht
    cases he
    exact ⟨B, hr, hb⟩
  choose B hread hB using hparse
  have hshape i := (readClosedBundle_sound (hread i)).1
  have hinput : (fun i : Fin m => closedInputBundle t ν d.N ((List.ofFn inputs).getD i [])) = B := by
    funext i
    have hi : i.val < (List.ofFn inputs).length := by simp
    rw [closedInputBundle, hsrc, List.getD_eq_getElem _ _ hi, List.getElem_ofFn, hread i]
    rfl
  have hcorrect := (lem_closed_correct S hgen lam ht key hk m C bits B (fun i => by
    rw [hkeyN]
    exact ⟨hshape i, hB i⟩))
  have hcorrect' := hcorrect.1.trans hcorrect.2
  let law := ProbComp.eval (DrawComp.run (S.closedEvalBundles lam key.pub C B))
  let write := fun (out : List ℕ) => out.flatMap (writeBits (4 * t))
  let b := NandCircuit.eval C bits 0
  have hmap : ProbComp.eval (DrawComp.run (S.closedEval lam (.key d) ⟨m, C⟩ (List.ofFn inputs))) =
      law.map write := by
    simp only [LevelledSetup.closedEval, ite_eq_left ht]
    change ProbComp.eval (DrawComp.run (S.closedEvalBundles lam (d.toPublic (S.tp lam)) C
      (fun i => closedInputBundle t ν d.N ((List.ofFn inputs).getD i [])) >>= fun out =>
        pure (write out))) = law.map write
    rw [← hpub, hinput]
    simp only [eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
    rw [← eval_run_eq_evalWith]
    change law.bind (PMF.pure ∘ write) = law.map write
    rw [PMF.bind_pure_comp]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_toReal_mono_on_support law (t := {out | ¬ GoodBundle key.pub.N out b})
    ?_).trans hcorrect'
  intro out hout hbad hb
  obtain ⟨hlen, hval⟩ := closedEvalBundles_support S lam key hk C B hout
  have ht64 : 64 ≤ t := ht.t_ge
  have ht3 : 3 ≤ t := by omega
  have ht0 : 0 < t := by omega
  have hν : 0 < ν := (by decide : 0 < 4096).trans_le (Sanity.Levelled.nu_ge S lam)
  have hwidth := (lem_paillier t N ht3 hm).2.2.2.2.1.le
  apply hbad
  refine ⟨fun _ => ⟨N, out, rfl, ?_, hkeyN ▸ hb⟩, fun h => (h ht).elim⟩
  exact readClosedBundle_writeBits ht0 hν hwidth ⟨Or.inr hlen, hkeyN ▸ hval⟩

private theorem closed_prefix_bound (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (strategy : MultiHopStrategy (fun ℓ => NandCircuit ℓ 1) ClosedKeys)
    (q : ℕ) (hbudget : MultiHopTrace.BoundedEvaluations (S.closedMultiHopRun lam strategy) q)
    (event : Set (ClosedKeys × MultiHopTrace))
    (hevent : ∀ keys, ValidClosedKeys S lam keys → ∀ trace,
      (keys, trace) ∈ event → trace ∈ BadTrace (S.ClosedGood lam keys.pk)) (fuel : ℕ) :
    Pr[ProbComp.eval (S.closedMultiHopRun lam strategy fuel), event] ≤
      ((q + 1 : ℕ) : ℝ) * closedError lam := by
  classical
  let value := fun {m : ℕ} (C : NandCircuit m 1) bits => NandCircuit.eval C bits 0
  let encrypt := fun (keys : ClosedKeys) b => DrawComp.run (S.closedEnc lam keys.pk b)
  let evaluate := fun (keys : ClosedKeys) C cs => DrawComp.run (S.closedEval lam keys.evk C cs)
  let keyLaw := ProbComp.eval (DrawComp.run (S.closedKeyGen lam))
  let init : MultiHopTrace := ⟨[], 0, false⟩
  let go := fun keys => runMultiHop.go value encrypt evaluate lam strategy keys fuel init
  let post := fun keys => (ProbComp.eval (go keys)).map (fun trace => (keys, trace))
  let ε := closedError lam
  have hε : 0 ≤ ε := Real.rpow_nonneg (by norm_num) _
  have hbudget' (keys : ClosedKeys) (hkey : keys ∈ keyLaw.support)
      (trace : MultiHopTrace) (htrace : trace ∈ (ProbComp.eval (go keys)).support) :
      trace.evaluations ≤ init.evaluations + q := by
    have hr : (keys, trace) ∈ (ProbComp.eval (S.closedMultiHopRun lam strategy fuel)).support := by
      simp only [LevelledSetup.closedMultiHopRun, runMultiHop, ProbComp.eval_bind,
        PMF.mem_support_bind_iff, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff]
      exact ⟨keys, hkey, trace, htrace, rfl⟩
    simpa only [init, Nat.zero_add] using hbudget fuel (keys, trace) hr
  have hrun : ProbComp.eval (S.closedMultiHopRun lam strategy fuel) = keyLaw.bind post := by
    simp only [LevelledSetup.closedMultiHopRun, runMultiHop, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  let pre : Set ClosedKeys := {keys | ValidClosedKeys S lam keys}
  rw [hrun]
  calc
    _ ≤ Pr[keyLaw, preᶜ] + (q : ℝ) * ε := by
      refine PMF.toOuterMeasure_bind_failure_toReal_le keyLaw post pre event (by positivity) ?_
      intro keys hkey hv
      have hsub (trace : MultiHopTrace) (he : (keys, trace) ∈ event) :
          trace ∈ BadTrace (S.ClosedGood lam keys.pk) := hevent keys hv trace he
      change ValidClosedKeys S lam keys at hv
      have hbranch : Pr[ProbComp.eval (go keys), BadTrace (S.ClosedGood lam keys.pk)] ≤
          (q : ℝ) * ε := by
        cases hv with
        | @ordinary p r d key hp hr hne hN hsrc hpub hk =>
          apply probability_bad_go value encrypt evaluate lam strategy _ _ hε
          · exact fun b c hc => closedEnc_good lem_samplers lem_paillier S lam ht hN b hc
          · exact fun _ C inputs bits hi => closedEval_bad_le S hgen lam ht key hk d hpub
              hsrc hN C inputs bits hi
          · simp [init, BadTrace]
          · exact hbudget' _ hkey
      simp only [post, PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono_on_support _ ?_).trans hbranch
      intro trace _ he
      exact hsub trace he
    _ ≤ ε + (q : ℝ) * ε := by
      exact add_le_add (closedKeyGen_invalid_probability lem_admissible lem_samplers
        lem_paillier S lam ht) le_rfl
    _ = ((q + 1 : ℕ) : ℝ) * closedError lam := by
      push_cast
      unfold ε
      ring

theorem lem_multihop : Statements.lem_multihop := by
  intro S hgen lam q ht strategy
  dsimp only
  intro _ hbudget
  constructor
  · apply ciSup_le
    intro fuel
    exact closed_prefix_bound S hgen lam ht strategy q hbudget _
      (fun _ _ _ he => he) fuel
  · rw [MultiHopTrace.errorProbability, NNReal.coe_iSup]
    apply ciSup_le
    intro fuel
    let event : Set (ClosedKeys × MultiHopTrace) :=
      {r | (r.2.outputs.any fun c => S.closedDec lam r.1.sk c.1 != c.2) = true}
    have hprob : ((show Cslib.Crypto.Experiment from do
        let (keys, trace) ← S.closedMultiHopRun lam strategy fuel
        pure (trace.outputs.any fun (c, bit) => S.closedDec lam keys.sk c != bit)).succProbability : ℝ) =
        Pr[ProbComp.eval (S.closedMultiHopRun lam strategy fuel), event] := by
      change (ProbComp.eval (do
        let (keys, trace) ← S.closedMultiHopRun lam strategy fuel
        pure (trace.outputs.any fun (c, bit) => S.closedDec lam keys.sk c != bit)) true).toReal = _
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      let test := fun r : ClosedKeys × MultiHopTrace =>
        r.2.outputs.any (fun c => S.closedDec lam r.1.sk c.1 != c.2)
      let law := ProbComp.eval (S.closedMultiHopRun lam strategy fuel)
      change (law.bind (PMF.pure ∘ test) true).toReal = _
      rw [PMF.bind_pure_comp, PMF.map_apply_eq_toOuterMeasure]
    rw [hprob]
    apply closed_prefix_bound S hgen lam ht strategy q hbudget event ?_ fuel
    intro keys hkeys trace htrace
    cases hkeys with
    | @ordinary p r d key hp hr hne hN hsrc hpub hk =>
      rcases List.any_eq_true.mp htrace with ⟨c, hc, hdec⟩
      refine ⟨c, hc, fun hg => ?_⟩
      have hdec' := closedDec_eq_of_good lem_paillier S lam ht hp hr hne hN hg
      simp [hdec'] at hdec

end LevelledHE

end
