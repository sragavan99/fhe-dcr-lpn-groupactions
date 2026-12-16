module

public import LevelledHE.Defs.FHE
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

/-! View the one-hop experiment as a finite adaptive trace with one evaluation request. -/

@[expose] public section

namespace LevelledHE.Lib.FHEHopAlt

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open scoped NNReal

private abbrev BooleanCircuit := Σ m, Circuit Boolean.signature m 1
private abbrev WordKeys := List Bool × List Bool
private abbrev WordStrategy := MultiHopStrategy (fun m => Circuit Boolean.signature m 1) WordKeys

/-- Encrypt the next designated input bit, then use all the resulting occurrences in order. -/
private def oneHopStrategy (C : ℕ → BooleanCircuit) (bits : ℕ → List Bool) : WordStrategy :=
  fun n _ history =>
    if h : history.length < (bits n).length then
      some (.encrypt (bits n)[history.length])
    else if h : history.length = (C n).1 then
      some (.evaluate (C n).2 (fun i => Fin.cast h.symm i))
    else none

private theorem oneHopStrategy_stop (C : ℕ → BooleanCircuit) (bits : ℕ → List Bool)
    {n : ℕ} (hbits : (bits n).length = (C n).1) (keys : WordKeys) {history : List (List Bool)}
    (h : (C n).1 < history.length) : oneHopStrategy C bits n keys history = none := by
  simp only [oneHopStrategy, hbits, not_lt_of_ge h.le, ne_of_gt h, dite_false]

private abbrev runFrom (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit) (bits : ℕ → List Bool)
    (n : ℕ) (keys : WordKeys) :=
  runMultiHop.go (fun C inputs => C.eval Boolean.interpretation inputs 0)
    (fun k => E.encrypt n k.1) (fun k => E.evaluate n k.1) n (oneHopStrategy C bits) keys

private theorem runFrom_stop (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit) (bits : ℕ → List Bool)
    {n : ℕ} (hbits : (bits n).length = (C n).1) (keys : WordKeys) (fuel : ℕ) (trace : MultiHopTrace)
    (h : (C n).1 < trace.outputs.length) :
    runFrom E C bits n keys fuel trace = pure { trace with stopped := true } := by
  have hstop := oneHopStrategy_stop C bits hbits keys (history := trace.outputs.map Prod.fst)
    (by simpa only [List.length_map] using h)
  cases fuel <;> simp only [runFrom, runMultiHop.go, hstop, Option.isNone_none]

private def taggedEncrypt (E : Homomorphic.Scheme) (n : ℕ) (keys : WordKeys) (b : Bool) :
    ProbComp (List Bool × Bool) := do
  let c ← E.encrypt n keys.1 b
  pure (c, b)

private theorem map_fst_taggedEncrypt (E : Homomorphic.Scheme) (n : ℕ) (keys : WordKeys)
    (bits : List Bool) :
    List.map Prod.fst <$> bits.mapM (taggedEncrypt E n keys) = E.encryptBits n keys.1 bits := by
  induction bits with
  | nil => simp only [List.mapM_nil, map_pure, List.map_nil, Homomorphic.Scheme.encryptBits]
  | cons b rest ih =>
    unfold Homomorphic.Scheme.encryptBits at ih ⊢
    simp only [List.mapM_cons, taggedEncrypt, map_bind, pure_bind, map_pure, List.map_cons, bind_assoc]
    rw [← ih]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- Expand the exact prefix that processes all remaining encryptions and its final evaluation. -/
private theorem runFrom_complete (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) {n : ℕ} (hbits : (bits n).length = (C n).1) (keys : WordKeys)
    (rest : List Bool) (outputs : List (List Bool × Bool))
    (hparts : outputs.map Prod.snd ++ rest = bits n) :
    runFrom E C bits n keys (rest.length + 1) ⟨outputs, 0, false⟩ = (do
      let fresh ← rest.mapM (taggedEncrypt E n keys)
      let all := outputs ++ fresh
      let c ← E.evaluate n keys.1 (C n) (all.map Prod.fst)
      pure ⟨all ++ [(c, (C n).2.eval Boolean.interpretation (BitString.ofList (C n).1 (bits n)) 0)],
        1, true⟩) := by
  induction rest generalizing outputs with
  | nil =>
    rw [List.append_nil] at hparts
    have hlen : outputs.length = (C n).1 := by
      simpa only [List.length_map, hbits] using congrArg List.length hparts
    have hhist : (outputs.map Prod.fst).length = (C n).1 := (List.length_map _).trans hlen
    have hreq : oneHopStrategy C bits n keys (outputs.map Prod.fst) =
        some (.evaluate (C n).2 (fun i => Fin.cast hhist.symm i)) := by
      simp only [oneHopStrategy, hhist, hbits, Nat.lt_irrefl, dite_false, dite_true]
    have hindex (i : Fin (C n).1) : (Fin.cast hhist.symm i).val < outputs.length := by
      simpa only [Fin.val_cast, hlen] using i.isLt
    have hwords : (List.ofFn fun i => outputs[(Fin.cast hhist.symm i).val]'(hindex i) |>.1) =
        outputs.map Prod.fst := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map, hlen]
      · intros
        simp only [List.getElem_ofFn, Fin.val_cast, List.getElem_map]
    have hvalues : (fun i => outputs[(Fin.cast hhist.symm i).val]'(hindex i) |>.2) =
        BitString.ofList (C n).1 (bits n) := by
      funext i
      have hvalid : i.val < (outputs.map Prod.snd).length := by
        simpa only [List.length_map, hlen] using i.isLt
      simp only [Fin.val_cast, BitString.ofList, ← hparts, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hvalid, Option.getD_some, List.getElem_map]
    have hstop (c : List Bool) (b : Bool) :
        oneHopStrategy C bits n keys ((outputs ++ [(c, b)]).map Prod.fst) = none :=
      oneHopStrategy_stop C bits hbits keys (by simp [hlen])
    simp only [runFrom, List.length_nil, Nat.zero_add, runMultiHop.go, hreq, List.mapM_nil,
      pure_bind, List.append_nil, hwords, hvalues, hstop, Option.isNone_none, Sigma.eta]
  | cons b rest ih =>
    have hlen : outputs.length + (b :: rest).length = (bits n).length := by
      simpa only [List.length_map, List.length_append] using congrArg List.length hparts
    have hlt : outputs.length < (bits n).length := by simp only [List.length_cons] at hlen; omega
    have hbit : (bits n)[outputs.length] = b := by
      calc
        (bits n)[outputs.length] = (bits n).getD outputs.length false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        _ = b := by
          rw [← hparts, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
            List.length_map, Nat.sub_self]
          rfl
    have hreq : oneHopStrategy C bits n keys (outputs.map Prod.fst) = some (.encrypt b) := by
      simp only [oneHopStrategy, List.length_map, dite_eq_left hlt, hbit]
    unfold runFrom
    rw [runMultiHop.go]
    simp only [hreq, List.mapM_cons, taggedEncrypt, bind_assoc, pure_bind]
    congr 1
    funext c
    have hparts' : (outputs ++ [(c, b)]).map Prod.snd ++ rest = bits n := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append] using hparts
    simpa only [runFrom, List.length_cons, List.append_assoc, List.singleton_append] using ih _ hparts'


private theorem runFrom_budget (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) {n : ℕ} (hbits : (bits n).length = (C n).1) (keys : WordKeys)
    (fuel : ℕ) (trace result : MultiHopTrace)
    (hr : result ∈ (ProbComp.eval (runFrom E C bits n keys fuel trace)).support) :
    result.evaluations ≤ trace.evaluations + (if trace.outputs.length ≤ (C n).1 then 1 else 0) := by
  induction fuel generalizing trace result with
  | zero =>
    simp only [runFrom, runMultiHop.go, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst result
    exact Nat.le_add_right _ _
  | succ fuel ih =>
    by_cases hstop : (C n).1 < trace.outputs.length
    · rw [runFrom_stop E C bits hbits keys _ trace hstop] at hr
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      subst result
      exact Nat.le_add_right _ _
    · rw [ite_eq_left (Nat.le_of_not_gt hstop)]
      unfold runFrom at hr
      rw [runMultiHop.go] at hr
      by_cases henc : trace.outputs.length < (bits n).length
      · have hp : oneHopStrategy C bits n keys (trace.outputs.map Prod.fst) =
            some (.encrypt (bits n)[trace.outputs.length]) := by
          simp only [oneHopStrategy, List.length_map, dite_eq_left henc]
        simp only [hp, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
        obtain ⟨c, _, hc⟩ := hr
        have hi := ih _ _ hc
        exact hi.trans (Nat.add_le_add_left (by split <;> decide) _)
      · have hh : (trace.outputs.map Prod.fst).length = (C n).1 := by
          simp only [List.length_map]
          omega
        have hp : oneHopStrategy C bits n keys (trace.outputs.map Prod.fst) =
            some (.evaluate (C n).2 (fun i => Fin.cast hh.symm i)) := by
          simp only [oneHopStrategy, hh, hbits, Nat.lt_irrefl, dite_false, dite_true]
        simp only [hp, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
        obtain ⟨c, _, hc⟩ := hr
        have hi := ih _ _ hc
        have hlen : ¬trace.outputs.length + 1 ≤ (C n).1 := by
          simp only [List.length_map] at hh
          omega
        simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
          ite_eq_right hlen, Nat.add_zero] using hi

private theorem oneHop_budget (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) (n : ℕ) (hbits : (bits n).length = (C n).1) :
    MultiHopTrace.BoundedEvaluations (fheMultiHopRun E n (oneHopStrategy C bits)) 1 := by
  intro fuel result hr
  simp only [fheMultiHopRun, runMultiHop, ProbComp.eval_bind, PMF.mem_support_bind_iff,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
  obtain ⟨keys, _, trace, htrace, rfl⟩ := hr
  simpa only [List.length_nil, Nat.zero_le, ite_true, Nat.zero_add] using
    runFrom_budget E C bits hbits keys fuel ⟨[], 0, false⟩ trace htrace

private theorem fheMultiHopRun_complete (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) (n : ℕ) (hbits : (bits n).length = (C n).1) :
    fheMultiHopRun E n (oneHopStrategy C bits) ((bits n).length + 1) = (do
      let keys ← E.keyGen n
      let inputs ← (bits n).mapM (taggedEncrypt E n keys)
      let c ← E.evaluate n keys.1 (C n) (inputs.map Prod.fst)
      pure (keys, ⟨inputs ++ [(c, (C n).2.eval Boolean.interpretation
        (BitString.ofList (C n).1 (bits n)) 0)], 1, true⟩)) := by
  unfold fheMultiHopRun runMultiHop
  congr 1
  funext keys
  change (runFrom E C bits n keys ((bits n).length + 1) ⟨[], 0, false⟩ >>= fun trace => pure (keys, trace)) = _
  rw [runFrom_complete E C bits hbits keys (bits n) [] (by rfl)]
  simp only [List.nil_append, bind_assoc, pure_bind]

private theorem oneHop_stops (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) (n : ℕ) (hbits : (bits n).length = (C n).1) :
    MultiHopTrace.Stops (fheMultiHopRun E n (oneHopStrategy C bits)) := by
  let probability (fuel : ℕ) : ℝ≥0 := (show Experiment from do
    pure (← fheMultiHopRun E n (oneHopStrategy C bits) fuel).2.stopped).succProbability
  have hle (fuel : ℕ) : probability fuel ≤ 1 := Game.succProbability_le_one _
  have hb : BddAbove (Set.range probability) := ⟨1, Set.forall_mem_range.mpr hle⟩
  have hfull : probability ((bits n).length + 1) = 1 := by
    simp only [probability, Experiment.succProbability, fheMultiHopRun_complete E C bits n hbits,
      ProbComp.eval_bind, ProbComp.eval_pure]
    simp [Game.succProbability]
  change (⨆ fuel, probability fuel) = 1
  exact le_antisymm (ciSup_le hle) (hfull ▸ le_ciSup hb ((bits n).length + 1))

private theorem oneHop_error_le (E : Homomorphic.Scheme) (C : ℕ → BooleanCircuit)
    (bits : ℕ → List Bool) (n : ℕ) (hbits : (bits n).length = (C n).1) :
    (correctnessError E n (C n) (bits n)).succProbability ≤
      MultiHopTrace.errorProbability (fheMultiHopRun E n (oneHopStrategy C bits))
        (fun keys => E.decrypt n keys.2) := by
  let probability (fuel : ℕ) : ℝ≥0 := (show Experiment from do
    let (keys, trace) ← fheMultiHopRun E n (oneHopStrategy C bits) fuel
    pure (trace.outputs.any fun (c, bit) => E.decrypt n keys.2 c != bit)).succProbability
  have hb : BddAbove (Set.range probability) :=
    ⟨1, Set.forall_mem_range.mpr fun _ => Game.succProbability_le_one _⟩
  change _ ≤ ⨆ fuel, probability fuel
  refine le_trans ?_ (le_ciSup hb ((bits n).length + 1))
  simp only [probability, correctnessError, ← map_fst_taggedEncrypt E n,
    bind_map_left, fheMultiHopRun_complete E C bits n hbits, Experiment.succProbability,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  apply Game.succProbability_bind_mono_on_support
  intro keys _
  apply Game.succProbability_bind_mono_on_support
  intro inputs _
  apply Game.succProbability_bind_mono_on_support
  intro c _
  apply Game.le_succProbability_iff_le_apply_true.mpr
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  cases E.decrypt n keys.2 c != (C n).2.eval Boolean.interpretation
    (BitString.ofList (C n).1 (bits n)) 0 <;> simp

/-- A single evaluation after all fresh encryptions is a terminating adaptive strategy with
one evaluation request, for any input arity. -/
theorem correct_of_multiHopCorrect (E : Homomorphic.Scheme) (hm : MultiHopCorrect E) :
    ∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
      PolynomiallyBounded (fun n => (C n).2.size) → (∀ n, (bits n).length = (C n).1) →
      Negligible fun n => (correctnessError E n (C n) (bits n)).succProbability := by
  intro C bits _ hbits
  have h := hm (oneHopStrategy C bits) (fun _ => 1) (PolynomiallyBounded.const 1)
    (fun n => oneHop_stops E C bits n (hbits n))
    (fun n => oneHop_budget E C bits n (hbits n))
  exact negligible_of_eventually_le h
    (Filter.Eventually.of_forall fun n => oneHop_error_le E C bits n (hbits n))

end LevelledHE.Lib.FHEHopAlt

end
