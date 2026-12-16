module

public import LevelledHE.Defs.G.ClosedCorrectness
public import LevelledHE.Lib.GClosed.Keys
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.EventBind

/-! Finite-prefix laws for the adaptive experiment with full measurement records. -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Probability
open P2 (BooleanCircuit QuantumMultiHopTrace)
open scoped ENNReal NNReal

section Run

variable {Keys : Type} (encrypt : Keys → Bool → PMF (List Bool))
variable (evaluate : Keys → BooleanCircuit → List (List Bool) → PMF (List Bool × List Bool))
variable (lam : ℕ) (pp : List Bool) (strategy : P2.QuantumMultiHopStrategy Keys)

/-- The stopped flag is recomputed when the finite prefix is returned. -/
theorem runQuantumMultiHop_go_stopped_irrel (keys : Keys) (fuel : ℕ)
    (trace : QuantumMultiHopTrace) (flag : Bool) :
    P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel {trace with stopped := flag} = P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace := by
  induction fuel generalizing trace with
  | zero => rfl
  | succ fuel ih =>
    cases hs : strategy pp lam keys (trace.outputs.map Prod.fst) with
    | none => simp only [P2.runQuantumMultiHop.go, hs]
    | some req =>
      cases req with
      | encrypt bit =>
        simp only [P2.runQuantumMultiHop.go, hs]
        congr 1
        funext ciphertext
        exact ih {trace with outputs := trace.outputs ++ [((ciphertext, none), bit)]}
      | evaluate circuit operands =>
        simp only [P2.runQuantumMultiHop.go, hs]
        congr 1
        funext output
        exact ih ⟨trace.outputs ++ [((output.2, some output.1), _)],
          trace.evaluations + 1, trace.stopped⟩

private theorem runQuantumMultiHop_go_none (keys : Keys) (fuel : ℕ) (trace : QuantumMultiHopTrace)
    (h : strategy pp lam keys (trace.outputs.map Prod.fst) = none) :
    P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace = PMF.pure {trace with stopped := true} := by
  cases fuel <;> simp only [P2.runQuantumMultiHop.go, h, Option.isNone_none]

/-- Splitting a run at a finite prefix threads the visible history and the scoring bits. -/
theorem runQuantumMultiHop_go_add (keys : Keys) (fuel extra : ℕ) (trace : QuantumMultiHopTrace) :
    P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys (fuel + extra) trace = (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace).bind (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys extra) := by
  induction fuel generalizing trace with
  | zero =>
    simp only [Nat.zero_add, P2.runQuantumMultiHop.go, PMF.pure_bind]
    exact (runQuantumMultiHop_go_stopped_irrel encrypt evaluate lam pp strategy keys extra trace _).symm
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hs : strategy pp lam keys (trace.outputs.map Prod.fst) with
    | none =>
      rw [runQuantumMultiHop_go_none encrypt evaluate lam pp strategy keys (fuel + extra + 1) trace hs,
        runQuantumMultiHop_go_none encrypt evaluate lam pp strategy keys (fuel + 1) trace hs,
        PMF.pure_bind, runQuantumMultiHop_go_stopped_irrel encrypt evaluate lam pp strategy keys extra trace true,
        runQuantumMultiHop_go_none encrypt evaluate lam pp strategy keys extra trace hs]
    | some req =>
      cases req <;> simp only [P2.runQuantumMultiHop.go, hs, PMF.bind_bind, ih]

/-- Extending a prefix can only increase its evaluation count. -/
theorem evaluations_le_of_mem_go (keys : Keys) (fuel : ℕ) (trace : QuantumMultiHopTrace)
    {r : QuantumMultiHopTrace} (hr : r ∈ (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace).support) :
    trace.evaluations ≤ r.evaluations := by
  induction fuel generalizing trace with
  | zero =>
    simp only [P2.runQuantumMultiHop.go, PMF.mem_support_pure_iff] at hr
    subst r
    exact le_rfl
  | succ fuel ih =>
    cases hs : strategy pp lam keys (trace.outputs.map Prod.fst) with
    | none =>
      simp only [P2.runQuantumMultiHop.go, hs, PMF.mem_support_pure_iff] at hr
      subst r
      exact le_rfl
    | some request =>
      cases request with
      | encrypt bit =>
        simp only [P2.runQuantumMultiHop.go, hs, PMF.mem_support_bind_iff] at hr
        obtain ⟨c, _, hr⟩ := hr
        exact ih {trace with outputs := trace.outputs ++ [((c, none), bit)]} hr
      | evaluate circuit operands =>
        simp only [P2.runQuantumMultiHop.go, hs, PMF.mem_support_bind_iff] at hr
        obtain ⟨⟨record, output⟩, _, hr⟩ := hr
        exact (Nat.le_succ _).trans (ih ⟨trace.outputs ++ [((output, some record), _)],
          trace.evaluations + 1, trace.stopped⟩ hr)

end Run

section Map

variable {Witness Keys : Type} (publish : Witness → Keys)
variable (encrypt : Keys → Bool → PMF (List Bool))
variable (evaluate : Keys → BooleanCircuit → List (List Bool) → PMF (List Bool × List Bool))
variable (lam : ℕ) (pp : List Bool) (strategy : P2.QuantumMultiHopStrategy Keys)

private theorem runQuantumMultiHop_go_mapKey (witness : Witness) (fuel : ℕ)
    (trace : QuantumMultiHopTrace) :
    P2.runQuantumMultiHop.go (fun key => encrypt (publish key)) (fun key => evaluate (publish key))
      lam pp (fun pp lam key history => strategy pp lam (publish key) history) witness fuel trace =
    P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy (publish witness) fuel trace := by
  induction fuel generalizing trace with
  | zero => rfl
  | succ fuel ih =>
    cases hs : strategy pp lam (publish witness) (trace.outputs.map Prod.fst) with
    | none => simp only [P2.runQuantumMultiHop.go, hs]
    | some req => cases req <;> simp only [P2.runQuantumMultiHop.go, hs, ih]

/-- A retained key-generation witness can be erased after running the strategy. -/
theorem runQuantumMultiHop_mapKey (keyGen : PMF Witness) (fuel : ℕ) :
    (P2.runQuantumMultiHop keyGen (fun key => encrypt (publish key)) (fun key => evaluate (publish key))
      lam pp (fun pp lam key history => strategy pp lam (publish key) history) fuel).map
        (fun result => (publish result.1, result.2)) =
    P2.runQuantumMultiHop (keyGen.map publish) encrypt evaluate lam pp strategy fuel := by
  rw [P2.runQuantumMultiHop, PMF.map_bind, P2.runQuantumMultiHop, PMF.bind_map]
  congr 1
  funext witness
  simp only [PMF.map_comp, Function.comp_def, runQuantumMultiHop_go_mapKey]

end Map

/-- The witness-retaining closed experiment projects to the public experiment at every fuel. -/
theorem closedMultiHop_project (F : ActionFamily) (p : Params) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys) (fuel : ℕ) :
    (closedMultiHopRun F p schedule strategy fuel).map
        (fun result => (closedKeyWords result.1, result.2)) =
      quantumMultiHopRunWithSchedule (closedScheme F) p.lam schedule strategy fuel := by
  have hp : G.params p.lam = p := by cases p; rfl
  unfold closedMultiHopRun quantumMultiHopRunWithSchedule
  have hk : (closedScheme F).keyLaw p.lam () =
      (ProbComp.eval (closedKeyGenWitness F p)).map closedKeyWords := by
    change ProbComp.eval (closedKeyGen F (G.params p.lam)) = _
    rw [hp, closedKeyGen, ProbComp.eval_map]
  rw [hk]
  exact runQuantumMultiHop_mapKey closedKeyWords
    (fun keys bit => ProbComp.eval ((closedScheme F).encrypt p.lam keys.publicKey bit))
    (fun keys C operands => (closedScheme F).runEvalWithSchedule p.lam schedule keys.evalKey C operands)
    p.lam [] (fun _ => strategy) _ fuel

section FirstFailure

variable {Keys : Type} (encrypt : Keys → Bool → PMF (List Bool))
variable (evaluate : Keys → BooleanCircuit → List (List Bool) → PMF (List Bool × List Bool))
variable (lam : ℕ) (pp : List Bool) (strategy : P2.QuantumMultiHopStrategy Keys) (keys : Keys)

/-- A state is reachable if some finite prefix has its outputs and evaluation count.
The stopping flag is recomputed when a prefix is returned. -/
def Reachable (initial trace : QuantumMultiHopTrace) : Prop :=
  ∃ fuel stopped, {trace with stopped := stopped} ∈
    (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel initial).support

theorem reachable_initial (initial : QuantumMultiHopTrace) :
    Reachable encrypt evaluate lam pp strategy keys initial initial := by
  refine ⟨0, (strategy pp lam keys (initial.outputs.map Prod.fst)).isNone, ?_⟩
  simp only [P2.runQuantumMultiHop.go, PMF.mem_support_pure_iff]

private theorem reachable_step {initial trace next : QuantumMultiHopTrace} {flag : Bool}
    (hr : Reachable encrypt evaluate lam pp strategy keys initial trace)
    (hstep : {next with stopped := flag} ∈
      (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys 1 trace).support) :
    Reachable encrypt evaluate lam pp strategy keys initial next := by
  obtain ⟨fuel, stopped, htrace⟩ := hr
  refine ⟨fuel + 1, flag, ?_⟩
  rw [runQuantumMultiHop_go_add, PMF.mem_support_bind_iff]
  exact ⟨{trace with stopped := stopped}, htrace, by rwa [runQuantumMultiHop_go_stopped_irrel]⟩

/-- A bad prefix contains an occurrence that fails its fixed-key goodness predicate. -/
def badTrace (good : List Bool → Bool → Prop) : Set QuantumMultiHopTrace :=
  {trace | ∃ output ∈ trace.outputs, ¬ good output.1.1 output.2}

private theorem append_good_notMem (good : List Bool → Bool → Prop) {trace : QuantumMultiHopTrace}
    (htrace : trace ∉ badTrace good) {entry : P2.QuantumMultiHopEntry} {bit : Bool} {count : ℕ}
    (hentry : good entry.1 bit) :
    {trace with outputs := trace.outputs ++ [(entry, bit)], evaluations := count} ∉ badTrace good := by
  rintro ⟨output, hm, hb⟩
  rcases List.mem_append.mp hm with hp | hp
  · exact htrace ⟨output, hp, hb⟩
  · rw [List.mem_singleton] at hp
    subst output
    exact hb hentry

/-- Operands refer to occurrences rather than ciphertext values, retaining each scoring bit. -/
def hopOperand (trace : QuantumMultiHopTrace) (i : Fin (trace.outputs.map Prod.fst).length) :
    P2.QuantumMultiHopEntry × Bool :=
  trace.outputs[i.val]'(by simpa using i.isLt)

/-- Charge only the first bad output, once per evaluation, using the conditional
full-record law on each supported prefix. -/
theorem probability_bad_go (good : List Bool → Bool → Prop) (error : ℝ≥0)
    (initial : QuantumMultiHopTrace)
    (hEnc : ∀ bit c, c ∈ (encrypt keys bit).support → good c bit)
    (hEval : ∀ trace, Reachable encrypt evaluate lam pp strategy keys initial trace →
      ∀ {arity : ℕ} (C : Cslib.Circuits.Circuit nandSignature arity 1)
        (operands : Fin arity → Fin (trace.outputs.map Prod.fst).length),
        strategy pp lam keys (trace.outputs.map Prod.fst) = some (.evaluate C operands) →
        (∀ i, good (hopOperand trace (operands i)).1.1 (hopOperand trace (operands i)).2) →
        let circuit : BooleanCircuit := ⟨arity, C⟩
        let ciphertexts := List.ofFn fun i => (hopOperand trace (operands i)).1.1
        let bit := circuit.eval fun i => (hopOperand trace (operands i)).2
        (evaluate keys circuit ciphertexts).toOuterMeasure {out | ¬ good out.2 bit} ≤
          (error : ℝ≥0∞))
    (fuel : ℕ) (trace : QuantumMultiHopTrace) (budget : ℕ)
    (hreach : Reachable encrypt evaluate lam pp strategy keys initial trace)
    (hgood : trace ∉ badTrace good)
    (hbudget : ∀ r ∈ (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace).support,
      r.evaluations ≤ trace.evaluations + budget) :
    (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys fuel trace).toOuterMeasure
      (badTrace good) ≤ (budget : ℝ≥0∞) * (error : ℝ≥0∞) := by
  classical
  induction fuel generalizing trace budget with
  | zero =>
    have hgood' : {trace with stopped := (strategy pp lam keys (trace.outputs.map Prod.fst)).isNone} ∉
        badTrace good := hgood
    simp only [P2.runQuantumMultiHop.go, PMF.toOuterMeasure_pure_apply,
      ite_eq_right hgood', zero_le]
  | succ fuel ih =>
    cases hs : strategy pp lam keys (trace.outputs.map Prod.fst) with
    | none =>
      have hgood' : {trace with stopped := true} ∉ badTrace good := hgood
      simp only [P2.runQuantumMultiHop.go, hs, PMF.toOuterMeasure_pure_apply,
        ite_eq_right hgood', zero_le]
    | some request =>
      cases request with
      | encrypt bit =>
        simp only [P2.runQuantumMultiHop.go, hs] at hbudget ⊢
        refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _ Set.univ _
          ((budget : ℝ≥0∞) * (error : ℝ≥0∞)) ?_).trans ?_
        · intro ciphertext hc _
          let next : QuantumMultiHopTrace :=
            {trace with outputs := trace.outputs ++ [((ciphertext, none), bit)]}
          let flag := (strategy pp lam keys (next.outputs.map Prod.fst)).isNone
          have hstep : {next with stopped := flag} ∈
              (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys 1 trace).support := by
            simp only [P2.runQuantumMultiHop.go, hs, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
            exact ⟨ciphertext, hc, rfl⟩
          apply ih next budget (reachable_step encrypt evaluate lam pp strategy keys hreach hstep)
            (append_good_notMem good hgood (hEnc bit ciphertext hc))
          intro r hr
          exact hbudget r ((PMF.mem_support_bind_iff _ _ _).2 ⟨ciphertext, hc, hr⟩)
        · simp
      | @evaluate arity circuit operands =>
        simp only [P2.runQuantumMultiHop.go, hs] at hbudget ⊢
        let operand (i : Fin arity) := hopOperand trace (operands i)
        let C : BooleanCircuit := ⟨arity, circuit⟩
        let law := evaluate keys C (List.ofFn fun i => (operand i).1.1)
        let bit := C.eval (fun i => (operand i).2)
        let next (out : List Bool × List Bool) : QuantumMultiHopTrace :=
          ⟨trace.outputs ++ [((out.2, some out.1), bit)], trace.evaluations + 1, trace.stopped⟩
        let kernel := fun out => P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy
          keys fuel (next out)
        change ∀ r ∈ (law.bind kernel).support, r.evaluations ≤ trace.evaluations + budget at hbudget
        change (law.bind kernel).toOuterMeasure (badTrace good) ≤ _
        have hpos : 1 ≤ budget := by
          obtain ⟨out, hout⟩ := law.support_nonempty
          obtain ⟨r, hr⟩ := (kernel out).support_nonempty
          have hle := evaluations_le_of_mem_go encrypt evaluate lam pp strategy keys fuel (next out) hr
          have hbound := hbudget r ((PMF.mem_support_bind_iff _ _ _).2 ⟨out, hout, hr⟩)
          change trace.evaluations + 1 ≤ r.evaluations at hle
          omega
        have hbad : law.toOuterMeasure {out | ¬ good out.2 bit} ≤ (error : ℝ≥0∞) := by
          apply hEval trace hreach circuit operands hs
          intro i
          by_contra hb
          exact hgood ⟨operand i, List.getElem_mem _, hb⟩
        let safe : Set (List Bool × List Bool) := {out | good out.2 bit}
        refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le law kernel safe
          (badTrace good) ((↑(budget - 1) : ℝ≥0∞) * (error : ℝ≥0∞)) ?_).trans ?_
        · intro out hout hsout
          let flag := (strategy pp lam keys ((next out).outputs.map Prod.fst)).isNone
          have hstep : {next out with stopped := flag} ∈
              (P2.runQuantumMultiHop.go encrypt evaluate lam pp strategy keys 1 trace).support := by
            simp only [P2.runQuantumMultiHop.go, hs, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
            exact ⟨out, hout, rfl⟩
          apply ih (next out) (budget - 1)
            (reachable_step encrypt evaluate lam pp strategy keys hreach hstep)
          · exact append_good_notMem good hgood hsout
          · intro r hr
            have h := hbudget r ((PMF.mem_support_bind_iff _ _ _).2 ⟨out, hout, hr⟩)
            change r.evaluations ≤ trace.evaluations + 1 + (budget - 1)
            omega
        · calc
            _ ≤ (error : ℝ≥0∞) + (↑(budget - 1) : ℝ≥0∞) * (error : ℝ≥0∞) :=
              add_le_add hbad le_rfl
            _ = (budget : ℝ≥0∞) * (error : ℝ≥0∞) := by
              have hb : 1 + (budget - 1) = budget := by omega
              conv_rhs => rw [← hb, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end FirstFailure

/-- On supported witness histories, the schedule constraint from the public experiment
applies to the current request. -/
theorem closedMultiHop_requestHasError (F : ActionFamily) (p : Params) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys)
    (h : quantumMultiHopScheduleHasError (closedScheme F) p.lam schedule strategy)
    (fuel : ℕ) {key : Option (ClosedKey p)} {trace : QuantumMultiHopTrace}
    (hs : (key, trace) ∈ (closedMultiHopRun F p schedule strategy fuel).support)
    {arity : ℕ} (circuit : Cslib.Circuits.Circuit nandSignature arity 1)
    (operands : Fin arity → Fin (trace.outputs.map Prod.fst).length)
    (hreq : strategy p.lam (closedKeyWords key) (trace.outputs.map Prod.fst) =
      some (.evaluate circuit operands)) :
    (closedEval F p (closedKeyWords key).evalKey (some ⟨arity, circuit⟩)
      (List.ofFn fun i => (hopOperand trace (operands i)).1.1)).ScheduleHasError schedule := by
  have hs' : (closedKeyWords key, trace) ∈
      (quantumMultiHopRunWithSchedule (closedScheme F) p.lam schedule strategy fuel).support := by
    rw [← closedMultiHop_project F p schedule strategy fuel, PMF.mem_support_map_iff]
    exact ⟨(key, trace), hs, rfl⟩
  have hreq' := h fuel _ hs'
  dsimp only at hreq'
  rw [hreq] at hreq'
  have hp : G.params p.lam = p := by cases p; rfl
  change (closedEval F (G.params p.lam) (closedKeyWords key).evalKey (some ⟨arity, circuit⟩)
    (List.ofFn fun i => ((trace.outputs.map Prod.fst).get (operands i)).1)).ScheduleHasError schedule at hreq'
  rw [hp] at hreq'
  simpa only [hopOperand, List.get_eq_getElem, List.getElem_map] using hreq'

theorem closedMultiHop_decrypt_good {F : ActionFamily} {p : Params}
    {result : Option (ClosedKey p) × QuantumMultiHopTrace}
    (h : ¬ closedMultiHopBad F result) :
    ∀ output ∈ result.2.outputs,
      (closedScheme F).decrypt p.lam (closedKeyWords result.1).secretKey output.1.1 = output.2 := by
  classical
  rcases result with ⟨result, trace⟩
  cases result with
  | none => exact (h trivial).elim
  | some key =>
    have good : ∃ D, key.GoodFor F D ∧
        ∀ output ∈ trace.outputs, key.GoodCiphertext D output.1.1 output.2 := by
      simpa [closedMultiHopBad] using h
    obtain ⟨D, hkey, hgood⟩ := good
    intro output hout
    have hp : G.params p.lam = p := by cases p; rfl
    change closedDec F (G.params p.lam) _ _ = _
    rw [hp]
    exact closedDec_good hkey (hgood output hout)

/-- At every finite prefix, condition on the sampled key, then charge only the first bad
ciphertext to an evaluation request. The same bound therefore holds at the supremum. -/
theorem closedMultiHop_bad_le (F : ActionFamily) (p : Params) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys) (budget : ℕ)
    (hkey : P2.closedEventProbability (ProbComp.eval (closedKeyGenWitness F p)) (fun
      | none => True
      | some key => ¬ key.Good F) ≤ closedKeyError F p)
    (hEval : ∀ (D : GroupAction p.b) (C : BooleanCircuit) (s : ClosedEvalSetting F p D C),
      let proc := closedEval F p (closedKeyWords (some s.key)).evalKey
        (some C) (List.ofFn s.ciphertexts)
      proc.ScheduleHasError schedule →
      P2.closedEventProbability (proc.runRecorded schedule)
        (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ closedEvaluationError p)
    (hschedule : quantumMultiHopScheduleHasError (closedScheme F) p.lam schedule strategy)
    (hbudget : P2.QuantumMultiHopTrace.BoundedEvaluations
      (quantumMultiHopRunWithSchedule (closedScheme F) p.lam schedule strategy) budget) :
    closedMultiHopBadProbability F p schedule strategy ≤
      closedKeyError F p + budget * closedEvaluationError p := by
  classical
  unfold closedMultiHopBadProbability
  refine ciSup_le fun fuel => ?_
  rw [closedEventProbability_eq, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_natCast]
  let encrypt := fun (key : Option (ClosedKey p)) bit =>
    ProbComp.eval ((closedScheme F).encrypt p.lam (closedKeyWords key).publicKey bit)
  let evaluate := fun (key : Option (ClosedKey p)) C operands =>
    (closedScheme F).runEvalWithSchedule p.lam schedule (closedKeyWords key).evalKey C operands
  let choose : P2.QuantumMultiHopStrategy (Option (ClosedKey p)) :=
    fun _ lam key history => strategy lam (closedKeyWords key) history
  let initial : QuantumMultiHopTrace := ⟨[], 0, false⟩
  let keyLaw := ProbComp.eval (closedKeyGenWitness F p)
  let goodKey : Set (Option (ClosedKey p)) := {out | match out with
    | none => False
    | some key => key.Good F}
  let bad : Set (Option (ClosedKey p) × QuantumMultiHopTrace) := {r | closedMultiHopBad F r}
  let run := P2.runQuantumMultiHop.go encrypt evaluate p.lam [] choose
  change (keyLaw.bind fun key => (run key fuel initial).map fun trace => (key, trace)).toOuterMeasure
    bad ≤ _
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le keyLaw _ goodKey bad
    ((budget : ℝ≥0∞) * (closedEvaluationError p : ℝ≥0∞)) ?_).trans ?_
  · intro key hk hgood
    cases key with
    | none => exact hgood.elim
    | some key =>
      obtain ⟨D, hD⟩ := hgood
      rw [PMF.toOuterMeasure_map_apply]
      let good := key.GoodCiphertext D
      have hbad : (fun trace : QuantumMultiHopTrace => (some key, trace)) ⁻¹' bad ⊆ badTrace good := by
        intro trace hb
        by_contra ht
        apply hb
        exact ⟨D, hD, fun output hout => not_not.mp fun h => ht ⟨output, hout, h⟩⟩
      refine ((run (some key) fuel initial).toOuterMeasure.mono hbad).trans ?_
      refine probability_bad_go encrypt evaluate p.lam [] choose (some key) good
        (closedEvaluationError p) initial ?_ ?_ fuel initial budget
          (reachable_initial encrypt evaluate p.lam [] choose (some key) initial)
          (by simp [badTrace, initial]) ?_
      · intro bit ct hct
        have hp : G.params p.lam = p := by cases p; rfl
        change ct ∈ (ProbComp.eval (closedEnc F (G.params p.lam)
          (closedKeyWords (some key)).publicKey bit)).support at hct
        rw [hp] at hct
        exact closedEnc_good hD bit ct hct
      · intro trace hreach arity circuit operands hreq hinputs
        obtain ⟨pastFuel, stopped, htrace⟩ := hreach
        have hin : (some key, {trace with stopped := stopped}) ∈
            (closedMultiHopRun F p schedule strategy pastFuel).support := by
          change (some key, {trace with stopped := stopped}) ∈
            (keyLaw.bind fun key => (run key pastFuel initial).map fun trace => (key, trace)).support
          exact (PMF.mem_support_bind_iff _ _ _).2 ⟨some key, hk,
            (PMF.mem_support_map_iff _ _ _).2 ⟨_, htrace, rfl⟩⟩
        let C : BooleanCircuit := ⟨arity, circuit⟩
        let setting : ClosedEvalSetting F p D C :=
          ⟨key, hD, (fun i => (hopOperand trace (operands i)).2),
            (fun i => (hopOperand trace (operands i)).1.1), hinputs⟩
        have herr := closedMultiHop_requestHasError F p schedule strategy hschedule pastFuel hin
          circuit operands hreq
        have h := hEval D C setting herr
        rw [closedEventProbability_eq, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h
        have hp : G.params p.lam = p := by cases p; rfl
        dsimp only [evaluate, QuantumScheme.runEvalWithSchedule, closedScheme]
        rwa [hp]
      · intro r hr
        have hin : (some key, r) ∈ (closedMultiHopRun F p schedule strategy fuel).support := by
          change (some key, r) ∈
            (keyLaw.bind fun key => (run key fuel initial).map fun trace => (key, trace)).support
          exact (PMF.mem_support_bind_iff _ _ _).2 ⟨some key, hk,
            (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
        have him : (closedKeyWords (some key), r) ∈
            (quantumMultiHopRunWithSchedule (closedScheme F) p.lam schedule strategy fuel).support := by
          rw [← closedMultiHop_project, PMF.mem_support_map_iff]
          exact ⟨(some key, r), hin, rfl⟩
        simpa only [initial, zero_add] using hbudget fuel _ him
  · rw [closedEventProbability_eq, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hkey
    have hs : goodKeyᶜ = {out | match out with
        | none => True
        | some key => ¬ key.Good F} := by
      ext out
      cases out <;> simp [goodKey]
    rw [hs]
    exact add_le_add hkey le_rfl

end LevelledHE.Lib.GClosed
end
