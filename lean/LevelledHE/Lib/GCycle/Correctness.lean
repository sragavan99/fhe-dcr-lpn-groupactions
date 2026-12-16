module

public import LevelledHE.Statements.lem_g_closed_good
public import LevelledHE.Statements.lem_g_closed_correct
public import LevelledHE.Statements.lem_g_multihop
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.Params.Growth
public import CslibFrontier.Crypto.Game.Linear
public import CslibFrontier.Crypto.Game.CloseTo
public import LevelledHE.Sanity.Chain
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Languages.Probabilistic.Traverse

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Crypto Cslib.Probability Filter
open scoped NNReal ENNReal

private theorem badEvent_mono_on_support {X : Type} {law : PMF X} {wrong : X → Bool}
    {bad : X → Prop} (h : ∀ x ∈ law.support, wrong x = true → bad x) :
    Game.succProbability (law.map wrong) ≤ P2.closedEventProbability law bad := by
  classical
  unfold P2.closedEventProbability
  simp only [← PMF.bind_pure_comp]
  refine Game.succProbability_bind_mono_on_support law (fun x hx => ?_)
  have hx' : wrong x = true → decide (bad x) = true := fun hb => decide_eq_true (h x hx hb)
  apply Game.succProbability_le_iff_apply_true_le.mpr
  simp only [Function.comp_apply]
  cases h₁ : wrong x
  · simp
  · simp [hx' h₁]

private theorem closedEvaluationError_negligible :
    Negligible (fun lam => closedEvaluationError (G.params lam)) := by
  apply negligible_of_eventually_le Lib.GSecurity.laneError_negligible
  apply Eventually.of_forall
  intro lam
  apply Real.toNNReal_mono
  change 2 * Real.exp (-117 * (((G.params lam).v : ℝ) ^ 2 + 1)) ≤
    2 * Real.exp (-100 * (((G.params lam).v : ℝ) ^ 2 + 1))
  gcongr
  have h : 0 ≤ (((G.params lam).v : ℝ) ^ 2 + 1) := by positivity
  linarith only [h]

theorem closedCorrectnessError_negligible (F : ActionFamily)
    (parameters : Statements.lem_g_params) {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Negligible (fun lam => closedKeyError F (G.params lam) +
      q lam * closedEvaluationError (G.params lam)) := by
  obtain ⟨_, hsetup, hact⟩ := Lib.GSecurity.parameterErrors_negligible parameters
    (ε := 1) (by norm_num)
  apply negligible_of_eventually_le ((hsetup.add hact).add
    (closedEvaluationError_negligible.polynomiallyBounded_mul hq))
  filter_upwards [parameters.2.2.2.2.2.2 F] with lam hh
  simp only [Pi.add_apply]
  apply add_le_add_left
  unfold closedKeyError
  apply add_le_add_left
  have h := hh.1
  change (F.setupFailure (G.params lam).b).toReal ≤ setupError (G.params lam).b at h
  simpa only [ENNReal.toNNReal_toReal_eq] using Real.toNNReal_mono h

private theorem bounded_badProbability (F : ActionFamily) (p : Params)
    (schedule : EvalSchedule) (strategy : QuantumMultiHopStrategy P2.QuantumKeys)
    (fuel : ℕ) :
    P2.closedEventProbability (closedMultiHopRun F p schedule strategy fuel)
      (closedMultiHopBad F) ≤ closedMultiHopBadProbability F p schedule strategy := by
  unfold closedMultiHopBadProbability
  apply le_ciSup _ fuel
  exact ⟨1, Set.forall_mem_range.mpr fun _ => Game.succProbability_le_one _⟩

/-- Forgetting the witness cannot make a decryption error outside the scored bad event.
The finite-prefix inequality gives the same inequality for the two suprema. -/
theorem multiHop_error_le (F : ActionFamily) (lam : ℕ) (schedule : EvalSchedule)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys)
    (hprojection : ∀ fuel,
      (closedMultiHopRun F (G.params lam) schedule strategy fuel).map
        (fun (key, trace) => (closedKeyWords key, trace)) =
          quantumMultiHopRunWithSchedule (closedScheme F) lam schedule strategy fuel)
    (hgood : ∀ fuel result, result ∈ (closedMultiHopRun F (G.params lam) schedule strategy fuel).support →
      ¬ closedMultiHopBad F result → ∀ output ∈ result.2.outputs,
        (closedScheme F).decrypt lam (closedKeyWords result.1).secretKey output.1.1 = output.2) :
    P2.QuantumMultiHopTrace.errorProbability
      (quantumMultiHopRunWithSchedule (closedScheme F) lam schedule strategy)
      (fun keys => (closedScheme F).decrypt lam keys.secretKey) ≤
      closedMultiHopBadProbability F (G.params lam) schedule strategy := by
  classical
  apply ciSup_le
  intro fuel
  rw [← hprojection fuel, PMF.map_comp]
  refine le_trans ?_ (bounded_badProbability F _ schedule strategy fuel)
  change Game.succProbability ((closedMultiHopRun F (G.params lam) schedule strategy fuel).map
    (fun result => result.2.outputs.any fun output =>
      (closedScheme F).decrypt lam (closedKeyWords result.1).secretKey output.1.1 != output.2)) ≤ _
  apply badEvent_mono_on_support
  intro result hr hwrong
  by_contra hvalid
  obtain ⟨output, ho, hct⟩ := List.any_eq_true.mp hwrong
  have heq := hgood fuel result hr hvalid output ho
  simp only [heq, bne_self_eq_false, Bool.false_eq_true] at hct

theorem closedMultiHop_negligible (F : ActionFamily) (parameters : Statements.lem_g_params)
    (multiHop : Statements.lem_g_multihop)
    (strategy : QuantumMultiHopStrategy P2.QuantumKeys) {q : ℕ → ℕ}
    (schedule : ℕ → EvalSchedule) (hq : PolynomiallyBounded q)
    (herror : ∀ᶠ lam : ℕ in atTop,
      quantumMultiHopScheduleHasError (closedScheme F) lam (schedule lam) strategy)
    (hstops : ∀ lam, P2.QuantumMultiHopTrace.Stops
      (quantumMultiHopRunWithSchedule (closedScheme F) lam (schedule lam) strategy))
    (hbounded : ∀ lam, P2.QuantumMultiHopTrace.BoundedEvaluations
      (quantumMultiHopRunWithSchedule (closedScheme F) lam (schedule lam) strategy) (q lam)) :
    Negligible fun lam => P2.QuantumMultiHopTrace.errorProbability
      (quantumMultiHopRunWithSchedule (closedScheme F) lam (schedule lam) strategy)
      (fun keys => (closedScheme F).decrypt lam keys.secretKey) := by
  apply negligible_of_eventually_le (closedCorrectnessError_negligible F parameters hq)
  filter_upwards [multiHop F, herror] with lam hmulti herror
  obtain ⟨hprojection, hscore⟩ := hmulti (q lam) strategy (schedule lam)
  obtain ⟨hbound, hgood⟩ := hscore herror (hstops lam) (hbounded lam)
  exact (multiHop_error_le F lam (schedule lam) strategy hprojection hgood).trans hbound

theorem multiHop_scheduleHasError_of_supportedEval (F : ActionFamily) (lam : ℕ)
    (schedule : EvalSchedule) (strategy : QuantumMultiHopStrategy P2.QuantumKeys)
    (h : ∀ keys ∈ ((closedScheme F).keyLaw lam ()).support, ∀ C operands,
      ((closedScheme F).evaluate lam keys.evalKey (some C) operands).ScheduleHasError schedule) :
    quantumMultiHopScheduleHasError (closedScheme F) lam schedule strategy := by
  intro fuel result hr
  have hkeys : result.1 ∈ ((closedScheme F).keyLaw lam ()).support := by
    simp only [quantumMultiHopRunWithSchedule, P2.runQuantumMultiHop, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hr
    obtain ⟨keys, hk, trace, _, heq⟩ := hr
    exact (congrArg Prod.fst heq) ▸ hk
  dsimp only
  cases strategy lam result.1 (result.2.outputs.map Prod.fst) with
  | none => trivial
  | some req =>
    cases req with
    | encrypt _ => trivial
    | evaluate circuit operands => exact h result.1 hkeys _ _

private theorem mixture_badEvent_le {X : Type} (law : PMF X) (bad : X → Prop)
    (kernel : X → Game) (ε : ℝ≥0)
    (h : ∀ x ∈ law.support, ¬ bad x → (kernel x).succProbability ≤ ε) :
    Game.succProbability (law.bind kernel) ≤ P2.closedEventProbability law bad + ε := by
  classical
  let indicator (x : X) : Game := PMF.pure (decide (bad x))
  have heq : P2.closedEventProbability law bad = Game.succProbability (law.bind indicator) := by
    rw [P2.closedEventProbability, ← PMF.bind_pure_comp]
    rfl
  rw [heq, Game.succProbability_le_iff_apply_true_le, ENNReal.coe_add,
    Game.coe_succProbability_ennreal]
  apply Cslib.Probability.PMF.bind_apply_le_add_const_on_support
  intro x hx
  by_cases hb : bad x
  · have htrue : indicator x true = 1 := by simp [indicator, hb]
    exact (PMF.coe_le_one _ _).trans (by rw [htrue]; exact le_self_add)
  · have hle := Game.succProbability_le_iff_apply_true_le.mp (h x hx hb)
    exact hle.trans le_add_self

theorem oneHop_error_le (F : ActionFamily) (lam : ℕ)
    (C : P2.BooleanCircuit) (bits : List Bool) (hbits : bits.length = C.1)
    (schedule : EvalSchedule)
    (hprecise : (closedScheme F).HonestEvalImplementationsHaveError lam schedule () C bits)
    (hgood : let p := G.params lam
      P2.closedEventProbability (ProbComp.eval (closedKeyGenWitness F p)) (fun
          | none => True
          | some key => ¬ key.Good F) ≤ closedKeyError F p ∧
        ∀ (D : GroupAction p.b) (key : ClosedKey p), key.GoodFor F D →
          (∀ bit ct, ct ∈ (ProbComp.eval (closedEnc F p (closedKeyWords (some key)).publicKey bit)).support →
            key.GoodCiphertext D ct bit) ∧
          ∀ ct bit, key.GoodCiphertext D ct bit → closedDec F p (closedKeyWords (some key)).secretKey ct = bit)
    (hcorrect : let p := G.params lam
      ∀ (D : GroupAction p.b) (s : ClosedEvalSetting F p D C),
        let proc := closedEval F p (closedKeyWords (some s.key)).evalKey (some C) (List.ofFn s.ciphertexts)
        proc.ScheduleHasError schedule →
          P2.closedEventProbability (proc.runRecorded schedule)
            (fun result => ¬ s.key.GoodCiphertext D result.2 (C.eval s.bits)) ≤ closedEvaluationError p) :
    ((closedScheme F).correctnessGameWithSchedule lam schedule () C bits).succProbability ≤
      closedKeyError F (G.params lam) + closedEvaluationError (G.params lam) := by
  let p := G.params lam
  let E := closedScheme F
  let witness := ProbComp.eval (closedKeyGenWitness F p)
  let batch (key : Option (ClosedKey p)) :=
    ProbComp.eval (bits.mapM (E.encrypt lam (closedKeyWords key).publicKey))
  let resultGame (key : Option (ClosedKey p)) (cts : List (List Bool)) : Game :=
    (E.runEvalWithSchedule lam schedule (closedKeyWords key).evalKey C cts).map fun out =>
      E.decrypt lam (closedKeyWords key).secretKey out.2 !=
        C.eval (fun i => bits[i.val]?.getD false)
  have hkeyLaw : E.keyLaw lam () = witness.map closedKeyWords := ProbComp.eval_map _ _
  unfold QuantumScheme.correctnessGameWithSchedule
  change Game.succProbability ((E.keyLaw lam ()).bind _) ≤ _
  rw [hkeyLaw, PMF.bind_map]
  change Game.succProbability (witness.bind (fun key => (batch key).bind (resultGame key))) ≤ _
  refine (mixture_badEvent_le witness (fun | none => True | some key => ¬ key.Good F)
    (fun key => (batch key).bind (resultGame key)) (closedEvaluationError p) ?_).trans
      (add_le_add_left hgood.1 _)
  intro optionKey hkey hvalid
  cases optionKey with
  | none => exact (hvalid trivial).elim
  | some key =>
    have hkeyGood : key.Good F := not_not.mp hvalid
    obtain ⟨D, hD⟩ := hkeyGood
    obtain ⟨henc, hdec⟩ := hgood.2 D key hD
    apply Game.succProbability_le_iff_apply_true_le.mpr
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro cts hcts
    apply Game.succProbability_le_iff_apply_true_le.mp
    have hall := (ProbComp.mem_support_mapM_iff _ _ _).mp hcts
    have hlen := hall.length_eq.symm.trans hbits
    let s : ClosedEvalSetting F p D C := {
      key := key
      keyGood := hD
      bits := fun i => bits[i.val]?.getD false
      ciphertexts := fun i => cts[i.val]'(by rw [hlen]; exact i.isLt)
      ciphertextsGood := fun i => by
        have hi : i.val < bits.length := by rw [hbits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi, Option.getD_some]
        exact henc _ _ (Sanity.Chain.forall₂_getElem hall i.val hi (by rw [hlen]; exact i.isLt))
    }
    have hctsEq : List.ofFn s.ciphertexts = cts := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi hj
        rw [List.getElem_ofFn]
    have hsupp : closedKeyWords (some key) ∈ (E.keyLaw lam ()).support := by
      rw [hkeyLaw]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨some key, hkey, rfl⟩
    have hprec := hprecise (closedKeyWords (some key)) hsupp cts hcts
    have hcorrect' := hcorrect D s (by rw [hctsEq]; exact hprec)
    rw [hctsEq] at hcorrect'
    refine le_trans ?_ hcorrect'
    apply badEvent_mono_on_support
    intro out _ hwrong hgoodct
    have h := hdec out.2 (C.eval s.bits) hgoodct
    change (closedDec F p (closedKeyWords (some key)).secretKey out.2 != C.eval s.bits) = true at hwrong
    rw [h, bne_self_eq_false] at hwrong
    exact Bool.noConfusion hwrong

theorem closedOneHop_negligible (F : ActionFamily) (parameters : Statements.lem_g_params)
    (good : Statements.lem_g_closed_good) (correct : Statements.lem_g_closed_correct) :
    QuantumFHEScheme.Correct (closedScheme F) := by
  intro C bits schedule _ hbits hprecise
  apply negligible_of_eventually_le
    (closedCorrectnessError_negligible F parameters (PolynomiallyBounded.const 1))
  filter_upwards [good F, correct F] with lam hgood hcorrect
  simp only [Nat.cast_one, one_mul]
  exact oneHop_error_le F lam (C lam) (bits lam) (hbits lam) (schedule lam) (hprecise lam)
    hgood (fun D s hp => ((hcorrect D (C lam) s).2.2 (schedule lam) hp).2)

end LevelledHE.Lib.GCycle

end
