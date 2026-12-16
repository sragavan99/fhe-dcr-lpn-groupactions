module

public import LevelledHE.Defs.FHE
public import LevelledHE.Sanity.HE
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-! Checks of the adaptive experiment and the FHE fields on clear schemes. -/

@[expose] public section

namespace LevelledHE.Sanity.FHE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal Topology

/-- Two equal words carry different intended bits. Use the second occurrence twice, then use
the result in a separate evaluation request. -/
def testStrategy : MultiHopStrategy Fin Unit := fun _ _ history =>
  if history.isEmpty then some (.encrypt false)
  else if history.length == 1 then some (.encrypt true)
  else if history.length == 2 then
    if h : 1 < history.length then
      some (.evaluate (arity := 2) 1 (fun _ => ⟨1, h⟩))
    else none
  else if history.length == 3 then
    if h : 2 < history.length then
      some (.evaluate (arity := 1) 0 (fun _ => ⟨2, h⟩))
    else none
  else none

def testRun (fuel : ℕ) : ProbComp (Unit × MultiHopTrace) :=
  runMultiHop (C := Fin) (fun c bits => bits c) (pure ())
    (fun _ _ => pure [false]) (fun _ _ cs => pure cs.flatten) 0 testStrategy fuel

theorem first_eval : testRun 3 =
    pure ((), ⟨[([false], false), ([false], true), ([false, false], true)], 1, false⟩) := rfl

theorem second_eval : testRun 4 =
    pure ((), ⟨[([false], false), ([false], true), ([false, false], true),
      ([false, false], true)], 2, true⟩) := rfl

/-- A count of requests would exceed two even before the second evaluation. -/
theorem eval_budget : MultiHopTrace.BoundedEvaluations testRun 2 := by
  intro fuel r hr
  have hf : fuel < 4 ∨ ∃ k, fuel = k + 4 := by
    by_cases h : fuel < 4
    · exact Or.inl h
    · exact Or.inr ⟨fuel - 4, by omega⟩
  rcases hf with hf | ⟨k, rfl⟩
  · interval_cases fuel <;> simp [testRun, runMultiHop, runMultiHop.go, testStrategy,
      ProbComp.eval_pure] at hr <;> subst r <;> decide
  · have hr' : testRun (k + 4) =
        pure ((), ⟨[([false], false), ([false], true), ([false, false], true),
          ([false, false], true)], 2, true⟩) := by
        cases k <;> rfl
    rw [hr', ProbComp.eval_pure] at hr
    simp at hr
    subst r
    decide

theorem insufficient_eval_budget : ¬ MultiHopTrace.BoundedEvaluations testRun 1 := by
  intro h
  have h' := h 4 ((), ⟨[([false], false), ([false], true), ([false, false], true),
      ([false, false], true)], 2, true⟩)
    (by rw [second_eval, ProbComp.eval_pure]; simp)
  exact (by decide : ¬ (2 ≤ 1)) h'

private theorem sup_eq_one (experiment : ℕ → Experiment) (n : ℕ)
    (h : (experiment n).succProbability = 1) :
    (⨆ fuel, (experiment fuel).succProbability) = 1 := by
  have hbound : ∀ fuel, (experiment fuel).succProbability ≤ 1 :=
    fun _ => Game.succProbability_le_one _
  refine le_antisymm (ciSup_le hbound) ?_
  rw [← h]
  have hB : BddAbove (Set.range fun fuel => (experiment fuel).succProbability) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hbound k⟩
  exact le_ciSup hB n

/-- Stopping after two evaluations is witnessed at prefix four. -/
theorem stops : MultiHopTrace.Stops testRun := by
  unfold MultiHopTrace.Stops
  refine sup_eq_one _ 4 ?_
  simp [second_eval, Experiment.succProbability, ProbComp.eval_pure, Game.succProbability]

private def stopOnTrue : MultiHopStrategy Fin Unit := fun _ _ history =>
  if history.any (fun word => word.headD false) then none else some (.encrypt false)

private noncomputable def fairWord : Unit → Bool → ProbComp (List Bool) :=
  fun _ _ => (fun bit => [bit]) <$> ProbComp.uniform Bool

private noncomputable def geometricRun : ℕ → ProbComp (Unit × MultiHopTrace) :=
  runMultiHop (C := Fin) (fun c bits => bits c) (pure ()) fairWord
    (fun _ _ _ => pure []) 0 stopOnTrue

private noncomputable def geometricTail (fuel : ℕ) (trace : MultiHopTrace) : Experiment := do
  pure (← runMultiHop.go (C := Fin) (fun c bits => bits c) fairWord
    (fun _ _ _ => pure []) 0 stopOnTrue () fuel trace).stopped

private theorem geometricTail_stopped (fuel : ℕ) (trace : MultiHopTrace)
    (h : (trace.outputs.map Prod.fst).any (fun word => word.headD false) = true) :
    geometricTail fuel trace = pure true := by
  cases fuel <;> simp only [geometricTail, runMultiHop.go, stopOnTrue, h, ite_true, pure_bind]; rfl

private theorem geometricTail_failure (fuel : ℕ) (trace : MultiHopTrace)
    (h : (trace.outputs.map Prod.fst).any (fun word => word.headD false) = false) :
    ProbComp.eval (geometricTail fuel trace) false = (2 : ENNReal)⁻¹ ^ fuel := by
  induction fuel generalizing trace with
  | zero =>
    have hz : geometricTail 0 trace = pure false := by
      simp only [geometricTail, runMultiHop.go, stopOnTrue, h, Bool.false_eq_true, ite_false,
        pure_bind]
      rfl
    simp [hz, PMF.pure_apply]
  | succ fuel ih =>
    have hstep : geometricTail (fuel + 1) trace = (do
        let bit ← ProbComp.uniform Bool
        geometricTail fuel { trace with outputs := trace.outputs ++ [([bit], false)] }) := by
      simp only [geometricTail, runMultiHop.go, stopOnTrue, h, Bool.false_eq_true, ite_false,
        fairWord, map_eq_pure_bind, bind_assoc, pure_bind]
    have htrue := geometricTail_stopped fuel
      { trace with outputs := trace.outputs ++ [([true], false)] } (by
        simp only [List.map_append, List.map_singleton, List.any_append, List.any_cons, List.any_nil,
          List.headD_cons, Bool.or_true, Bool.or_false])
    have hfalse := ih { trace with outputs := trace.outputs ++ [([false], false)] } (by
      simp only [List.map_append, List.map_singleton, List.any_append, List.any_cons, List.any_nil,
        List.headD_cons, Bool.or_false, h])
    rw [hstep, ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [htrue, hfalse, PMF.pure_apply, pow_succ']

private theorem geometric_probability (fuel : ℕ) :
    (show Experiment from do pure (← geometricRun fuel).2.stopped).succProbability =
      1 - (2 : ℝ≥0)⁻¹ ^ fuel := by
  let experiment : Experiment := do pure (← geometricRun fuel).2.stopped
  have he : experiment = geometricTail fuel ⟨[], 0, false⟩ := by
    simp [experiment, geometricRun, geometricTail, runMultiHop]
  change experiment.succProbability = _
  have hfail : Game.failProbability (ProbComp.eval experiment) = (2 : ℝ≥0)⁻¹ ^ fuel := by
    change ((ProbComp.eval experiment) false).toNNReal = _
    rw [he, geometricTail_failure fuel _ rfl]
    simp [ENNReal.toNNReal_ofNat]
  exact eq_tsub_of_add_eq (hfail ▸ Game.succProbability_add_failProbability (ProbComp.eval experiment))

/-- Repeated fresh encryptions stop almost surely on the first true word. Every finite prefix
still has a positive chance of containing only false words, so a fixed-horizon predicate fails. -/
private theorem geometric_stops : MultiHopTrace.Stops geometricRun ∧
    ∀ fuel, (show Experiment from do pure (← geometricRun fuel).2.stopped).succProbability < 1 := by
  have hpos (fuel : ℕ) : 0 < (2 : ℝ≥0)⁻¹ ^ fuel := by positivity
  refine ⟨?_, fun fuel => ?_⟩
  · simp only [MultiHopTrace.Stops, geometric_probability]
    apply iSup_eq_of_forall_le_of_tendsto (F := Filter.atTop) (fun _ => tsub_le_self)
    apply NNReal.tendsto_coe.1
    have hlim : Filter.Tendsto (fun fuel : ℕ => (1 : ℝ) - ((2 : ℝ)⁻¹) ^ fuel)
        Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    convert hlim using 1
    · funext fuel
      rw [NNReal.coe_sub (pow_le_one₀ (by positivity) (by norm_num))]
      norm_cast
    · simp
  · rw [geometric_probability]
    exact tsub_lt_self zero_lt_one (hpos fuel)

private def keepEncrypting : MultiHopStrategy Fin Unit := fun _ _ _ => some (.encrypt false)

private def neverStoppingRun : ℕ → ProbComp (Unit × MultiHopTrace) :=
  runMultiHop (C := Fin) (fun c bits => bits c) (pure ()) (fun _ _ => pure [false])
    (fun _ _ _ => pure []) 0 keepEncrypting

/-- A strategy issuing an encryption request at every prefix is rejected even though it never
uses any evaluations. -/
private theorem never_stops : ¬ MultiHopTrace.Stops neverStoppingRun := by
  have h (fuel : ℕ) (trace : MultiHopTrace) : (show Experiment from do
      pure (← runMultiHop.go (C := Fin) (fun c bits => bits c) (fun _ _ => pure [false])
        (fun _ _ _ => pure []) 0 keepEncrypting () fuel trace).stopped) = pure false := by
    induction fuel generalizing trace with
    | zero => rfl
    | succ fuel ih =>
      simpa only [runMultiHop.go, keepEncrypting, pure_bind] using
        ih { trace with outputs := trace.outputs ++ [([false], false)] }
  have he (fuel : ℕ) : (show Experiment from do pure (← neverStoppingRun fuel).2.stopped) =
      pure false := by
    simpa [neverStoppingRun, runMultiHop, bind_assoc] using h fuel ⟨[], 0, false⟩
  simp only [MultiHopTrace.Stops, he]
  simp [Experiment.succProbability, Game.succProbability, PMF.pure_apply]

/-- A correct first ciphertext cannot hide a later decryption error. -/
theorem detects_error : MultiHopTrace.errorProbability testRun (fun _ c => c.headD false) = 1 := by
  unfold MultiHopTrace.errorProbability
  refine sup_eq_one _ 4 ?_
  simp [second_eval, Experiment.succProbability, ProbComp.eval_pure, Game.succProbability]

def clearFHE : Homomorphic.Scheme :=
  Sanity.HE.clearScheme.atDepth (fun _ => 0)

theorem unrestricted_circuits (h : IsFHE clearFHE 1) : False := by
  have hp := h.permits_all 0 Sanity.HE.andC
  change Sanity.HE.andC.2.depth ≤ 0 at hp
  exact (by decide : ¬ Sanity.HE.andC.2.depth ≤ 0) hp

/-- Compactness includes evaluations on words outside the fresh-encryption range. -/
theorem compactness_projection (h : IsFHE clearFHE 0) : False := by
  let C : Σ m, Circuit Boolean.signature m 1 :=
    ⟨1, ⟨Program.empty, ![.input 0]⟩⟩
  have h' := h.evaluate_length_le 0 ([], []) (by simp
    [clearFHE, Sanity.HE.clearScheme, LevelledScheme.atDepth, ProbComp.eval_pure])
    C [[true, true]] [true] (by
      change [true] ∈ (ProbComp.eval (pure [true])).support
      rw [ProbComp.eval_pure]
      simp)
  exact (by decide : ¬ (1 ≤ 0)) h'

/-- The cslib adapter supplies the security parameter, public key and ciphertext occurrences. -/
example : fheMultiHopRun clearFHE 0 (fun _ _ _ => some (.encrypt true)) 1 =
    pure (([], []), ⟨[([true], true)], 0, false⟩) := rfl

/-- The correctness quantifier accepts any stopping strategy with a bound on evaluations. -/
theorem multihop_projection {E : Homomorphic.Scheme} (h : MultiHopCorrect E)
    (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool))
    (stop : ∀ n, MultiHopTrace.Stops (fheMultiHopRun E n strategy))
    (count : ∀ n, MultiHopTrace.BoundedEvaluations (fheMultiHopRun E n strategy) 2) :
    Negligible fun n => MultiHopTrace.errorProbability (fheMultiHopRun E n strategy)
      (fun keys => E.decrypt n keys.2) :=
  h strategy (fun _ => 2) (PolynomiallyBounded.const 2) stop count

/-- The clear scheme with every circuit permitted. -/
def clearFHEall : Homomorphic.Scheme := { clearFHE with permitted := fun _ _ => True }

def falseFHEall : Homomorphic.Scheme :=
  { clearFHEall with decrypt := Sanity.HE.falseScheme.decrypt }

private abbrev BooleanStrategy :=
  MultiHopStrategy (fun m => Circuit Boolean.signature m 1) (List Bool × List Bool)

private def ClearOutputs (trace : MultiHopTrace) : Prop :=
  ∀ entry ∈ trace.outputs, entry.1 = [entry.2]

-- All words in the prefix are singletons containing their intended bit.
private theorem clear_go (n : ℕ) (strategy : BooleanStrategy) (fuel : ℕ)
    (keys : List Bool × List Bool) (before : MultiHopTrace) (hbefore : ClearOutputs before) :
    ∃ after,
      runMultiHop.go (fun c bits => c.eval Boolean.interpretation bits 0)
        (fun keys => clearFHEall.encrypt n keys.1) (fun keys => clearFHEall.evaluate n keys.1)
        n strategy keys fuel before = pure after ∧ ClearOutputs after := by
  induction fuel generalizing before with
  | zero => exact ⟨_, rfl, hbefore⟩
  | succ fuel ih =>
    rw [runMultiHop.go]
    cases hrequest : strategy n keys (before.outputs.map Prod.fst) with
    | none =>
      simp only [hrequest]
      exact ⟨_, rfl, hbefore⟩
    | some request =>
      cases request with
      | encrypt bit =>
        simp only [hrequest, clearFHEall, clearFHE, LevelledScheme.atDepth, Sanity.HE.clearScheme, pure_bind]
        apply ih
        intro entry hentry
        rcases List.mem_append.mp hentry with hentry | hentry
        · exact hbefore entry hentry
        · rcases List.mem_singleton.mp hentry with rfl
          rfl
      | @evaluate arity circuit indices =>
        let operand (i : Fin arity) := before.outputs[(indices i).val]'(by
          simpa using (indices i).isLt)
        have hbits : BitString.ofList arity
            ((List.ofFn fun i => (operand i).1).map fun c => c.headD false) =
            (fun i => (operand i).2) := by
          rw [List.map_ofFn, BitString.ofList_ofFn]
          funext i
          change (operand i).1.headD false = (operand i).2
          rw [hbefore (operand i) (List.getElem_mem _)]
          rfl
        simp only [hrequest, clearFHEall, clearFHE, LevelledScheme.atDepth, Sanity.HE.clearScheme, pure_bind]
        rw [hbits]
        apply ih
        intro entry hentry
        rcases List.mem_append.mp hentry with hentry | hentry
        · exact hbefore entry hentry
        · rcases List.mem_singleton.mp hentry with rfl
          rfl

/-- For every finite prefix and every strategy, the clear run stores each intended bit as its
ciphertext's only bit. The supremum therefore gives zero error at every security parameter. -/
theorem multihop_clear : MultiHopCorrect clearFHEall := by
  intro strategy q hq hstop hcount
  refine negligible_zero.congr fun n => ?_
  unfold MultiHopTrace.errorProbability
  have hz (fuel : ℕ) : (show Experiment from do
      let (keys, trace) ← fheMultiHopRun clearFHEall n strategy fuel
      pure (trace.outputs.any fun (c, bit) => clearFHEall.decrypt n keys.2 c != bit)).succProbability =
      0 := by
    obtain ⟨after, hrun, hgood⟩ := clear_go n strategy fuel ([], []) ⟨[], 0, false⟩ (by
      simp [ClearOutputs])
    have he : fheMultiHopRun clearFHEall n strategy fuel = pure (([], []), after) := by
      simp only [fheMultiHopRun, runMultiHop, show clearFHEall.keyGen n = pure ([], []) from rfl,
        pure_bind, hrun]
    have herror : (after.outputs.any fun (c, bit) => c.headD false != bit) = false := by
      apply List.any_eq_false.mpr
      rintro ⟨c, bit⟩ hcb
      have heq : c = [bit] := hgood (c, bit) hcb
      simp [heq]
    rw [he]
    simp only [pure_bind]
    change (show Experiment from pure (after.outputs.any fun (c, bit) =>
      c.headD false != bit)).succProbability = 0
    rw [herror]
    simp [Experiment.succProbability, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply]
  simp only [hz, ciSup_const]

private def encryptThenStop : BooleanStrategy := fun _ _ history =>
  if history.isEmpty then some (.encrypt true) else none

private theorem false_decrypt_prefix (n fuel : ℕ) :
    fheMultiHopRun falseFHEall n encryptThenStop (fuel + 1) =
      pure (([], []), ⟨[([true], true)], 0, true⟩) := by
  cases fuel <;> rfl

/-- Encrypting `true` and stopping uses no evaluations. An always-false decryptor gives error
one, so an error event restricted to evaluated ciphertexts would miss this failure. -/
theorem not_multihop_false : ¬ MultiHopCorrect falseFHEall := by
  intro h
  have hstop (n : ℕ) : MultiHopTrace.Stops (fheMultiHopRun falseFHEall n encryptThenStop) := by
    unfold MultiHopTrace.Stops
    refine sup_eq_one _ 1 ?_
    simp [false_decrypt_prefix n 0, Experiment.succProbability, ProbComp.eval_pure, Game.succProbability]
  have hcount (n : ℕ) :
      MultiHopTrace.BoundedEvaluations (fheMultiHopRun falseFHEall n encryptThenStop) 0 := by
    intro fuel result hresult
    cases fuel with
    | zero =>
      change result ∈ (ProbComp.eval
        (pure (([], []), ⟨[], 0, false⟩) : ProbComp ((List Bool × List Bool) × MultiHopTrace))).support
        at hresult
      rw [ProbComp.eval_pure] at hresult
      simp at hresult
      subst result
      exact Nat.le_refl 0
    | succ fuel =>
      rw [false_decrypt_prefix n fuel, ProbComp.eval_pure] at hresult
      simp at hresult
      subst result
      exact Nat.le_refl 0
  have herror (n : ℕ) : MultiHopTrace.errorProbability (fheMultiHopRun falseFHEall n encryptThenStop)
      (fun keys => falseFHEall.decrypt n keys.2) = 1 := by
    unfold MultiHopTrace.errorProbability
    refine sup_eq_one _ 1 ?_
    rw [false_decrypt_prefix n 0]
    simp [falseFHEall, Sanity.HE.falseScheme, Experiment.succProbability, ProbComp.eval_pure,
      Game.succProbability]
  have hn := h encryptThenStop (fun _ => 0) (PolynomiallyBounded.const 0) hstop hcount
  simp only [herror] at hn
  exact not_negligible_const one_ne_zero hn

open ComputableInPolyTime in
private theorem clear_evaluate_ppt : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => clearFHEall.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let encC := Boolean.encCircuit 1
  let encCs := encList encBits
  have hheads := listToBits.comp ((map (bitsHeadDWithInput id' (const false))).comp (snd encC encCs))
  have heval := Boolean.computableInPolyTime_evalCircuit (fst encC encCs) hheads
  have hout := (bitsCons heval (const [])).comp (snd encUnary (encProd encBits (encProd encC encCs))).snd'
  exact hout.isPPTOn

/-- With width one, the clear scheme satisfies every correctness, compactness and timing field.
The `IsFHE` constructor takes the security hypothesis, which the forward direction projects back. -/
theorem clear_isFHE_iff_secure :
    IsFHE clearFHEall (fun _ => 1) ↔
      Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool clearFHEall.keyGen clearFHEall.encrypt := by
  refine ⟨IsFHE.secure, ?_⟩
  intro secure
  exact {
    permits_all := fun _ _ => True.intro
    correct := fun C bits _ _ => negligible_zero.congr fun n =>
      (Sanity.HE.correctnessError_clear (fun _ => 0) n (C n) (bits n)).symm
    compact := PolynomiallyBounded.const 1
    evaluate_length_le := fun n keys hk C cs c hc =>
      Sanity.HE.evaluate_length_le_clear n C.2.depth keys hk C le_rfl cs c hc
    keyGen_ppt := by
      change IsPPTOn encUnary (encProd encBits encBits) (fun _ => pure ([], []))
      realize_ppt
    encrypt_ppt := Sanity.HE.encrypt_ppt_clear
    evaluate_ppt := clear_evaluate_ppt
    decrypt_polyTime := Sanity.HE.decrypt_polyTime_clear
    secure := secure }

theorem not_isFHE_clear : ¬ IsFHE clearFHEall (fun _ => 1) :=
  fun h => Sanity.HE.not_secure_clear (clear_isFHE_iff_secure.mp h)

end LevelledHE.Sanity.FHE

end
