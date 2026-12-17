module

public import LevelledHE.Statements.lem_se_closed_efficiency
import LevelledHE.Lib.SEClosed.LogTime
import LevelledHE.Lib.SEClosed.KeyWidth
import LevelledHE.Lib.SEClosed.Basics
import LevelledHE.Lib.SEClosed.DecTime
import LevelledHE.Lib.SEClosed.KeyGenTime
import LevelledHE.Lib.SEClosed.EvalTimeBudget
import LevelledHE.Lib.SEClosed.OrdinaryTime
import LevelledHE.Lib.SEPairsAlt.ClosedEvalWrapper
import LevelledHE.Lib.SEPairsAlt.ClosedGateLaw
import LevelledHE.Proofs.lem_se_lane_cost
import LevelledHE.Proofs.lem_se_param_cost
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Lib.Efficiency.SizeBounds

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.SEClosed Lib.Efficiency

/-- The closed fresh encryption clock in Section 11, on generated or parsed public keys. -/
private theorem se_closedFreshEnc_supported_clock :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      TimedOn (encKeyedInput encBool) encBits (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run)
        (fun _ : Unit => {a | (∃ keys ∈ (SE.closedKeyGen P a.1).eval.support, keys.pk = a.2.1) ∨
          (SE.SetupTests a.1 ∧ (SE.readPublicKey (SE.params a.1).toTransitionParams a.2.1).isSome)})
        (fun _ a => p.eval a.1) := by
  let supported (P : SE.PrimeSampler) : Set (ℕ × List Bool × Bool) :=
    {a | (∃ keys ∈ (SE.closedKeyGen P a.1).eval.support, keys.pk = a.2.1) ∨
      (SE.SetupTests a.1 ∧ (SE.readPublicKey (SE.params a.1).toTransitionParams a.2.1).isSome)}
  suffices h : ∃ p : Polynomial ℕ, TimedOn (encKeyedInput encBool) encBits
      (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run) supported (fun _ a => p.eval a.1) by
    obtain ⟨p, T, hT, hb⟩ := h
    exact ⟨p, fun P => ⟨T, hT, fun _ a ha => hb P a ha⟩⟩
  apply timedOn_of_isPPTOn Lib.SECircuit.freshEnc_isPPTOn
  refine ⟨2 * Polynomial.X + 24 * (Polynomial.X + 1) ^ 4 + 5, ?_⟩
  intro P a ha
  have hpk : a.2.1.length ≤ 1 + 12 * (SE.params a.1).t := by
    rcases ha with ⟨keys, hk, h⟩ | ⟨_, h⟩
    · rw [← h]
      exact (closedKeyGen_words_length P _ hk).1
    · exact (parsed_publicKey_length h).le
  have ht : (SE.params a.1).t ≤ (a.1 + 1) ^ 4 :=
    Nat.pow_le_pow_left (logLam_le_succ a.1) 4
  simp only [length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, encBool_apply, List.length_singleton, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_one]
  omega

/-- Section 11's closed live-gate evaluator clock on framed input, including the schedule
and lane enumeration. The same strict evaluator polynomial applies to the supported prefix
and supplied circuit size. -/
private theorem se_closedEval_clocks :
    ∃ p : Polynomial ℕ, ∀ P : SE.PrimeSampler,
      let evaluate := fun a : SE.ClosedEvalInput => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run
      TimedOn SE.encClosedEvalInput encBits evaluate
        (fun _ : Unit => Set.univ) (fun _ a => p.eval (SE.encClosedEvalInput a).length) ∧
      TimedOn SE.encClosedEvalInput encBits evaluate
        (fun _ : Unit => {a | SE.ClosedEvalKeySupported P a.1 a.2.1 ∧
          a.2.2.2.length ≤ a.2.2.1.1 ∧ ∀ c ∈ a.2.2.2, c.length ≤ SE.closedEvalPrefix a.1})
        (fun _ a => p.eval (a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1)) := by
  obtain ⟨lane, hLanePpt, hLane⟩ := closedLane_exists_ppt lem_se_lane_cost
  apply closedEval_clocks_of_ppt
  apply Lib.SEPairsAlt.closedEval_ppt_of_ordinary (closedOrdinaryEval lane) (closedOrdinaryEval_ppt hLanePpt)
  rintro lam evk ⟨m, C⟩ cs d ht hread
  apply closedOrdinaryEval_law_of_pairs ht hread
  exact Lib.SEPairsAlt.closedGateRun_bundle_law hLane ht hread C cs

theorem lem_se_closed_efficiency : Statements.lem_se_closed_efficiency := by
  refine ⟨logLam_linear, ?_⟩
  intro samplerClock
  obtain ⟨pTable, _, hTable, _⟩ := lem_se_param_cost
  obtain ⟨pKey, hKey⟩ := closedKeyGen_uniform_clock samplerClock
  obtain ⟨pWidth, hWidth⟩ := closedEvalKey_length
  obtain ⟨pEnc, hEnc⟩ := se_closedFreshEnc_supported_clock
  obtain ⟨pDec, hDec⟩ := closedDec_timed
  obtain ⟨pEval, hEval⟩ := se_closedEval_clocks
  let p := pTable + pKey + pWidth + pEnc + pDec + pEval
  have hT n : pTable.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  have hK n : pKey.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  have hW n : pWidth.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  have hE n : pEnc.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  have hD n : pDec.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  have hV n : pEval.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
  refine ⟨p, fun P hP => ?_⟩
  have h := hEval P
  dsimp only at h ⊢
  exact ⟨detTimedOn_mono hTable (fun _ v => hT v),
    timedOn_mono (hKey P hP) (fun _ lam => hK lam), fun lam evk h => (hWidth P lam evk h).trans (hW lam),
    timedOn_mono (hEnc P) (fun _ a => hE a.1), detTimedOn_mono (hDec P) (fun _ a => hD a.1),
    timedOn_mono h.1 (fun _ a => hV (SE.encClosedEvalInput a).length),
    timedOn_mono h.2 (fun _ a => hV (a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1)),
    fun lam evk C cs => congrArg (fun c => c.run.eval) (closedEval_take_prefix lam evk C cs)⟩

end LevelledHE

end
