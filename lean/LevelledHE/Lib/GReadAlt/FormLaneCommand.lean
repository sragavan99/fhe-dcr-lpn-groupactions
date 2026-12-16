module

public import LevelledHE.Lib.GReadAlt.FormLaneTrace
public import LevelledHE.Lib.GSecurityAlt.ControlTrace
import LevelledHE.Lib.Efficiency.Timing
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime Lib.GSetupAlt G

/-- The indexed standalone lane controller on a supplied observation history. -/
def formLaneCommand (x : FormLaneInput × ℕ × List Bool) : Option (List Bool) :=
  let trace := formLaneTrace x.1 x.2.2
  ProgramTrace.traceCommand trace.1 trace.2.1 x.2.1 x.2.2.length

abbrev encFormLaneCommandInput := encProd encFormLaneInput (encProd encUnary encBits)

theorem formLaneCommand_polyTime : ComputableInPolyTime formLaneCommand encFormLaneCommandInput
    (encOption encBits) := by
  have hx := id' (encIn := encFormLaneCommandInput)
  have hhist := hx.snd'.snd'
  have hTrace := formLaneTrace_polyTime.comp hx.fst'
  have hRawTrace : ComputableInPolyTime _ _ _ := hTrace
  have ht := hRawTrace.comp (hx.prod hhist)
  have hstep := unary_to_binary.comp hx.snd'.fst'
  have hlen := length_bits.comp hhist
  exact Lib.GSecurityAlt.traceCommand_polyTime.comp
    (ht.fst'.prod (ht.snd'.fst'.prod (hstep.prod hlen)))

theorem formLaneCommand_eq (x : FormLaneInput) (step : ℕ) (history : List Bool) :
    formLaneCommand (x, step, history) =
      (formLaneProgram ⟨x.1.1⟩ x.1.2.1 x.2 x.1.2.2).command G.Lane.word step history := by
  have he := congrFun (branch_formLane x) history
  rw [ProgramTrace.branch_map, Lib.GSecurityAlt.trace_map_apply] at he
  unfold formLaneCommand
  rw [← he]
  exact ProgramTrace.traceCommand_eq _ G.Lane.word step history

private theorem laneOperations_unary :
    ComputableInPolyTime (fun b => laneOperations ⟨b⟩) encUnary encUnary :=
  unary_add' (unary_mul' (const 2) laneCoinQubits_unary) (const 9)

theorem formLaneCommand_clock :
    ∃ (P : Polynomial ℕ) (T S : FormLaneInput × ℕ × List Bool → ℕ),
      ComputableInTimeAndSpace formLaneCommand encFormLaneCommandInput (encOption encBits) T S ∧
      ∀ x step history,
        step ≤ (formLaneProgram ⟨x.1.1⟩ x.1.2.1 x.2 x.1.2.2).maxOperations false →
        history.length ≤ step → T (x, step, history) ≤ P.eval (encFormLaneInput x).length := by
  let U (x : FormLaneInput) : Set (FormLaneInput × ℕ × List Bool) :=
    {q | q.1 = x ∧ q.2.1 ≤ laneOperations ⟨x.1.1⟩ ∧ q.2.2.length ≤ q.2.1}
  let size (x : FormLaneInput) (_ : FormLaneInput × ℕ × List Bool) :=
    (encFormLaneInput x).length
  have hcap := (laneOperations_unary.comp (id' (encIn := encFormLaneInput)).fst'.fst').polyBounded_length
  have hcap' : PolyBounded (fun x : FormLaneInput => (encFormLaneInput x).length)
      (fun x => laneOperations ⟨x.1.1⟩) := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcap
  obtain ⟨bound, hbound, hEval⟩ := hcap'
  obtain ⟨Q, hQ⟩ := hbound.exists_polynomial_le
  have hlen : ∃ R : Polynomial ℕ, ∀ x, ∀ q ∈ U x,
      (encFormLaneCommandInput q).length ≤ R.eval (size x q) := by
    refine ⟨2 * Polynomial.X + 4 * Q + 2, ?_⟩
    intro x q hq
    obtain ⟨hqx, hs, hh⟩ := hq
    have hbound : laneOperations ⟨x.1.1⟩ ≤ Q.eval (encFormLaneInput x).length :=
      (hEval x).trans (hQ (encFormLaneInput x).length).2
    simp only [encFormLaneCommandInput, Cslib.Encoding.length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply, size, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, hqx] at hbound ⊢
    omega
  obtain ⟨P, T, S, hM, hB⟩ :=
    Lib.Efficiency.detTimedOn_of_polyTime (U := U) (size := size) formLaneCommand_polyTime hlen
  refine ⟨P, T, S, hM, fun x step history hs hh => hB x (x, step, history) ⟨rfl, ?_, hh⟩⟩
  exact hs.trans (formLane_operations _ _ _ _)

end LevelledHE.Lib.GReadAlt

end
