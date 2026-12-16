module

public import LevelledHE.Lib.GSetupAlt.PhaseTraceLoops
public import LevelledHE.Defs.P2.SchemeEfficiency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open P2 Cslib Turing.MultiTapeTM ComputableInPolyTime
open Lib.GSetupAlt (CommandTrace CommandEvent encCommandEvent encCommandEvents encTraceResult
  TracePolyTime outputWord_polyTime)
open Lib.GSetupAlt.ProgramTrace (branch_map traceCommand)
open Lib.GSetupAlt

theorem trace_map_apply {α β : Type} (f : α → β) (t : CommandTrace α) (history : List Bool) :
    (f <$> t) history = ((t history).1, f (t history).2.1, (t history).2.2) := by
  change ((t history).1 ++ [], f (t history).2.1, (t history).2.2) = _
  rw [List.append_nil]

/-- Project away the stage's stored copy of the observation record.
The observations still control the visited branch and consume the same prefix. -/
theorem branch_recordOutcomes_snd {b width n : ℕ} {α : Type}
    (w : Fin n → ℕ) (p : Program b width n α) :
    Prod.snd <$> ProgramTrace.branch w p.recordOutcomes = ProgramTrace.branch w p := by
  induction p with
  | done a => rfl
  | gate g valid p ih =>
    cases g <;> simp only [Program.recordOutcomes, ProgramTrace.branch, map_bind, ih]
  | measure i p ih =>
    simp only [Program.recordOutcomes, ProgramTrace.branch, map_bind, branch_map, Functor.map_map, ih]
  | @primitive input retained outcomes code wires p ih =>
    funext history
    let bits : QWord outcomes := fun i => history[i.val]?.getD false
    have hh := congrFun (ih bits) (history.drop outcomes)
    simp only [Program.recordOutcomes, ProgramTrace.branch, branch_map]
    dsimp only [bits] at hh
    rw [← hh]
    simp only [trace_map_apply]

/-- The indexed lookup uses a binary step on the controller input. The prefix is capped
by the number of commands before turning the take count into a unary natural. -/
theorem traceCommand_polyTime :
    ComputableInPolyTime
      (fun x : List CommandEvent × List Bool × ℕ × ℕ =>
        traceCommand x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encCommandEvents (encProd encBits (encProd encNat encUnary))) (encOption encBits) := by
  let enc := encProd encCommandEvents (encProd encBits (encProd encNat encUnary))
  have he := fst encCommandEvents (encProd encBits (encProd encNat encUnary))
  have htail := snd encCommandEvents (encProd encBits (encProd encNat encUnary))
  have hout := htail.fst'
  have hstep := htail.snd'.fst'
  have hconsumed := htail.snd'.snd'
  have hlen := length_list' he
  have hlenBin := unary_to_binary.comp hlen
  have hmin : ComputableInPolyTime (fun x => min x.2.2.1 x.1.length) enc encNat :=
    (ite' (binary_le' hstep hlenBin) hstep hlenBin).of_enc_eq fun x => by
      simp only [Function.comp_apply, decide_eq_true_eq, min_def]
  have hcap := binary_to_unary_bounded hmin hlen (fun x => Nat.min_le_right _ _)
  have hpref := listTakeWithInput he hcap
  have hs := unary_sum.comp ((map (snd encBits encUnary)).comp hpref)
  have hget := listGetElem?_binary_with he hstep
  have hcommand := optionMapWithInput (f := fun (_ : List CommandEvent × List Bool × ℕ × ℕ)
      (event : CommandEvent) => event.1) hget (snd enc encCommandEvent).fst'
  have houtput := (optionSome encBits).comp (outputWord_polyTime.comp hout)
  refine (ite' (beq hs hconsumed) (ite' (beq hstep hlenBin) houtput hcommand) (const none)).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply, beq_iff_eq, traceCommand]
  by_cases h : x.2.2.1 ≤ x.1.length
  · rw [Nat.min_eq_left h]
  · have hle : x.1.length ≤ x.2.2.1 := (Nat.lt_of_not_ge h).le
    rw [Nat.min_eq_right hle, List.take_length, List.take_of_length_le hle]

end LevelledHE.Lib.GSecurityAlt

end
