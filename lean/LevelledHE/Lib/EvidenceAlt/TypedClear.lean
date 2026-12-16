module

public import LevelledHE.Defs.Amend.ClosedTiming
import LevelledHE.Lib.EfficiencyAlt.EvalSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

@[expose] public section

namespace LevelledHE.Lib.EvidenceAlt

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Lib.EfficiencyAlt

abbrev TypedClearInput := ℕ × ClosedEvaluationKey × (Σ ℓ, NandCircuit ℓ 1) × List (List Bool)

private abbrev EvalArgs := EvalCircuit × List (List Bool)
private abbrev encEvalArgs : EvalArgs ↪ List Bool := encProd encNandCircuit (encList encBits)

private def typedClearInput (a : TypedClearInput) : EvalArgs :=
  (⟨a.2.2.1.1 + 2, a.2.2.1.2⟩, a.2.2.2)

private theorem typedClearInput_polyTime :
    ComputableInPolyTime typedClearInput encTypedClosedEvalInput encEvalArgs := by
  let rep (a : TypedClearInput) : ℕ × ClosedEvaluationKey × EvalArgs := (a.1, a.2.1, typedClearInput a)
  have h : ComputableInPolyTime rep encTypedClosedEvalInput
      (encProd encUnary (encProd encClosedEvalKey encEvalArgs)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'.snd'

/-- Evaluate the NAND circuit on the first bit of each supplied input in the clear branch. -/
def typedClearWord (a : TypedClearInput) : List Bool :=
  [NandCircuit.eval a.2.2.1.2 (fun i => (a.2.2.2.getD i []).headD false) 0]

theorem typedClearWord_polyTime :
    ComputableInPolyTime typedClearWord encTypedClosedEvalInput encBits := by
  let h := typedClearInput_polyTime
  let hc := h.fst'
  let hcs := h.snd'
  have hcode : ComputableInPolyTime (fun c : EvalCircuit => (c.1, c.2.code)) encNandCircuit
      (encProd encUnary (Circuit.encCode encNandOp)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let hparts := hcode.comp hc
  let hn := unary_sub' hparts.fst' (const 2)
  let hg := hparts.snd'.fst'
  let ho := listGetD_binary (encA := encNat) 0 hparts.snd'.snd' (const 0)
  have hwords := listGetDWithInput (hcs.comp (fst encTypedClosedEvalInput encUnary))
    (snd encTypedClosedEvalInput encUnary) []
  have hHead : ComputableInPolyTime
      (fun p : TypedClearInput × ℕ => (p.1.2.2.2.getD p.2 []).headD false)
      (encProd encTypedClosedEvalInput encUnary) encBool :=
    bitsHeadDWithInput hwords (const false)
  have hheads := mapWithInput (f := fun a i => (a.2.2.2.getD i []).headD false) (range.comp hn) hHead
  have hbits := (listAppend encBool).comp (hheads.prod (const [false, true]))
  have heval := Circuits.computableInPolyTime_evalOutput nandInterpretation false hbits hg ho
  refine (bitsCons heval (const [])).of_enc_eq fun a => ?_
  rcases a with ⟨lam, k, ⟨m, C⟩, cs⟩
  have hreindex : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  have hwire : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  simp only [typedClearWord, NandCircuit.eval, Function.comp_apply]
  rw [Circuit.eval_eq_getD C nandInterpretation false, List.ofFn_fin_append]
  change [_] = [_]
  congr 1
  simp only [typedClearInput, Nat.add_sub_cancel, hwire]
  rw [List.ofFn_eq_map]
  simp only [← hreindex, List.map_map]
  rfl

end LevelledHE.Lib.EvidenceAlt

end
