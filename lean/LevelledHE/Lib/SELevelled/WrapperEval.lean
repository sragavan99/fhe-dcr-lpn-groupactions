module

public import LevelledHE.Lib.SELevelled.WrapperFormat
import LevelledHE.Lib.SEClosed.TranslationTime
import LevelledHE.Lib.SEClosed.Translation
import LevelledHE.Lib.SECircuit.KeyWordTime
import LevelledHE.Lib.SECircuit.EvalPrefix
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Probabilistic.PPT.Cases

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev BooleanCircuit := Σ m, Circuit Boolean.signature m 1
private abbrev Words := List (List Bool)
private abbrev WrappedEvalInput := ℕ × List Bool × BooleanCircuit × Words
private abbrev RawEvalInput := ℕ × List Bool × (Σ m, SE.SchemeCircuit m) × Words

private abbrev encWrappedEvalInput : WrappedEvalInput ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

/-- The flag, depth delimiter, exact width and modulus checks of the ordinary Eval parser. -/
def evalKeyAccepted (a : ℕ × List Bool) : Bool :=
  let p := SE.params a.1
  let L := ((a.2.drop 1).takeWhile id).length
  let tail := a.2.drop (L + 1)
  let N := natOfBits ((tail.drop 1).take (4 * p.t))
  a.2.headD false && !(tail.headD true) &&
    decide (a.2.length = SE.evalKeyWidth p L) && decide (SE.IsKeyModulus p.toTransitionParams N)

theorem evalKeyAccepted_iff (lam : ℕ) (word : List Bool) :
    evalKeyAccepted (lam, word) = true ↔ ∃ key, SE.readEvalKey (SE.params lam) word = some key := by
  have hhead (w : List Bool) : (w.head? != some false) = w.headD true := by
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hlen (n : ℕ) : (((word.take (n + 1)).length != n) = !(word.length == n)) := by
    rw [List.length_take]
    have he : min (n + 1) word.length = n ↔ word.length = n := by omega
    exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using he))
  unfold evalKeyAccepted SE.readEvalKey
  dsimp only
  simp only [hhead, hlen]
  have hbeq (w : ℕ) : (word.length == w) = decide (word.length = w) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])
  simp only [hbeq]
  generalize word.headD false = flag
  generalize (word.drop (((word.drop 1).takeWhile id).length + 1)).headD true = header
  generalize decide (word.length = SE.evalKeyWidth (SE.params lam) ((word.drop 1).takeWhile id).length) = widthOk
  cases flag <;> cases header <;> cases widthOk <;> simp

theorem evalKeyAccepted_polyTime {p : Polynomial ℕ} (hp : SE.ParamTableTimed p) :
    ComputableInPolyTime evalKeyAccepted (encProd encUnary encBits) encBool := by
  let e := encProd encUnary encBits
  have hlam := fst encUnary encBits
  have hword := snd encUnary encBits
  have hfirst := (headD (encA := encBool) (encL := encBits) false).comp hword
  have hdrop := bitsDropWithInput hword (const 1)
  have hL := (length_list encBool).comp
    (takeWhileWithInput (pred := fun _ b => b) (bitsToList.comp hdrop) (snd e encBool))
  have htail := bitsDropWithInput hword (unary_add' hL (const 1))
  have hheader := bool_not.comp ((headD (encA := encBool) (encL := encBits) true).comp htail)
  have hT := (wrapper_table_polyTime hp).comp hlam
  have ht := SE.encSEParamTable_t_polyTime hT
  have hJ := SE.encSEParamTable_J_polyTime hT
  have hGamma := SE.encSEParamTable_Gamma_polyTime hT
  have hLb := unary_to_binary.comp hL
  have hm := binary_add' (const 1) (binary_mul' hLb (binary_add' hGamma (const 1)))
  have hwidth := binary_add' (binary_add' (binary_add' (binary_add' hLb (const 2))
    (binary_mul' (const 8) ht)) (binary_mul' (binary_mul' (const 4) ht) hm))
    (binary_mul' (binary_mul' (binary_mul' (const 8) ht) (binary_sub' hm (const 1))) hJ)
  have hlen := (unary_to_binary.comp (length_bits.comp hword)).decide_eq' hwidth
  have hNat := Main.natOfBits_polyTime.comp
    (bitsTakeWithInput (bitsDropWithInput htail (const 1)) (SECircuit.width4_at_lambda.comp hlam))
  have hgcd := SECircuit.keyModulus_polyTime.comp (hlam.prod hNat)
  refine (bool_and' (bool_and' (bool_and' hfirst hheader) hlen) hgcd).of_enc_eq fun a => ?_
  rfl

private def clearWord (a : BooleanCircuit × Words) : List Bool :=
  [a.1.2.eval Boolean.interpretation (fun i => (a.2.getD i []).headD false) 0]

/-- The clear evaluator is Part I's whole-input Boolean interpreter. -/
private theorem clearWord_polyTime :
    ComputableInPolyTime clearWord (encProd (Boolean.encCircuit 1) (encList encBits)) encBits := by
  let encC := Boolean.encCircuit 1
  let encCs := encList encBits
  have hheads := listToBits.comp ((map (headD (encA := encBool) (encL := encBits) false)).comp (snd encC encCs))
  have heval := Boolean.computableInPolyTime_evalCircuit (fst encC encCs) hheads
  refine (bitsCons heval (const [])).of_enc_eq fun a => ?_
  have hin : BitString.ofList a.1.1 (a.2.map fun c => c.headD false) =
      (fun i : Fin a.1.1 => (a.2.getD i []).headD false) := by
    funext i
    exact List.getD_map (l := a.2) (d := []) (n := i.val) (fun c => c.headD false)
  change encBits (clearWord a) = encBits [a.1.2.eval Boolean.interpretation
    (BitString.ofList a.1.1 (a.2.map fun c => c.headD false)) 0]
  rw [hin, clearWord]

private abbrev EvalPlan := List Bool ⊕ RawEvalInput
private abbrev encEvalPlan : EvalPlan ↪ List Bool := encSum encBits SE.encLevelledEvalInput

private noncomputable def prepareEval (a : WrappedEvalInput) : EvalPlan :=
  if SE.paramsTestsPass a.1 then
    let evk := Encoding.dropDelimited a.2.1
    if evalKeyAccepted (a.1, evk) then
      .inr (a.1, evk, ⟨a.2.2.1.1, SE.schemeOfBoolean a.2.2.1.2⟩, a.2.2.2)
    else .inl (List.replicate (SE.levelledCiphertextWidth a.1) false)
  else .inl (clearWord a.2.2)

private theorem prepareEval_polyTime {p : Polynomial ℕ} (hp : SE.ParamTableTimed p) :
    ComputableInPolyTime prepareEval encWrappedEvalInput encEvalPlan := by
  let input := encWrappedEvalInput
  have ha := id' (encIn := input)
  have hn := ha.fst'
  have hevk := dropDelimited.comp ha.snd'.fst'
  have hkey := (evalKeyAccepted_polyTime hp).comp (hn.prod hevk)
  have hraw := hn.prod (hevk.prod ((SEClosed.schemeOfBoolean_polyTime.comp ha.snd'.snd'.fst').prod
    ha.snd'.snd'.snd'))
  have hzero := Main.zeros_polyTime ((wrapper_ciphertextWidth_polyTime hp).comp hn)
  have hinvalid := (sumInl encBits SE.encLevelledEvalInput).comp hzero
  have hvalid := (sumInr encBits SE.encLevelledEvalInput).comp hraw
  have hclear := (sumInl encBits SE.encLevelledEvalInput).comp (clearWord_polyTime.comp ha.snd'.snd')
  refine (ite' (SECircuit.paramTests_at_lambda.comp hn) (ite' hkey hvalid hinvalid) hclear).of_enc_eq ?_
  intro a
  rfl

private noncomputable def dispatchEval (clock : RawEvalInput → ProbComp (List Bool))
    (plan : EvalPlan) : ProbComp (List Bool) :=
  plan.elim pure clock

private theorem dispatchEval_ppt {clock : RawEvalInput → ProbComp (List Bool)}
    (h : IsPPTOn SE.encLevelledEvalInput encBits clock) :
    IsPPTOn encEvalPlan encBits (dispatchEval clock) := by
  have hpure := (snd encUnit encBits).isPPTOn
  have hclock := h.preprocess (snd encUnit SE.encLevelledEvalInput)
  exact (IsPPTOn.sumElimSnd hpure hclock).preprocess
    ((const () : ComputableInPolyTime (fun _ : EvalPlan => ()) encEvalPlan encUnit).prod id')

/-- On the accepted branch the exact evaluator runs under a clock in full input length.
The other two branches use the paper's constant word or the clear circuit evaluation. -/
theorem wrapper_evaluate_ppt {P : SE.PrimeSampler} {p : Polynomial ℕ}
    (hp : SE.LevelledEfficiencyBounds P p) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))) encBits
      (fun a => (SE.levelledScheme P).evaluate a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  obtain ⟨clock, hclock, hclockLaw⟩ := Main.timedOn_clock hp.2.2.2.2.2.2.1
    (g := fun x => (p.sum fun _ c => c) * (x + 1) ^ p.natDegree) (by fun_prop)
    (fun _ _ _ => Main.eval_le_poly_envelope p le_rfl)
  refine ((dispatchEval_ppt hclock).preprocess (prepareEval_polyTime hp.1)).congr ?_
  intro a
  change (dispatchEval clock (prepareEval a)).eval =
    (SE.DrawComp.run (SE.levelledEval a.1 (Encoding.dropDelimited a.2.1)
      ⟨a.2.2.1.1, SE.schemeOfBoolean a.2.2.1.2⟩ (a.2.2.2.map (List.take (SE.levelledPrefixWidth a.1))))).eval
  simp only [← SECircuit.levelledEval_take_prefix]
  by_cases ht : SE.paramsTestsPass a.1 = true
  · rw [prepareEval, ite_eq_left ht]
    by_cases hkey : evalKeyAccepted (a.1, Encoding.dropDelimited a.2.1) = true
    · rw [ite_eq_left hkey]
      exact hclockLaw () _ ((evalKeyAccepted_iff _ _).mp hkey)
    · rw [ite_eq_right hkey]
      have he : SE.readEvalKey (SE.params a.1) (Encoding.dropDelimited a.2.1) = none := by
        cases hk : SE.readEvalKey (SE.params a.1) (Encoding.dropDelimited a.2.1) with
        | none => rfl
        | some k => exact (hkey ((evalKeyAccepted_iff _ _).mpr ⟨k, hk⟩)).elim
      simp only [dispatchEval, Sum.elim_inl, SE.levelledEval, ht, ite_true, SE.levelledEvalAt, he,
        SE.levelledCiphertextWidth, eval_draw_pure, ProbComp.eval_pure]
  · simp only [prepareEval, ite_eq_right ht, dispatchEval, Sum.elim_inl, SE.levelledEval,
      eval_draw_pure, ProbComp.eval_pure, clearWord, SEClosed.schemeOfBoolean_eval]

end LevelledHE.Lib.SELevelled

end
