module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleActionTime
public import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Prepare the ordinary Eval action stream or compute the result of an immediate branch. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/EvalSchedulePrepare.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.EvalScheduleAlt

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.EfficiencyAlt

abbrev EvalInput := ℕ × EvaluationKey × EvalCircuit × List (List Bool)
abbrev PositiveEvalInput := ℕ × EvalKey × EvalCircuit × List (List Bool)
abbrev encPositiveEvalInput : PositiveEvalInput ↪ List Bool :=
  encProd encUnary (encProd encEvalKey (encProd encNandCircuit (encList encBits)))

structure EvalActionPlan where
  lam : ℕ
  width : ℕ
  levels : ℕ
  count : ℕ
  output : ℕ
  key : EvalKey
  entry : EvalActionState
  actions : List EvalAction

enc_structure encEvalActionPlan : EvalActionPlan where
  lam : encUnary,
  width : encUnary,
  levels : encUnary,
  count : encUnary,
  output : encNat,
  key : encEvalKey,
  entry : encEvalActionState,
  actions : (encList encEvalAction)

inductive PreparedEval where
  | immediate (word : List Bool)
  | ordinary (plan : EvalActionPlan)

enc_inductive encPreparedEval : PreparedEval where
  | immediate : encBits
  | ordinary : encEvalActionPlan

/-- Read the real key's depth and prepare every action, in order. -/
noncomputable def preparePositiveEval (S : LevelledSetup) (a : PositiveEvalInput) : EvalActionPlan :=
  let (lam, ek, C, cs) := a
  let L := ek.boundary.length - 1
  let out := (outWire C.2).toNat
  let ν := (S.prm lam).nu
  ⟨lam, (S.prm lam).t, (S.prm lam).Gamma, ν, out, ek,
    ⟨initialWireBundles (S.prm lam).t (ek.boundary.getD 0 0) C.1 C.2.size cs, [], []⟩, evalActions ν (nuL lam L) L out (evalSchedule (L, C))⟩

def evalZeroLayer (width ν : ℕ) (ek : EvalKey) (C : EvalCircuit) (cs : List (List Bool)) :
    List Bool :=
  let w := (outWire C.2).toNat
  if w < C.1 then
    (List.replicate ν (readInputResidue width (ek.boundary.getD 0 0) (cs.getD w []))).flatMap
      (writeBits (4 * width))
  else List.replicate (4 * width * ν) false

def evalClear (C : EvalCircuit) (cs : List (List Bool)) : List Bool :=
  [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0]

open Classical in
/-- Test the setup before inspecting the evaluation key. Read the depth only for an ordinary key. -/
noncomputable def prepareEval (S : LevelledSetup) (a : EvalInput) : PreparedEval :=
  let (lam, evk, C, cs) := a
  if (S.paramTable lam).testsPass then
    let width := (S.prm lam).t
    let ν := (S.prm lam).nu
    match evk with
    | .key ek => if ek.boundary.length - 1 = 0 then .immediate (evalZeroLayer width ν ek C cs)
      else .ordinary (preparePositiveEval S (lam, ek, C, cs))
    | _ => .immediate (List.replicate (4 * width * ν) false)
  else .immediate (evalClear C cs)

def evalActionPlanFinish (p : EvalActionPlan) (s : EvalActionState) : List Bool :=
  writeOutputBundle (4 * p.width) p.count (s.previous.getD p.output [])

/-- Execute the serial actions, then read the output wire's bundle. -/
noncomputable def runEvalActionPlan (S : LevelledSetup) (p : EvalActionPlan) : ProbComp (List Bool) :=
  evalActionPlanFinish p <$>
    p.actions.foldlM (runEvalAction S p.lam p.width p.levels p.key) p.entry

noncomputable def runPreparedEval (S : LevelledSetup) : PreparedEval → ProbComp (List Bool)
  | .immediate word => pure word
  | .ordinary plan => runEvalActionPlan S plan

/-- Preprocessing, the serial machine loop and readout together have the exact Eval semantics. -/
theorem prepareEval_run_eq (S : LevelledSetup) (a : EvalInput) :
    runPreparedEval S (prepareEval S a) = (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run := by
  obtain ⟨lam, evk, C, cs⟩ := a
  rw [← evalBySchedule_eq]
  classical
  by_cases ht : S.Tests lam
  · have hpass : (S.paramTable lam).testsPass = true := by simp [LevelledSetup.paramTable, ht]
    simp only [prepareEval, hpass, ite_true, evalBySchedule, ite_eq_left ht]
    cases evk with
    | empty | zero => rfl
    | key ek =>
      by_cases hL : ek.boundary.length - 1 = 0
      · simp only [hL, ite_true, evalZeroLayer, runPreparedEval, Efficiency.drawRun_pure]
      · simp only [hL, ite_false, runPreparedEval, runEvalActionPlan, preparePositiveEval,
          Efficiency.drawRun_bind, Efficiency.drawRun_pure]
        have he := runEvalActions_eq S lam ek (ek.boundary.length - 1) (outWire C.2).toNat C.1
          C.2.size (evalSchedule (ek.boundary.length - 1, C)) cs
        change _ <$> (evalActions (S.prm lam).nu (nuL lam (ek.boundary.length - 1)) _ _ _).foldlM
          (runEvalAction S lam (S.paramTable lam).t (S.paramTable lam).Gamma ek) _ = _
        rw [← he, bind_pure_comp, Functor.map_map]
        have hout (p : EvalActionPlan) : evalActionPlanFinish p = fun s =>
            (List.ofFn fun i : Fin p.count => (s.previous.getD p.output []).getD i 0).flatMap
              (writeBits (4 * p.width)) :=
          funext fun s => writeOutputBundle_eq _ _ _
        rw [hout]
  · have hpass : (S.paramTable lam).testsPass = false := by simp [LevelledSetup.paramTable, ht]
    simp only [prepareEval, hpass, Bool.false_eq_true, ite_false, evalBySchedule, ite_eq_right ht,
      runPreparedEval, Efficiency.drawRun_pure, evalClear]

private theorem readEvalCircuit_polytime :
    ComputableInPolyTime (fun c : EvalCircuit => (c.1, c.2.code)) encNandCircuit
      (encProd encUnary (Circuit.encCode encNandOp)) := of_eq fun _ => rfl

private theorem outputWire_polytime :
    ComputableInPolyTime (fun c : EvalCircuit => (outWire c.2).toNat) encNandCircuit encNat := by
  refine (listGetDWithInput readEvalCircuit_polytime.snd'.snd' (const 0) 0).of_enc_eq fun c => ?_
  simp [Circuit.code, outWire]

private theorem gateCount_polytime :
    ComputableInPolyTime (fun c : EvalCircuit => c.2.size) encNandCircuit encUnary := by
  refine (length_list' readEvalCircuit_polytime.snd'.fst').of_enc_eq fun c => ?_
  rw [Circuit.length_code_fst]

private theorem layers_polytime :
    ComputableInPolyTime (fun ek : EvalKey => ek.boundary.length - 1) encEvalKey encUnary :=
  unary_sub' (length_list' (encEvalKey_boundary_polyTime id')) (const 1)

private theorem evalNu_polytime (S : LevelledSetup) :
    ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encUnary := by
  exact unary_pow_clog_const (unary_mul' (const 4096)
    (unary_add' ((unary_pow 2).comp Efficiency.unary_logLam) (const 1))) 2 2

private theorem evalNuInternal_polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ => nuL p.1 p.2) (encProd encUnary encUnary) encUnary := by
  have hl := fst encUnary encUnary
  have hL := snd encUnary encUnary
  exact unary_pow_clog_const (unary_mul' (const 4096) (unary_add'
    (unary_add' hL ((unary_pow 2).comp (Efficiency.unary_logLam.comp hl))) (const 1))) 2 2

private theorem evalGamma_polytime : ComputableInPolyTime paramΓ encUnary encUnary := by
  have hi := unary_mul' (const 64) (unary_add' id' (const 1))
  have hlog := (unary_clog_const 2).comp hi
  exact unary_add' (unary_mul' (const 9) ((unary_pow 3).comp hlog)) (const 1)

private theorem preparePositiveEval_polytime (S : LevelledSetup)
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (preparePositiveEval S) encPositiveEvalInput encEvalActionPlan := by
  let eC := encProd encNandCircuit (encList encBits)
  let eR := encProd encEvalKey eC
  have hlam := fst encUnary eR
  have hrest := snd encUnary eR
  have hkey := hrest.fst'
  have hc := hrest.snd'.fst'
  have hcs := hrest.snd'.snd'
  have hn := readEvalCircuit_polytime.fst'.comp hc
  have hg := gateCount_polytime.comp hc
  have hL := layers_polytime.comp hkey
  have hOut := outputWire_polytime.comp hc
  have hwidth := (Efficiency.unary_t_at_lambda S hTable).comp hlam
  have hmod := listGetDWithInput (encEvalKey_boundary_polyTime hkey) (const 0) 0
  have hlevels := evalGamma_polytime.comp hwidth
  have hnu := (evalNu_polytime S).comp hlam
  have hni := evalNuInternal_polytime.comp (hlam.prod hL)
  have hRows := evalSchedule_polytime.comp (hL.prod hc)
  have hActions := evalActions_polytime hnu hni hL hOut hRows
  have hEntry := encEvalActionState_mk_polyTime (initialWireBundles_polytime hwidth hmod hn hg hcs)
    (const []) (const [])
  exact encEvalActionPlan_mk_polyTime hlam hwidth hlevels hnu hOut hkey hEntry hActions

private theorem clearEval_polytime : ComputableInPolyTime
    (fun p : EvalCircuit × List (List Bool) => evalClear p.1 p.2)
      (encProd encNandCircuit (encList encBits)) encBits := by
  let ein := encProd encNandCircuit (encList encBits)
  have hc := fst encNandCircuit (encList encBits)
  have hcs := snd encNandCircuit (encList encBits)
  have hn := readEvalCircuit_polytime.fst'.comp hc
  have hg := readEvalCircuit_polytime.snd'.fst'.comp hc
  have ho := outputWire_polytime.comp hc
  have hwords := listGetDWithInput (hcs.comp (fst ein encUnary)) (snd ein encUnary) []
  have hHead : ComputableInPolyTime
      (fun p : (EvalCircuit × List (List Bool)) × ℕ => (p.1.2.getD p.2 []).headD false)
      (encProd ein encUnary) encBool :=
    (bitsGetDWithInput hwords (const 0) false).of_enc_eq fun p => by
      simp only [Function.comp_apply]
      cases p.1.2.getD p.2 [] <;> rfl
  have hx := mapWithInput (f := fun p i => (p.2.getD i []).headD false) (range.comp hn) hHead
  have h := Circuits.computableInPolyTime_evalOutput nandInterpretation false hx hg ho
  refine ((of_finite (encIn := encBool) (encOut := encBits) (fun b : Bool => [b])).comp h).of_enc_eq fun p => ?_
  have hreindex : (List.finRange p.1.1).map Fin.val = List.range p.1.1 :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  simp only [evalClear, Function.comp_apply]
  rw [Circuit.eval_eq_getD p.1.2 nandInterpretation false]
  simp only [List.ofFn_eq_map, ← hreindex, List.map_map, outWire]
  rfl

private theorem zeroEval_polytime {α : Type} {enc : α ↪ List Bool}
    {width count : α → ℕ} {key : α → EvalKey} {c : α → EvalCircuit} {cs : α → List (List Bool)}
    (hw : ComputableInPolyTime width enc encUnary) (hn : ComputableInPolyTime count enc encUnary)
    (hk : ComputableInPolyTime key enc encEvalKey) (hc : ComputableInPolyTime c enc encNandCircuit)
    (hcs : ComputableInPolyTime cs enc (encList encBits)) :
    ComputableInPolyTime (fun a => evalZeroLayer (width a) (count a) (key a) (c a) (cs a))
      enc encBits := by
  have hOut := outputWire_polytime.comp hc
  have hArity := unary_to_binary.comp (readEvalCircuit_polytime.fst'.comp hc)
  have hGuard := binary_lt' hOut hArity
  have hWidth := unary_mul' (const 4) hw
  have hword := listGetD_binary (encA := encBits) [] hcs hOut
  have hC := readCiphertext_polytime.comp (bitsTakeWithInput hword hWidth)
  have hM := listGetDWithInput (encEvalKey_boundary_polyTime hk) (const 0) 0
  have hResidue := binary_mod' hC (binary_mul' hM hM)
  have hWrite := writeCiphertext_polytime hWidth hResidue
  have hRepeats := bitsFlatten (replicate hn hWrite)
  have hZeros := (bitsReplicate false).comp (unary_mul' hWidth hn)
  refine (ite_decide hGuard hRepeats hZeros).of_enc_eq fun a => ?_
  by_cases h : (outWire (c a).2).toNat < (c a).1
  · simp only [evalZeroLayer, readInputResidue, Function.comp_apply, h, ite_true, pow_two, ← List.map_replicate,
      List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  · simp [evalZeroLayer, h]

/-- All Eval branch preparation uses one deterministic machine, given the parameter-table machine. -/
theorem prepareEval_polytime (S : LevelledSetup)
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (prepareEval S) encEvalInput encPreparedEval := by
  let eC := encProd encNandCircuit (encList encBits)
  let eR := encProd encEvaluationKey eC
  have hlam := fst encUnary eR
  have hr := snd encUnary eR
  have hTableA := hTable.comp hlam
  have hGuard := encParamTable_testsPass_polyTime hTableA
  have hw := (Efficiency.unary_t_at_lambda S hTable).comp hlam
  have hn := (evalNu_polytime S).comp hlam
  have hZero := encPreparedEval_immediate_polyTime
    ((bitsReplicate false).comp (unary_mul' (unary_mul' (const 4) hw) hn))
  have hE := hr.fst'
  have hClear := encPreparedEval_immediate_polyTime (clearEval_polytime.comp hr.snd')
  have hp := fst encEvalInput encEvalKey
  have hk := snd encEvalInput encEvalKey
  have hZeroDepth := decide_eq' (layers_polytime.comp hk) (const 0)
  have hAtZero := encPreparedEval_immediate_polyTime
    (zeroEval_polytime (hw.comp hp) (hn.comp hp) hk (hr.snd'.fst'.comp hp) (hr.snd'.snd'.comp hp))
  have hPlan := encPreparedEval_ordinary_polyTime ((preparePositiveEval_polytime S hTable).comp
    ((hlam.comp hp).prod (hk.prod (hr.snd'.comp hp))))
  have hAtKey := ite_decide hZeroDepth hAtZero hPlan
  have hZeroBranch := hZero.comp (fst encEvalInput encUnit)
  have hSetupPass := (encEvaluationKey_elim_polyTime hZeroBranch hZeroBranch hAtKey).comp (id'.prod hE)
  refine (ite hGuard hSetupPass hClear).of_enc_eq fun a => ?_
  cases h : (S.paramTable a.1).testsPass <;> simp only [prepareEval, Function.comp_apply, h, ↓reduceIte, Bool.false_eq_true]
  cases a.2.1 <;> rfl

/-- Write the final action state's output with the originally requested number of lanes. -/
theorem evalActionPlanFinish_polytime : ComputableInPolyTime
    (fun p : EvalActionPlan × EvalActionState => evalActionPlanFinish p.1 p.2)
    (encProd encEvalActionPlan encEvalActionState) encBits := by
  have hp := fst encEvalActionPlan encEvalActionState
  have hs := snd encEvalActionPlan encEvalActionState
  have hw := unary_mul' (const 4) (encEvalActionPlan_width_polyTime hp)
  have hn := encEvalActionPlan_count_polyTime hp
  have hvals := listGetD_binary (encA := encList encNat) [] (encEvalActionState_previous_polyTime hs)
    (encEvalActionPlan_output_polyTime hp)
  exact writeOutputBundle_polytime hw hn hvals

end LevelledHE.Lib.EvalScheduleAlt

end
