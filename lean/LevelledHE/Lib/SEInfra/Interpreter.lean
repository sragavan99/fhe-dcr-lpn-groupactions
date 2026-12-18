module

public import LevelledHE.Lib.SEInfra.InterpreterMachine
public import LevelledHE.Defs.SE.ChainSimulator
public import LevelledHE.Defs.SE.Cycle
import CslibFrontier.Computability.Circuit.Boolean.OpValue
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

public section

namespace LevelledHE.Lib.SEInfra

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open LevelledHE.SE

private def truthTable (f : Bool → Bool → Bool) : List Bool :=
  [f false false, f false true, f true false, f true true]

private theorem gateTruth_truthTable (f : Bool → Bool → Bool) (a b : Bool) :
    gateTruth a b (truthTable f) = f a b := by
  cases a <;> cases b <;> rfl

private def gateAdvice (g : Boolean.Op × List ℕ) : List Bool :=
  encGateAdvice (g.2.getD 0 0) (g.2.getD 1 0) (truthTable g.1.value)

private def outputAdvice (i : ℕ) : List Bool :=
  encGateAdvice i 0 (truthTable fun a _ => a)

private def booleanCircuitGates {n : ℕ} (C : BinaryBooleanCircuit n 1) : List (List Bool) :=
  C.code.1.map gateAdvice ++ [outputAdvice (C.outputs 0).toNat]

/-- Circuit advice contains the topologically ordered gates and one output-register lookup. -/
def booleanCircuitAdvice {n : ℕ} (C : BinaryBooleanCircuit n 1) : List Bool :=
  encList encBits (booleanCircuitGates C)

private theorem booleanCircuitGates_length {n : ℕ} (C : BinaryBooleanCircuit n 1) :
    (booleanCircuitGates C).length = C.size + 1 := by
  simp only [booleanCircuitGates, List.length_append, List.length_map, List.length_singleton]
  rw [Circuit.length_code_fst C]

private theorem getD_le_of_mem_lt {args : List ℕ} {b j : ℕ} (h : ∀ i ∈ args, i < b) :
    args.getD j 0 ≤ b := by
  by_cases hj : j < args.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact (h _ (List.getElem_mem hj)).le
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

private theorem validCircuitCode {n : ℕ} (C : BinaryBooleanCircuit n 1) :
    Program.IsCodeFrom Boolean.signature n 0 C.code.1 := by
  have h : (Circuit.ofCode n 1 C.code : Option (BinaryBooleanCircuit n 1)).isSome := by
    rw [Circuit.ofCode_code]
    rfl
  exact (Circuit.isSome_ofCode_iff.mp h).1

private theorem gateAdvice_length_all {n : ℕ} (C : BinaryBooleanCircuit n 1) (word : List Bool)
    (h : word ∈ booleanCircuitGates C) : word.length ≤ 6 * (n + C.size + 1) := by
  simp only [booleanCircuitGates, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨g, hg, rfl⟩ | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hr := ((validCircuitCode C).getElem i hi).2
    have hleft := getD_le_of_mem_lt (j := 0) hr
    have hright := getD_le_of_mem_lt (j := 1) hr
    rw [Circuit.length_code_fst] at hi
    simp only [gateAdvice, encGateAdvice, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply, truthTable, List.length_cons, List.length_nil]
    omega
  · have hout := (C.outputs 0).toNat_lt
    simp only [outputAdvice, encGateAdvice, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply, truthTable, List.length_cons, List.length_nil]
    omega

private theorem gateNext_evalCodeStep (s : GateTrace) (g : Boolean.Op × List ℕ)
    (hg : g.2.length = Boolean.signature.Arity g.1) :
    (gateNext (s, gateAdvice g)).2 = evalCodeStep Boolean.interpretation false (s.2, g) := by
  rcases g with ⟨op, args⟩
  simp only [gateNext, gateAdvice, readGateAdvice_encGateAdvice, evalCodeStep,
    gateTruth_truthTable]
  apply congrArg (fun b : Bool => s.2 ++ [b])
  rw [Boolean.Op.interpretation_eq_value op (fun i => args[i]?.elim false (s.2.getD · false))]
  change args.length = Boolean.signature.Arity op at hg
  apply Boolean.Op.value_congr op
  · intro h
    have hi : 0 < args.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
    rfl
  · intro h
    have hi : 1 < args.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
    rfl

private theorem gateFold_evalCode (gates : List (Boolean.Op × List ℕ)) (state : GateTrace)
    (h : ∀ g ∈ gates, g.2.length = Boolean.signature.Arity g.1) :
    ((gates.map gateAdvice).foldl (fun s g => gateNext (s, g)) state).2 =
      evalCode Boolean.interpretation false state.2 gates := by
  induction gates generalizing state with
  | nil => rfl
  | cons g gates ih =>
      simp only [List.map_cons, List.foldl_cons]
      change _ = evalCode Boolean.interpretation false
        (evalCodeStep Boolean.interpretation false (state.2, g)) gates
      rw [ih _ (fun next hn => h next (List.mem_cons_of_mem _ hn)),
        gateNext_evalCodeStep _ _ (h g List.mem_cons_self)]

/-- Correctness of the single advice interpreter for all tape-fixed Boolean circuits. -/
theorem booleanCircuitInterpreter_eval {n : ℕ} (ell : ℕ) (C : BinaryBooleanCircuit n 1)
    (word : List Bool) (hw : word.length = n) :
    ProbComp.eval (booleanCircuitInterpreter.atSize ell (booleanCircuitAdvice C) word) =
      PMF.pure (evalBooleanWord C word 0) := by
  rw [booleanCircuitAdvice, booleanCircuitInterpreter_eval_gates]
  congr 1
  have h : ∀ g ∈ C.code.1, g.2.length = Boolean.signature.Arity g.1 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    exact ((validCircuitCode C).getElem j hj).1
  have htrace := gateFold_evalCode C.code.1 (false, word) h
  simp only [runGateTrace, booleanCircuitGates, List.foldl_append, List.foldl_cons, List.foldl_nil,
    gateNext, outputAdvice, readGateAdvice_encGateAdvice, gateTruth_truthTable]
  change (((C.code.1.map gateAdvice).foldl (fun s g => gateNext (s, g)) (false, word)).2.getD
      (C.outputs 0).toNat false) = _
  rw [htrace]
  have heval := C.eval_eq_evalOutput (fun i => word.getD i.val false) 0
  have hword : List.ofFn (fun i : Fin n => word.getD i.val false) = word := by
    change List.ofFn (BitString.ofList n word) = word
    rw [BitString.ofFn_ofList_eq_take, ← hw, List.take_left' rfl]
  rw [hword] at heval
  exact heval.symm

/-- The advice and running time both have a concrete quadratic bound in the combined unary
parameter, input arity and gate count. The clock charges the final output lookup too. -/
theorem booleanCircuitInterpreter_quadratic {n : ℕ} (ell : ℕ) (C : BinaryBooleanCircuit n 1)
    (word : List Bool) (hw : word.length = n) :
    let s := 1 + ell + booleanCircuitSize C
    (booleanCircuitAdvice C).length ≤ 13 * s ^ 2 ∧
      booleanCircuitInterpreter.time ((ell, booleanCircuitAdvice C), word) ≤ 2 ^ 20 * s ^ 2 := by
  let s := 1 + ell + booleanCircuitSize C
  let gates := booleanCircuitGates C
  let b := 6 * s
  have hs : s = 1 + ell + n + C.size := by simp only [s, booleanCircuitSize]; omega
  have hg : gates.length = C.size + 1 := booleanCircuitGates_length C
  have hb (gate : List Bool) (hgate : gate ∈ gates) : gate.length ≤ b := by
    exact (gateAdvice_length_all C gate hgate).trans (by omega)
  have hlen := length_encList_le_mul encBits
    (show gates.length ≤ s by omega) (fun a ha => by simpa only [encBits_apply] using hb a ha)
  have hsq : s ≤ s ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hlen' : (encList encBits gates).length ≤ 13 * s ^ 2 := by
    exact hlen.trans (by dsimp only [b]; nlinarith only [hsq])
  refine ⟨hlen', ?_⟩
  have htime := booleanCircuitInterpreter_time_le ell word gates b hb
  have hmul : gates.length * (word.length + gates.length + b + 1) ≤ s * (8 * s) :=
    Nat.mul_le_mul (by omega) (by omega)
  apply htime.trans
  have hlinear : 1 + ell + word.length + gates.length ≤ 2 * s := by omega
  calc
    _ ≤ 32768 * (2 * s + 13 * s ^ 2 + s * (8 * s)) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hlinear hlen') hmul)
    _ ≤ 2 ^ 20 * s ^ 2 := by nlinarith only [hsq]

private theorem quadratic_le_interpreter_budget {R s : ℕ} (hR : 2 ^ 12 ≤ R)
    (hs : s ≤ 2 * R ^ 40) : 2 ^ 20 * s ^ 2 ≤ R ^ 128 := by
  have hC : 2 ^ 22 ≤ R ^ 48 := calc
    2 ^ 22 ≤ (2 ^ 12 : ℕ) ^ 48 := by decide
    _ ≤ R ^ 48 := Nat.pow_le_pow_left hR 48
  calc
    2 ^ 20 * s ^ 2 ≤ 2 ^ 20 * (2 * R ^ 40) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = 2 ^ 22 * R ^ 80 := by rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]; rfl
    _ ≤ R ^ 48 * R ^ 80 := Nat.mul_le_mul_right _ hC
    _ = R ^ 128 := by rw [← pow_add]

/-- Both coordinates of D1's interpreter budget hold on every input of the circuit width. -/
theorem booleanCircuitInterpreter_sizeAtMostOn {n : ℕ} (ell R : ℕ) (C : BinaryBooleanCircuit n 1)
    (hR : 2 ^ 12 ≤ R) (hs : 1 + ell + booleanCircuitSize C ≤ 2 * R ^ 40) :
    booleanCircuitInterpreter.SizeAtMostOn ell (booleanCircuitAdvice C)
      {word | word.length = n} (R ^ 128 : ℕ) := by
  constructor
  · have hword : (List.replicate n false).length = n := List.length_replicate
    have h := (booleanCircuitInterpreter_quadratic ell C _ hword).1
    have hs' : (booleanCircuitAdvice C).length ≤ 2 ^ 20 * (1 + ell + booleanCircuitSize C) ^ 2 :=
      h.trans (Nat.mul_le_mul_right _ (by decide))
    exact_mod_cast hs'.trans (quadratic_le_interpreter_budget hR hs)
  · intro word hw
    exact_mod_cast (booleanCircuitInterpreter_quadratic ell C word hw).2.trans
      (quadratic_le_interpreter_budget hR hs)

/-- The interpreter clause of `thm:se-security-quant`. The machine is chosen before any DDH
cutoff. For every circuit the advice and on-width running time separately satisfy the budget. -/
theorem exists_booleanCircuitInterpreter :
    ∃ A : AdvisedTest, ∀ (ell n R : ℕ) (C : BinaryBooleanCircuit n 1), 2 ^ 12 ≤ R →
      1 + ell + booleanCircuitSize C ≤ 2 * R ^ 40 →
      ∃ advice : List Bool,
        A.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
        ∀ word, word.length = n →
          ProbComp.eval (A.atSize ell advice word) = PMF.pure (evalBooleanWord C word 0) :=
  ⟨booleanCircuitInterpreter, fun ell _ R C hR hs =>
    ⟨booleanCircuitAdvice C, booleanCircuitInterpreter_sizeAtMostOn ell R C hR hs,
      booleanCircuitInterpreter_eval ell C⟩⟩

/-- The same advised machine realizes the cycle test on the same explicit budget. -/
theorem exists_cycleCircuitInterpreter :
    ∃ D : AdvisedTest, ∀ (ell n R : ℕ) (C : Circuit Boolean.signature n 1), 2 ^ 12 ≤ R →
      1 + ell + n + C.size ≤ 2 * R ^ 40 →
      ∃ advice : List Bool,
        D.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
        ∀ word, word.length = n →
          ProbComp.eval (D.atSize ell advice word) = ProbComp.eval (cycleCircuitTest C word) := by
  refine ⟨booleanCircuitInterpreter, fun ell n R C hR hs => ⟨booleanCircuitAdvice C, ?_, ?_⟩⟩
  · apply booleanCircuitInterpreter_sizeAtMostOn ell R C hR
    simpa only [booleanCircuitSize, Nat.add_assoc] using hs
  · intro word hw
    rw [booleanCircuitInterpreter_eval ell C word hw, cycleCircuitTest, ProbComp.eval_pure]
    rfl

end LevelledHE.Lib.SEInfra

end
