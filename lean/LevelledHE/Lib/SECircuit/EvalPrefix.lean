module

public import LevelledHE.Defs.SE.LevelledMachines

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Circuits

private theorem getD_map_take {α : Type*} (cs : List (List α)) (n i : ℕ) :
    (cs.map (List.take n)).getD i [] = (cs.getD i []).take n := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> simp

private theorem pairOfWord_take (t : ℕ) (word : List Bool) :
    SE.pairOfWord t (word.take (8 * t)) = SE.pairOfWord t word := by
  have h : min (4 * t) (8 * t) = 4 * t := Nat.min_eq_left (by omega)
  have h' : min (4 * t) (8 * t - 4 * t) = 4 * t := Nat.min_eq_left (by omega)
  simp [SE.pairOfWord, List.drop_take, List.take_take, h, h']

private theorem initialBundles_take (p : SE.SchemeParams) (N : ℕ) {m : ℕ}
    (C : SE.SchemeCircuit m) (cs : List (List Bool)) :
    SE.initialBundles p N C (cs.map (List.take (8 * p.t))) = SE.initialBundles p N C cs := by
  funext w
  cases w <;> simp only [SE.initialBundles, getD_map_take, SE.readInputPair, pairOfWord_take]

private theorem evalHistory_take (lam : ℕ) (p : SE.SchemeParams) (key : SE.EvalKey)
    {m : ℕ} (C : SE.SchemeCircuit m) (cs : List (List Bool)) (i : ℕ) :
    SE.evalHistory lam p key C (cs.map (List.take (8 * p.t))) i =
      SE.evalHistory lam p key C cs i := by
  induction i with
  | zero => rw [SE.evalHistory, SE.evalHistory, initialBundles_take]
  | succ i ih => simp only [SE.evalHistory, ih]

/-- The short-exponent prefix law follows Part I's `eval_take_prefix` with two residue fields. -/
theorem levelledEval_take_prefix (lam : ℕ) (evk : List Bool)
    (C : Σ m, SE.SchemeCircuit m) (cs : List (List Bool)) :
    SE.levelledEval lam evk C cs = SE.levelledEval lam evk C
      (cs.map (List.take (SE.levelledPrefixWidth lam))) := by
  by_cases h : SE.paramsTestsPass lam
  · simp only [SE.levelledEval, SE.levelledPrefixWidth, ite_eq_left h]
    unfold SE.levelledEvalAt
    split
    · rfl
    · simp only [evalHistory_take]
  · have headD_take_one (c : List Bool) : (c.take 1).headD false = c.headD false := by
      cases c <;> rfl
    simp only [SE.levelledEval, SE.levelledPrefixWidth, ite_eq_right h, getD_map_take, headD_take_one]

end LevelledHE.Lib.SECircuit

end
