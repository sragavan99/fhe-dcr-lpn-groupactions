module

public import LevelledHE.Defs.Levelled

/-! Prefix invariance of the levelled evaluator on both setup branches (L32). -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib.Circuits

private theorem getD_map_take {α : Type*} (cs : List (List α)) (n i : ℕ) :
    (cs.map (List.take n)).getD i [] = (cs.getD i []).take n := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> simp

private theorem readInputResidue_take (t N : ℕ) (c : List Bool) :
    readInputResidue t N (c.take (4 * t)) = readInputResidue t N c := by
  simp [readInputResidue, List.take_take]

private theorem headD_take_one (c : List Bool) :
    (c.take 1).headD false = c.headD false := by
  cases c <;> rfl

private theorem evalLayers_take (S : LevelledSetup) (lam : ℕ) (ek : EvalKey)
    (L : ℕ) {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (cs : List (List Bool)) (k : ℕ) :
    S.evalLayers lam ek L C (cs.map (List.take (4 * (S.prm lam).t))) k =
      S.evalLayers lam ek L C cs k := by
  induction k with
  | zero =>
      simp only [LevelledSetup.evalLayers]
      congr 1
      funext w
      cases w <;> simp only [getD_map_take, readInputResidue_take]
  | succ k ih =>
      simp only [LevelledSetup.evalLayers, ih]

open Classical in
/-- Every branch of Eval uses only its designated ciphertext prefixes (L32). -/
theorem eval_take_prefix (S : LevelledSetup) (lam : ℕ) (evk : EvaluationKey)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    S.eval lam evk C cs =
      S.eval lam evk C (cs.map fun c => c.take (if S.Tests lam then 4 * (S.prm lam).t else 1)) := by
  by_cases h : S.Tests lam
  · cases evk with
    | empty | zero =>
        simp only [LevelledSetup.eval, ite_eq_left h]
    | key ek =>
        by_cases hzero : ek.boundary.length - 1 = 0
        · simp only [LevelledSetup.eval, ite_eq_left h, hzero, ite_true]
          cases outWire C.2 <;> simp only [getD_map_take, readInputResidue_take]
        · simp only [LevelledSetup.eval, ite_eq_left h, ite_eq_right hzero, evalLayers_take]
  · simp only [LevelledSetup.eval, ite_eq_right h, getD_map_take, headD_take_one]

end LevelledHE.Lib.Efficiency

end
