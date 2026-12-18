module

public import LevelledHE.Defs.SE.ChainSimulator
import LevelledHE.Lib.SEPairs.ReadLaws
import CslibFrontier.Probability.DDGTree.Rejection

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Probability SE

private def rangeSpec (w m : ℕ) : BlockRejectionSpec ℕ where
  width := w
  attempt bits :=
    let r := natOfBits (bits.take (Nat.clog 2 m))
    if r < m then some r else none

private theorem rangeSpec_decodeTrials {w m : ℕ} (hw : Nat.clog 2 m ≤ w) (n : ℕ)
    (bits : List Bool) :
    (rangeSpec w m).decodeTrials n bits =
      (List.range n).findSome? fun i =>
        let r := natOfBits ((bits.drop (i * w)).take (Nat.clog 2 m))
        if r < m then some r else none := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    rw [BlockRejectionSpec.decodeTrials_succ, List.range_succ_eq_map, List.findSome?_cons]
    simp only [rangeSpec, List.take_take, min_eq_left hw, Nat.zero_mul, List.drop_zero]
    by_cases hr : natOfBits (bits.take (Nat.clog 2 m)) < m
    · simp only [hr, ite_true]
    · simp only [hr, ite_false, List.findSome?_map]
      change (rangeSpec w m).decodeTrials n (bits.drop w) = _
      rw [ih]
      congr 1
      funext i
      simp only [Function.comp_apply, List.drop_drop, Nat.succ_mul, Nat.add_comm w (i * w)]

private theorem rangeSpec_singleLaw {w m : ℕ} (hw : Nat.clog 2 m ≤ w) :
    (rangeSpec w m).singleLaw =
      (ProbComp.eval (fairNumber (Nat.clog 2 m))).map fun r => if r < m then some r else none := by
  rw [fairNumber, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp,
    BlockRejectionSpec.singleLaw]
  rw [← BitString.uniformList_take hw, PMF.map_comp]
  rfl

private theorem rangeSpec_runTrials {w m : ℕ} (hw : Nat.clog 2 m ≤ w)
    [decGood : DecidablePred (fun r : ℕ => r < m)] (n : ℕ) :
    (rangeSpec w m).runTrials n =
      ProbComp.eval (OracleComp.retry (fun r : ℕ => r < m) (fairNumber (Nat.clog 2 m)) n) := by
  induction n with
  | zero => simp only [BlockRejectionSpec.runTrials_zero, OracleComp.retry_zero, ProbComp.eval_pure]
  | succ n ih =>
    rw [BlockRejectionSpec.runTrials_succ, rangeSpec_singleLaw hw, PMF.bind_map,
      OracleComp.retry_succ, ProbComp.eval_bind]
    congr 1
    funext r
    by_cases hr : r < m <;> simp only [Function.comp_apply, hr, ite_true, ite_false,
      ProbComp.eval_pure, ih]

private theorem eval_drawRange_retry (t m : ℕ) (hm : 2 ≤ m) :
    ProbComp.eval (SE.drawRange t m).run =
      (ProbComp.eval (OracleComp.retry (fun r : ℕ => r < m)
        (fairNumber (Nat.clog 2 m)) (t ^ 2))).map (fun o => o.getD 0) := by
  simp only [SEPairs.eval_seDraw, SE.drawRange, ite_eq_right (show ¬ m ≤ 1 by omega),
    SE.DrawComp.ofPartI, OracleComp.evalWith_substitute, LevelledHE.drawField,
    OracleComp.evalWith_bind, OracleComp.evalWith_query, OracleComp.evalWith_pure,
    SE.SamplerRequest.ofPartI, SE.SamplerRequest.sampler, LevelledHE.SamplerRequest.sampler,
    CappedSampler.run, PMF.map, Function.comp_def]
  have hdec : (SE.SamplerRequest.range t m).sampler.decGood = (fun a => Nat.decLt a m) :=
    Subsingleton.elim _ _
  rw [hdec]

/-- One uniformly random complete tape has exactly the capped range-draw law.
Each trial ignores its unused high bits, and both programs return zero on exhaustion. -/
theorem cappedRangeWithCoins_law (t m : ℕ) (hm : 2 ≤ m)
    (hwidth : m ≤ 2 ^ simWordWidth t) :
    (PMF.uniformOfFintype (Fin (cappedRangeCoinCount t) → Bool)).map
        (fun tape => cappedRangeWithCoins t m (List.ofFn tape)) =
      ProbComp.eval (SE.drawRange t m).run := by
  have hw : Nat.clog 2 m ≤ simWordWidth t :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hwidth
  rw [eval_drawRange_retry t m hm, ← rangeSpec_runTrials hw,
    BlockRejectionSpec.runTrials, BitString.uniformList, PMF.map_comp, PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (cappedRangeCoinCount t) → Bool)).map)
  funext tape
  change cappedRangeWithCoins t m (List.ofFn tape) =
    ((rangeSpec (simWordWidth t) m).decodeTrials (t ^ 2) (List.ofFn tape)).getD 0
  rw [rangeSpec_decodeTrials hw, cappedRangeWithCoins]

end LevelledHE.Lib.SEPairsAlt

end
