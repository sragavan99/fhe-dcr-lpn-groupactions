module

public import LevelledHE.Lib.SEInfraAlt.EvalLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Forall2

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open SEInfraAlt (SEEvalLayerInput drawEvalLayer drawEvalBundle layerBundleCount
  boundedEvalLane boundedEvalLane_range layerLaneInput)

private theorem drawEvalBundle_bounds {a : SEEvalLayerInput} {w n : ℕ} {B : List SE.Pair}
    (hB : B ∈ (drawEvalBundle a w).eval.support) (hn : a.normalCount ≤ n) (ho : a.outputCount ≤ n) :
    B.length ≤ n ∧ ∀ c ∈ B, SE.PairInRange (max 1 a.N) c := by
  cases hnode : a.row.getD w none with
  | none =>
    rw [drawEvalBundle, hnode, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hB
    subst B
    simp only [List.length_nil, Nat.zero_le, List.not_mem_nil, false_implies, implies_true, and_self]
  | some spec =>
    rw [drawEvalBundle, hnode, ProbComp.mem_support_mapM_iff] at hB
    have hcount : layerBundleCount a w ≤ n := by
      unfold layerBundleCount
      split
      · exact ho
      · exact hn
    refine ⟨(hB.length_eq.symm.trans List.length_range).le.trans hcount, ?_⟩
    intro c hc
    obtain ⟨_, _, hs⟩ := hB.flip.exists_mem_of_mem hc
    exact boundedEvalLane_range hs

private theorem pairEncoding_length_le {N n : ℕ} (hN : (encNat N).length ≤ n)
    {c : SE.Pair} (hc : SE.PairInRange (max 1 N) c) : (SE.encSEPair c).length ≤ 6 * (n + 1) + 1 := by
  have hm : (encNat (max 1 N)).length ≤ n + 1 := by
    by_cases h : 1 ≤ N
    · rw [max_eq_right h]
      exact hN.trans (Nat.le_add_right n 1)
    · rw [max_eq_left (by omega : N ≤ 1)]
      change 1 ≤ n + 1
      omega
  have hs := length_encNat_mul_le (max 1 N) (max 1 N)
  rw [← pow_two] at hs
  have h₁ := (length_encNat_mono hc.1.le).trans hs
  have h₂ := (length_encNat_mono hc.2.le).trans hs
  simp only [SE.encSEPair, length_encProd]
  omega

/-- A layer draws at most the advertised number of pairs at each scheduled wire.
The output encoding bound holds on every typed state, including synthetic states. -/
theorem drawEvalLayer_length_le {a : SEEvalLayerInput} {ys : List (List SE.Pair)} {n : ℕ}
    (hy : ys ∈ (drawEvalLayer a).eval.support) (hrow : a.row.length ≤ n)
    (hn : a.normalCount ≤ n) (ho : a.outputCount ≤ n) (hN : (encNat a.N).length ≤ n) :
    (SE.encPairLists ys).length ≤ n * (2 * (n * (2 * (6 * (n + 1) + 1) + 1)) + 1) := by
  rw [drawEvalLayer, ProbComp.mem_support_mapM_iff] at hy
  have hlen := (hy.length_eq.symm.trans List.length_range).le.trans hrow
  apply length_encList_le_mul (encList SE.encSEPair) hlen
  intro B hB
  obtain ⟨_, _, hs⟩ := hy.flip.exists_mem_of_mem hB
  obtain ⟨hlenB, hrange⟩ := drawEvalBundle_bounds hs hn ho
  exact length_encList_le_mul SE.encSEPair hlenB (fun c hc => pairEncoding_length_le hN (hrange c hc))

end LevelledHE.Lib.SELevelledAlt

end
