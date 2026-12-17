module

public import LevelledHE.Defs.SE.Levelled
public import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

/-- `lem:se-lanes`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
At a supported history with good operands, the next bundle has the product law of the
single-lane program, which always produces a valid lane and has error at most `1/100`.
Its two vote bounds and the final failure probability use the counts of the actual evaluator.
The final failure is zero at depth zero and bounded by the stated two-tail sum otherwise. -/
def lem_se_lanes : Prop :=
  ∀ (P : PrimeSampler) (lam L : ℕ), SE.SetupTests lam →
    let p := SE.params lam
    ∀ data : LevelledKeyData, data.WellFormed P lam L →
    let key := data.ek
    let keys := data.words p
    let x := fun i => data.exponents.getD (i * (p.Gamma + 1)) 0
    ∀ (m : ℕ) (C : SchemeCircuit m), schemeDepth C ≤ L →
    ∀ μ : Fin m → Bool,
    ∀ cs : List (List Bool), cs.length = m →
      (∀ i : Fin m, cs.getD i [] ∈
        (ProbComp.eval (SE.DrawComp.run (freshEnc lam keys.pk (μ i)))).support) →
    -- (a) and (b)
    (∀ i < L, ∀ w : Wire m C.size, isNode C L w (i + 1) = true →
      let joint := ProbComp.eval (SE.DrawComp.run (do
        let history ← evalHistory lam p key C cs i
        let next ← evalLayer lam p key C i (history.headD fun _ => [])
        pure (history, next w)))
      ∀ run : joint.support,
      let history := run.val.1
      let prev := history.headD (fun _ => [])
      let operands := SE.operandWires C w (i + 1)
      (∀ u ∈ operands, SE.GoodBundle key.N (x i) (prev u) (SE.wireValue C μ u)) →
      let law := (joint.filter {r | r.1 = history} ⟨run.val, rfl, run.property⟩).map Prod.snd
      let single := ProbComp.eval (SE.DrawComp.run (SE.lane p key i (SE.nodeType C w (i + 1))
        (operands.map prev)))
      let count := SE.laneCount lam p L C w (i + 1)
      let bit := SE.wireValue C μ w
      (∀ B : List Pair, law B =
        if B.length = count then (B.map single).prod else 0) ∧
      (∀ c ∈ single.support, ValidLane key.N (x (i + 1)) c) ∧
      Pr[single, {c | bitX key.N (x (i + 1)) c ≠ bit}] ≤ 1 / 100 ∧
      Pr[law, {B | ¬ SE.GoodBundle key.N (x (i + 1)) B bit}] ≤ Real.exp (-(count : ℝ) / 50) ∧
      Pr[law, {B | majorityBit (B.map (bitX key.N (x (i + 1)))) ≠ bit}] ≤
        Real.exp (-(count : ℝ) / 4)) ∧
    -- (c)
    (let failure := Pr[ProbComp.eval (SE.DrawComp.run (levelledEval lam keys.evk ⟨m, C⟩ cs)),
        {c | levelledDec lam keys.sk c ≠ C.eval schemeInterpretation μ 0}]
     let bound := (2 : ℝ) ^ L * Real.exp (-(LevelledHE.nuL lam L : ℝ) / 50) +
        Real.exp (-(p.nu : ℝ) / 4)
     (L = 0 → failure = 0) ∧
       (1 ≤ L → failure ≤ bound ∧ bound ≤ Real.exp (-81 * (p.v : ℝ) ^ 2)))

end LevelledHE.Statements

end
