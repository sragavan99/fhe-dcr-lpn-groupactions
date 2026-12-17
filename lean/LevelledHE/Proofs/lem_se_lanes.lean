module

public import LevelledHE.Statements.lem_se_lanes
public import LevelledHE.Lib.SELevelled.LocalLane
public import LevelledHE.Lib.SELevelled.Output

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability
open Lib.SELevelled

private theorem node_bounds {lam L m : ℕ} {data : SE.LevelledKeyData} (ht : SE.SetupTests lam)
    (h : KeyDataFacts (SE.params lam) L data) (C : SE.SchemeCircuit m)
    (μ : Fin m → Bool) (cs : List (List Bool)) (i : ℕ) (hi : i < data.ek.L)
    (past : List (Wire m C.size → List SE.Pair))
    (hpast : past ∈ (SE.DrawComp.run (SE.evalHistory lam (SE.params lam) data.ek C cs i)).eval.support)
    (w : Wire m C.size) (hw : SE.isNode C data.ek.L w (i + 1) = true) :
    let p := SE.params lam
    let prev := past.headD (fun _ => [])
    let operands := SE.operandWires C w (i + 1)
    let x := fun k => data.exponents.getD (k * (p.Gamma + 1)) 0
    (∀ u ∈ operands, SE.GoodBundle data.ek.N (x i) (prev u) (SE.wireValue C μ u)) →
    let single := (SE.DrawComp.run
      (SE.lane p data.ek i (SE.nodeType C w (i + 1)) (operands.map prev))).eval
    let bundle := (SE.DrawComp.run (SE.nodeBundle lam p data.ek C i prev w)).eval
    let count := SE.laneCount lam p data.ek.L C w (i + 1)
    let bit := SE.wireValue C μ w
    (∀ c ∈ single.support, SE.ValidLane data.ek.N (x (i + 1)) c) ∧
    Pr[single, {c | SE.bitX data.ek.N (x (i + 1)) c ≠ bit}] ≤ 1 / 100 ∧
    Pr[bundle, {B | ¬ SE.GoodBundle data.ek.N (x (i + 1)) B bit}] ≤ Real.exp (-(count : ℝ) / 50) ∧
    Pr[bundle, {B | majorityBit (B.map (SE.bitX data.ek.N (x (i + 1)))) ≠ bit}] ≤
      Real.exp (-(count : ℝ) / 4) := by
  dsimp only
  intro hgood
  let prev := past.headD (fun _ => [])
  let ws := SE.operandWires C w (i + 1)
  have hpow (u : Wire m C.size) (hu : u ∈ ws) : ∃ j, (prev u).length = 2 ^ j :=
    operand_bundle_length_pow C lam data.ek cs i hpast w hw u hu
  have hrange (u : Wire m C.size) (hu : u ∈ ws) (c : SE.Pair) (hc : c ∈ prev u) :
      SE.PairInRange data.ek.N c :=
    range_history C lam data.ek h.keyModulus (Lib.SESecurity.one_lt_of_isModulus h.modulus)
      cs i hpast u (operand_isNode C hw hu) hc
  have hsingle := lane_error_of_good ht h i (h.depth ▸ hi) ws prev
    (SE.nodeType C w (i + 1)) (SE.wireValue C μ) (SE.wireValue C μ w)
    (wireValue_node C μ hw) (by
      rw [operand_arity C hw]
      cases SE.nodeType C w (i + 1) <;> rfl) hpow hrange hgood
  obtain ⟨hv, hf⟩ := hsingle
  refine ⟨hv, hf, ?_⟩
  rw [eval_nodeBundle]
  have hcount : 1 ≤ SE.laneCount lam (SE.params lam) data.ek.L C w (i + 1) := by
    obtain ⟨j, hj⟩ := laneCount_pow C lam data.ek w (i + 1)
    rw [hj]
    exact Nat.one_le_pow _ _ (by decide)
  exact bundle_tails _ _ _ _ hcount hv hf

theorem lem_se_lanes : Statements.lem_se_lanes := by
  intro P lam L ht p data hdata key keys x m C hd μ cs _ henc
  dsimp only
  have h := key_data_facts hdata
  have hstep : NodeTails C lam data.ek cs μ x := by
    intro i hi past hpast w hw hgood
    exact (node_bounds ht h C μ cs i hi past hpast w hw hgood).2.2
  constructor
  · intro i hi w hw
    have hi' : i < data.ek.L := h.depth.symm ▸ hi
    have hw' : SE.isNode C data.ek.L w (i + 1) = true := h.depth.symm ▸ hw
    intro run hgood
    obtain ⟨hpast, hlaw⟩ := conditioned_node C lam p data.ek cs i w hw' run
    rw [hlaw]
    refine ⟨fun B => ?_, ?_⟩
    · rw [eval_nodeBundle_apply, h.depth]
    · have htail := node_bounds ht h C μ cs i hi' run.val.1 hpast w hw' hgood
      simpa only [h.depth] using htail
  · obtain ⟨hzero, hpos⟩ := eval_output_error ht h C hd μ cs henc hstep
    exact ⟨hzero, fun hL => ⟨hpos hL, vote_bound lam L⟩⟩

end LevelledHE

end
