module

public import LevelledHE.Statements.lem_lanes
public import LevelledHE.Proofs.lem_hoeffding
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Proofs.lem_dec_circuit
public import LevelledHE.Proofs.lem_one_lane
public import LevelledHE.Lib.Lanes.Conditional
public import LevelledHE.Lib.Lanes.TransitionSupport
public import LevelledHE.Lib.Lanes.EvalOutput

/-! Proof of `lem_lanes`, adapted from the first version to the dictionary transition keys. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability Lib.Lanes

theorem lem_lanes : Statements.lem_lanes := by
  intro S hgen lam ht L keys hk _ ek hevk ℓ C hdepth μ cs _ henc
  have hs := keyDrawSupport_of_mem_keyGen S lam L ht keys ek hevk hk
  have hadm := ((lem_admissible S.alpha S.theta S.delta' lam).2 ht).1
  have hlocal (ι : ℕ) (hι : ι < L) (prev : Wire ℓ C.size → List ℕ)
      (hp : prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs ι))).support)
      (w : Wire ℓ C.size) (hw : IsNode C L w (ι + 1))
      (hg : ∀ w' ∈ operandWires C w (ι + 1),
        GoodBundle (ek.boundary.getD ι 0) (prev w') (wireValue C μ w')) :
      let lane := S.lane lam ek ι (nodeType C w (ι + 1)) ((operandWires C w (ι + 1)).map prev)
      let law := ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C ι prev w))
      let n := S.laneCount lam L C w (ι + 1)
      let N := ek.boundary.getD (ι + 1) 0
      let b := wireValue C μ w
      Pr[ProbComp.eval (DrawComp.run lane), {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b)}] ≤
        1 / 100 ∧
      Pr[law, {B | ¬ GoodBundle N B b}] ≤ Real.exp (-(n : ℝ) / 50) ∧
      Pr[law, {B | majorityBit (B.map (decodedBit N)) ≠ b}] ≤ Real.exp (-(n : ℝ) / 4) := by
    let lane := S.lane lam ek ι (nodeType C w (ι + 1)) ((operandWires C w (ι + 1)).map prev)
    let n := S.laneCount lam L C w (ι + 1)
    have hn : 1 ≤ n := by
      obtain ⟨e, he⟩ := laneCount_pow S lam L C w (ι + 1)
      change 1 ≤ S.laneCount lam L C w (ι + 1)
      rw [he]
      exact Nat.one_le_two_pow
    have hf := conditional_lane_failure_of_valid_transitions lem_hoeffding lem_dec_circuit lem_one_lane
      lem_paillier lem_samplers S hgen lam L ht keys ek hs C μ cs ι hι prev hp w hw hg (fun h hh => by
        obtain ⟨f, hf⟩ := hs.transition ι hι h hh
        exact drawTransition_valid lem_samplers lem_paillier (S.prm lam) hadm (hs.chain_modulus ι hι h)
          (hs.chain_modulus ι hι (h + 1)) hf)
    have hbd := bundle_tails lem_hoeffding (ProbComp.eval (DrawComp.run lane)) hn
      (ek.boundary.getD (ι + 1) 0) (wireValue C μ w) hf
    have hlaw : ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C ι prev w)) =
        (PMF.iid (ProbComp.eval (DrawComp.run lane)) n).map List.ofFn := eval_run_repeated n lane
    rw [← hlaw] at hbd
    exact ⟨hf, hbd⟩
  constructor
  · intro ι hι prev hp w hw hg
    refine ⟨fun B => ?_, hlocal ι hι prev hp w hw hg⟩
    exact eval_run_repeated_apply _ _ B
  · exact eval_error_of_tails lem_paillier lem_samplers S lam L ht keys hk ek hevk C hdepth μ cs henc
      (fun ι hι prev hp w hw hg => (hlocal ι hι prev hp w hw hg).2)

end LevelledHE

end
