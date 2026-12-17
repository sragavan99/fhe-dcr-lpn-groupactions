module

public import LevelledHE.Lib.SELevelled.Votes
public import LevelledHE.Defs.SE.LevelledLanes
import LevelledHE.Proofs.lem_se_dec_circuit
import CslibFrontier.Foundations.Data.List.GetD

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Lib.SELevelled

/-- Part I's `closedLaneCircuit_spec` with the decoder and key modulus of the SE scheme. -/
theorem laneCircuit_spec {lam : ℕ} (ht : SE.SetupTests lam)
    {N : ℕ} (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (ty : NodeType) (selected : List (List SE.Pair))
    (harity : selected.length = (match ty with | .nand => 2 | .ident => 1))
    (hselected : ∀ b ∈ selected, b.length = 33 ∧ ∀ c ∈ b, SE.PairInRange N c) :
    let p := SE.params lam
    let C := SE.laneCircuit p.t p.ell N ty selected
    C.levels = p.Gamma ∧ C.inputs = p.ell ∧ C.size ≤ p.H ∧
    C.Computes (NodeType.casesOn ty (SE.laneNandFn p.t p.ell N selected.flatten)
      (SE.laneIdentFn p.t p.ell N selected.flatten)) := by
  have hf : ∀ xs : List (List SE.Pair),
      (∀ b ∈ xs, b.length = 33) → xs.flatten.length = 33 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons b bs ih =>
      intro h
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      rw [h b List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      omega
  have hlen := hf selected (fun b hb => (hselected b hb).1)
  have hrange : ∀ c ∈ selected.flatten, SE.PairInRange N c := by
    intro c hc
    obtain ⟨b, hb, hcb⟩ := List.mem_flatten.mp hc
    exact (hselected b hb).2 c hcb
  have hgen := lem_se_dec_circuit.2
  cases ty
  · change selected.length = 2 at harity
    rw [harity] at hlen
    exact hgen.nand_spec lam ht N hN selected.flatten hlen hrange
  · change selected.length = 1 at harity
    rw [harity] at hlen
    exact hgen.ident_spec lam ht N hN selected.flatten hlen hrange

private theorem majority_33_eq_majorityBit (f : Fin 33 → Bool) :
    majority 33 f = majorityBit (List.ofFn f) := by
  apply Bool.eq_iff_iff.mpr
  rw [majority_eq_true_iff, majorityBit, decide_eq_true_eq, List.length_ofFn, List.count_ofFn]
  unfold BitString.weight
  omega

private theorem decSelector_getD (t ell : ℕ) (x : ℕ) :
    (fun i : Fin (4 * t) => (List.ofFn (SE.decSelector t ell
      (fun j => (List.ofFn (SE.truePoint (ell := ell) x)).getD j false))).getD i false) =
      SE.decSelector t ell (bitsOf ell x) := by
  have hbits : (fun j : Fin ell => (List.ofFn (SE.truePoint (ell := ell) x)).getD j false) =
      bitsOf ell x := by
    funext j
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    rfl
  rw [hbits]
  funext i
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

private theorem majority_selection {lam N x : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hx : x < 2 ^ (SE.params lam).ell) (b : Bool) (ys : List SE.Pair)
    (hys : SelectionGood N x b ys) :
    let p := SE.params lam
    majority 33 (fun i : Fin 33 => SE.decSE p.t p.ell N (ys.getD i (1, 1)) (bitsOf p.ell x)) = b := by
  classical
  let p := SE.params lam
  let vote := fun c => SE.decSE p.t p.ell N c (bitsOf p.ell x)
  have hp : (List.ofFn fun i : Fin 33 => vote (ys.getD i (1, 1))) = ys.map vote := by
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hys.1])
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map]
    exact congrArg vote (List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj))
  change majority 33 (fun i : Fin 33 => vote (ys.getD i (1, 1))) = b
  rw [majority_33_eq_majorityBit]
  rw [hp]
  apply Lib.Lanes.majorityBit_eq_of_filter ys vote (correctVote N x b) b
  · intro c hc
    have hgood : SE.CorrectLane N x c b := decide_eq_true_eq.mp hc
    obtain ⟨μ, hμ⟩ := hgood.1
    exact (lem_se_dec_circuit.1 lam ht N hN c x hμ.1 hx).1.trans hgood.2
  · have hlen := hys.1
    have hcount := hys.2
    omega

/-- SE version of Part I's `identFn_of_selection`, on any batch with a certified majority. -/
theorem laneIdentFn_of_selection {lam N x : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hx : x < 2 ^ (SE.params lam).ell) (b : Bool) (ys : List SE.Pair)
    (hys : SelectionGood N x b ys) :
    let p := SE.params lam
    SE.laneIdentFn p.t p.ell N ys (List.ofFn (SE.truePoint (ell := p.ell) x)) = b := by
  let p := SE.params lam
  have he (i : Fin 33) :
      (ys.map (SE.pairDecList p.t p.ell N)).getD i [] =
        SE.pairDecList p.t p.ell N (ys.getD i (1, 1)) :=
    List.getD_map_of_lt _ _ _ _ (by rw [hys.1]; exact i.isLt)
  change SE.laneIdentFn p.t p.ell N ys (List.ofFn (SE.truePoint (ell := p.ell) x)) = b
  simp only [SE.laneIdentFn, LevelledHE.laneIdentFn, he, decSelector_getD]
  exact majority_selection ht hN hx b ys hys

set_option maxHeartbeats 800000 in
/-- SE version of Part I's `nandFn_of_selections`, on the two in-order selection batches. -/
theorem laneNandFn_of_selections {lam N x : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hx : x < 2 ^ (SE.params lam).ell) (a b : Bool) (ys zs : List SE.Pair)
    (hy : SelectionGood N x a ys) (hz : SelectionGood N x b zs) :
    let p := SE.params lam
    SE.laneNandFn p.t p.ell N (ys ++ zs) (List.ofFn (SE.truePoint (ell := p.ell) x)) = !(a && b) := by
  let p := SE.params lam
  let f := SE.pairDecList p.t p.ell N
  have he (i : Fin 33) :
      ((ys.map f) ++ zs.map f).getD i [] = f (ys.getD i (1, 1)) := by
    have hi : (i : ℕ) < ys.length := hy.1.symm ▸ i.isLt
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_map] using hi)]
    exact List.getD_map_of_lt _ _ _ _ hi
  have hf (i : Fin 33) :
      ((ys.map f) ++ zs.map f).getD (33 + (i : ℕ)) [] = f (zs.getD i (1, 1)) := by
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hy.1]; omega),
      List.length_map, hy.1, Nat.add_sub_cancel_left]
    exact List.getD_map_of_lt _ _ _ _ (by rw [hz.1]; exact i.isLt)
  change SE.laneNandFn p.t p.ell N (ys ++ zs)
    (List.ofFn (SE.truePoint (ell := p.ell) x)) = !(a && b)
  dsimp only [f] at he hf
  simp only [SE.laneNandFn, LevelledHE.laneNandFn, List.map_append, he, hf, decSelector_getD]
  have ha := majority_selection ht hN hx a ys hy
  have hb := majority_selection ht hN hx b zs hz
  simpa only [SE.decSE] using congrArg₂ (fun y z : Bool => !(y && z)) ha hb

set_option maxHeartbeats 1000000 in
/-- Certified selections determine the output of either SE lane circuit. -/
theorem laneCircuit_valuesAt {lam N x : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hx : x < 2 ^ (SE.params lam).ell)
    {α : Type} (b : α → Bool) (ty : NodeType) (ws : List α) (sel : List (List SE.Pair))
    (hw : ws.length = (match ty with | .nand => 2 | .ident => 1))
    (hs : ∀ B ∈ sel, B.length = 33 ∧ ∀ c ∈ B, SE.PairInRange N c)
    (hsel : OperandSelectionsGood N x b ws sel) :
    let p := SE.params lam
    ((SE.laneCircuit p.t p.ell N ty sel).valuesAt
      (List.ofFn (SE.truePoint (ell := p.ell) x)) p.Gamma).getD 0 false =
      (match ty with
      | .nand => !((ws.map b).getD 0 false && (ws.map b).getD 1 false)
      | .ident => (ws.map b).getD 0 false) := by
  let p := SE.params lam
  let C := SE.laneCircuit p.t p.ell N ty sel
  let bits := List.ofFn (SE.truePoint (ell := p.ell) x)
  let f : List Bool → Bool := NodeType.casesOn ty (SE.laneNandFn p.t p.ell N sel.flatten)
    (SE.laneIdentFn p.t p.ell N sel.flatten)
  obtain ⟨hl, hi, _, _, _, he⟩ := laneCircuit_spec ht hN ty sel (hsel.1.trans hw) hs
  change C.levels = p.Gamma at hl
  change C.inputs = p.ell at hi
  change ∀ x : List Bool, x.length = C.inputs → C.valuesAt x C.levels = [f x] at he
  change (C.valuesAt bits p.Gamma).getD 0 false = _
  rw [← hl, he bits (List.length_ofFn.trans hi.symm)]
  change f bits = _
  cases ty
  · obtain ⟨w, v, rfl⟩ := List.length_eq_two.mp hw
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.mp hsel.1
    change SE.laneNandFn p.t p.ell N [A, B].flatten bits = !(b w && b v)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact laneNandFn_of_selections ht hN hx (b w) (b v) A B (hsel.2 0) (hsel.2 1)
  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hw
    obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp hsel.1
    change SE.laneIdentFn p.t p.ell N [A].flatten bits = b w
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact laneIdentFn_of_selection ht hN hx (b w) A (hsel.2 0)

end LevelledHE.Lib.SEClosed

end
