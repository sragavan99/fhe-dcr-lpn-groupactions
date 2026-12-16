module

public import LevelledHE.Lib.Closed.LaneCircuit
public import LevelledHE.Lib.Lanes.Selection
public import LevelledHE.Proofs.lem_decode_dq
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Lib.Slots.SlotPlaintext
public import CslibFrontier.Foundations.Data.List.GetD

/-! Decode selected operands using the adjusted closed decoder. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

open Cslib Cslib.Circuits Lib.Lanes

private theorem majority_33_eq_majorityBit (f : Fin 33 → Bool) :
    majority 33 f = majorityBit (List.ofFn f) := by
  apply Bool.eq_iff_iff.mpr
  rw [majority_eq_true_iff, majorityBit, decide_eq_true_eq, List.length_ofFn, List.count_ofFn]
  unfold BitString.weight
  omega

private theorem majority_selection {π : TransitionParams} {N : ℕ}
    (hdec : ∀ c : ℕ, IsUnit (c : ZMod (N ^ 2)) →
      dec π.t N (closedDecodePowers π.t N π.Q c) (exponentBits π N) = decodedBit N c) (b : Bool) (ys : List ℕ)
    (hg : SelectionGood N b ys) :
    majority 33 (fun i : Fin 33 => dec π.t N (closedDecodePowers π.t N π.Q (ys.getD i 0))
      (fun j => (List.ofFn (exponentBits π N)).getD j false)) = b := by
  let vote := fun c => dec π.t N (closedDecodePowers π.t N π.Q c) (fun j => (List.ofFn (exponentBits π N)).getD j false)
  have hmap : (List.ofFn fun i : Fin 33 => vote (ys.getD i 0)) = ys.map vote := by
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hg.1])
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hg.1 ▸ hi)]
  rw [majority_33_eq_majorityBit]
  change majorityBit (List.ofFn fun i : Fin 33 => vote (ys.getD i 0)) = b
  rw [hmap]
  apply majorityBit_eq_of_filter ys vote (certifiedVote N b) b
  · intro c hc
    obtain ⟨hunit, hbit⟩ := (certifiedVote_spec N b c).mp hc
    have hx : (fun j : Fin (4 * π.t) => (List.ofFn (exponentBits π N)).getD j false) =
        exponentBits π N := by
      funext j
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    exact (congrArg (dec π.t N (closedDecodePowers π.t N π.Q c)) hx).trans ((hdec c hunit).trans hbit)
  · have hlen := hg.1
    have hcount := hg.2
    omega

private theorem identFn_of_selection {π : TransitionParams} {N : ℕ}
    (hdec : ∀ c : ℕ, IsUnit (c : ZMod (N ^ 2)) →
      dec π.t N (closedDecodePowers π.t N π.Q c) (exponentBits π N) = decodedBit N c) (b : Bool) (ys : List ℕ)
    (hg : SelectionGood N b ys) :
    laneIdentFn π.t N (ys.map (closedDecodePowers π.t N π.Q)) (List.ofFn (exponentBits π N)) = b := by
  unfold laneIdentFn
  have he (i : Fin 33) :
      (ys.map (closedDecodePowers π.t N π.Q)).getD i [] = closedDecodePowers π.t N π.Q (ys.getD i 0) :=
    List.getD_map_of_lt _ _ _ _ (by rw [hg.1]; exact i.isLt)
  simp only [he]
  exact majority_selection hdec b ys hg

private theorem nandFn_of_selections {π : TransitionParams} {N : ℕ}
    (hdec : ∀ c : ℕ, IsUnit (c : ZMod (N ^ 2)) →
      dec π.t N (closedDecodePowers π.t N π.Q c) (exponentBits π N) = decodedBit N c) (a b : Bool) (ys zs : List ℕ)
    (hy : SelectionGood N a ys) (hz : SelectionGood N b zs) :
    laneNandFn π.t N ((ys ++ zs).map (closedDecodePowers π.t N π.Q)) (List.ofFn (exponentBits π N)) = !(a && b) := by
  unfold laneNandFn
  rw [List.map_append]
  have he (i : Fin 33) :
      ((ys.map (closedDecodePowers π.t N π.Q)) ++ zs.map (closedDecodePowers π.t N π.Q)).getD i [] =
        closedDecodePowers π.t N π.Q (ys.getD i 0) := by
    have hi : (i : ℕ) < ys.length := hy.1.symm ▸ i.isLt
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_map] using hi)]
    exact List.getD_map_of_lt _ _ _ _ hi
  have hf (i : Fin 33) :
      ((ys.map (closedDecodePowers π.t N π.Q)) ++ zs.map (closedDecodePowers π.t N π.Q)).getD (33 + (i : ℕ)) [] =
        closedDecodePowers π.t N π.Q (zs.getD i 0) := by
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hy.1]; omega),
      List.length_map, hy.1, Nat.add_sub_cancel_left]
    exact List.getD_map_of_lt _ _ _ _ (by rw [hz.1]; exact i.isLt)
  simp only [he, hf, majority_selection hdec a ys hy, majority_selection hdec b zs hz]

/-- On a unit operand, the adjusted decoder returns the closed key's plaintext bit. -/
theorem closedDecodePowers_dec (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed)
    (c : ℕ) (hu : IsUnit (c : ZMod (key.pub.N ^ 2))) :
    dec (S.tp lam).t key.pub.N (closedDecodePowers (S.tp lam).t key.pub.N (S.tp lam).Q c)
      (exponentBits (S.tp lam) key.pub.N) = decodedBit key.pub.N c := by
  have ht' : 3 ≤ (S.tp lam).t := (by decide : 3 ≤ 64).trans ht.t_ge
  obtain ⟨μ, hμ, _⟩ := (lem_paillier _ _ ht' hk.1.modulus).2.1 hu.unit
  have hplain : IsPlaintext key.pub.N (c : ZMod (key.pub.N ^ 2)) μ := hu.unit_spec ▸ hμ
  exact ((lem_decode_dq S.alpha S.theta S.delta' lam ht key hk c).2 μ hu hplain).2.2.2

/-- Certified selections fix the intended output of the Boolean lane. -/
theorem closedLaneCircuit_valuesAt (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed)
    {α : Type} (b : α → Bool) (ty : NodeType) (ws : List α) (sel : List (List ℕ))
    (hw : ws.length = (match ty with | .nand => 2 | .ident => 1))
    (hsel : OperandSelectionsGood key.pub.N b ws sel) :
    ((S.closedLaneCircuit lam key.pub.N ty sel).valuesAt
      (List.ofFn (exponentBits (S.tp lam) key.pub.N)) (S.prm lam).Gamma).getD 0 false =
      (match ty with
      | .nand => !((ws.map b).getD 0 false && (ws.map b).getD 1 false)
      | .ident => (ws.map b).getD 0 false) := by
  obtain ⟨hlevels, hinputs, _, _, _, hf⟩ :=
    closedLaneCircuit_spec S hgen lam key.pub.N ht.t_ge hk.1.modulus ty sel (hsel.1.trans hw)
      (fun B hB => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
        have hi' : i < ws.length := hsel.1 ▸ hi
        have h := (hsel.2 ⟨i, hi'⟩).1
        exact (List.getD_eq_getElem _ _ hi) ▸ h)
  rw [← hlevels, hf _ (List.length_ofFn.trans hinputs.symm)]
  cases ty
  · obtain ⟨w, v, rfl⟩ := List.length_eq_two.mp hw
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.mp hsel.1
    change laneNandFn _ _ ([A, B].flatten.map (closedDecodePowers (S.tp lam).t key.pub.N (S.tp lam).Q))
      (List.ofFn (exponentBits (S.tp lam) key.pub.N)) = !(b w && b v)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact nandFn_of_selections (closedDecodePowers_dec S lam ht key hk) (b w) (b v) A B
      (hsel.2 0) (hsel.2 1)
  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hw
    obtain ⟨A, rfl⟩ := List.length_eq_one_iff.mp hsel.1
    change laneIdentFn _ _ ([A].flatten.map (closedDecodePowers (S.tp lam).t key.pub.N (S.tp lam).Q))
      (List.ofFn (exponentBits (S.tp lam) key.pub.N)) = b w
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact identFn_of_selection (closedDecodePowers_dec S lam ht key hk) (b w) A (hsel.2 0)

end LevelledHE.Lib.Closed

end
