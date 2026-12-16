module

public import LevelledHE.Lib.Lanes.SelectionCircuit
public import LevelledHE.Lib.Lanes.KeySupport
public import LevelledHE.Statements.lem_one_lane

/-! The single-lane failure bound from the selection and slot-run bounds. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits Cslib.Probability

/-- A lane on reachable, good operand bundles fails with probability at most one percent. -/
theorem conditional_lane_failure_of_valid_transitions
    (hoeffding : Statements.lem_hoeffding) (decCircuit : Statements.lem_dec_circuit)
    (oneLane : Statements.lem_one_lane) (paillier : Statements.lem_paillier)
    (samplers : Statements.lem_samplers)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    (lam L : ℕ) (ht : S.Tests lam) (keys : Keys) (ek : EvalKey)
    (hs : KeyDrawSupport S lam L keys ek)
    {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (μ : Fin ℓ → Bool) (cs : List (List Bool))
    (k : ℕ) (hk : k < L) (prev : Wire ℓ C.size → List ℕ)
    (hp : prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))).support)
    (w : Wire ℓ C.size) (hw : IsNode C L w (k + 1))
    (hg : ∀ u ∈ operandWires C w (k + 1),
      GoodBundle (ek.boundary.getD k 0) (prev u) (wireValue C μ u))
    (valid : ∀ h < (S.prm lam).Gamma, ∃ mask : Mask (S.tp lam),
      (⟨(layerTransition ek k h).toPublic (S.tp lam), mask⟩ : TransitionKey (S.tp lam)).Valid) :
    Pr[ProbComp.eval (DrawComp.run (S.lane lam ek k (nodeType C w (k + 1))
          ((operandWires C w (k + 1)).map prev))),
      {c | ¬ (IsUnit (c : ZMod (ek.boundary.getD (k + 1) 0 ^ 2)) ∧
        decodedBit (ek.boundary.getD (k + 1) 0) c = wireValue C μ w)}] ≤ 1 / 100 := by
  classical
  let P := S.prm lam
  let N := layerModulus S lam ek k
  let M := ek.boundary.getD k 0
  let out := ek.boundary.getD (k + 1) 0
  let ws := operandWires C w (k + 1)
  let b := wireValue C μ
  let inputs := ek.keyBits.getD k []
  let x := exponentWord P.t M
  let K : ℕ → TransitionKey (S.tp lam) := fun h =>
    ⟨(layerTransition ek k h).toPublic (S.tp lam),
      if h' : h < P.Gamma then (valid h h').choose else fun _ _ => 0⟩
  have hK (h : ℕ) (hh : h < P.Gamma) : (K h).Valid ∧ (K h).pub.N = N h ∧ (K h).pub.N' = N (h + 1) := by
    obtain ⟨f, hf⟩ := hs.transition k hk h hh
    refine ⟨?_, endpoints_of_mem_drawTransition hf⟩
    simpa only [K, dite_eq_left hh] using (valid h hh).choose_spec
  have hEnd : N P.Gamma = out := ite_eq_right (lt_irrefl _)
  have hbits := mem_drawKeyBits samplers paillier (show 64 ≤ P.t from ht.t_ge)
    (hs.chain_modulus k hk 0) (fun i => (decExpOne M).testBit i) (hs.key_bits k hk)
  let first := (ws.map prev).mapM fun B => (List.range 33).mapM fun _ => selectLane B
  let next := fun sel => laneRun (S.tp lam) P.Gamma (fun h => (K h).pub)
    (selectedCircuit S P.t M (nodeType C w (k + 1)) sel) inputs
  let p := ProbComp.eval (DrawComp.run first)
  let q := fun sel => ProbComp.eval (DrawComp.run (next sel))
  let A := {sel | ¬ OperandSelectionsGood M b ws sel}
  let E := {c : ℕ | ¬ (IsUnit (c : ZMod (out ^ 2)) ∧ decodedBit out c = b w)}
  have heval : ProbComp.eval (DrawComp.run (S.lane lam ek k (nodeType C w (k + 1)) (ws.map prev))) =
      p.bind q := by
    have hlist (sel : List (List ℕ)) :
        (sel.flatten : List (ZMod (M ^ 2))) = sel.flatten.map (fun (c : ℕ) => (c : ZMod (M ^ 2))) :=
      bind_pure_comp (m := List) (fun (c : ℕ) => (c : ZMod (M ^ 2))) sel.flatten
    simp only [eval_run_eq_evalWith, LevelledSetup.lane, OracleComp.evalWith_bind, p, q]
    have hmap (sel : List (List ℕ)) :
        (sel.flatten : List (ZMod ((ek.boundary.getD k 0) ^ 2))) =
          sel.flatten.map (fun (c : ℕ) => (c : ZMod ((ek.boundary.getD k 0) ^ 2))) := hlist sel
    simp only [hmap, List.map_map, Function.comp_def]
    rfl
  have hA := operand_selection_failure_le hoeffding M b ws prev
    (fun u hu => operand_bundle_length_pow S C lam L ek cs k prev hp w u hw hu) hg
  have hlen : ws.length ≤ 2 := by
    dsimp only [ws]
    cases w with
    | input i => simp [operandWires]
    | gate g =>
      by_cases h : layerOf C (.gate g) = k + 1 <;> simp [operandWires, h]
  have hδ : Pr[p, A] ≤ 2 / 1000 := hA.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by norm_num))
  have hq : ∀ sel ∈ p.support, sel ∉ A → Pr[q sel, E] ≤ 1 / 2048 := by
    intro sel _ hsel
    have hg' : OperandSelectionsGood M b ws sel := not_not.mp hsel
    obtain ⟨hWF, hdepth, hi, hwidth, hsize, hb⟩ :=
      selectedCircuit_spec decCircuit S hgen lam ht (hs.boundary_modulus k hk.le) C μ k w sel hg'
    have h := oneLane S.alpha S.theta S.delta' lam ht N K hK
      (selectedCircuit S P.t M (nodeType C w (k + 1)) sel) hWF hdepth hi hwidth hsize
      x inputs (exponentWord_length P.t M) hbits.1 (fun i hi' => by
        change EncryptsBit _ _ ((exponentWord P.t M).getD i false) _
        rw [exponentWord_getD P.t M i hi']
        exact hbits.2 i hi')
    have hEnd' : N (params S.alpha S.theta S.delta' lam).Gamma = out := hEnd
    have hb' : ((selectedCircuit S P.t M (nodeType C w (k + 1)) sel).valuesAt
        x (params S.alpha S.theta S.delta' lam).Gamma).getD 0 false = b w := hb
    rw [hEnd', hb'] at h
    exact h.le
  rw [heval]
  have hbind := prob_bind_le_add p q A E (by norm_num) hq
  exact hbind.trans (by linarith only [hδ])

end LevelledHE.Lib.Lanes

end
