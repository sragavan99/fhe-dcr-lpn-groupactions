module

public import LevelledHE.Lib.ClosedMachineAlt.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

@[expose] public section

namespace LevelledHE.Lib.KDMAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open ClosedMachineAlt EfficiencyAlt
open Efficiency (drawRun_bind drawRun_mapM drawRun_pure)

/-- The integer case uses the sign as the inverse in `ZMod 0`. A natural `Q` therefore has
inverse zero when it is zero and inverse one otherwise. -/
private def exactAdjust (N Q c : ℕ) : ℕ :=
  if N = 0 then (if Q = 0 then 1 else c) else adjustCiphertext N Q c

private theorem exactAdjust_eq (N Q c : ℕ) :
    (exactAdjust N Q c : ZMod (N ^ 2)) = closedDecodeOperand N Q c := by
  by_cases hN : N = 0
  · subst N
    by_cases hQ : Q = 0
    · subst Q
      simp [exactAdjust, closedDecodeOperand, ZMod.inv_zero, ZMod.val_zero]
    · have hQ' : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
      have he : (((Q : ZMod 0)⁻¹).val) = 1 := by
        change (Int.sign (Q : ℤ)).natAbs = 1
        rw [Int.sign_eq_one_of_pos hQ']
        rfl
      simp [exactAdjust, closedDecodeOperand, hQ, he]
  · rw [exactAdjust, ite_eq_right hN, adjust_ciphertext_eq _ _ _ (Nat.pos_of_ne_zero hN)]

private def exactAdjustBundle (N Q : ℕ) (B : List ℕ) : List ℕ :=
  if B.isEmpty then [exactAdjust N Q 0] else B.map (exactAdjust N Q)

private theorem exactAdjust_polyTime {α : Type} {enc : α ↪ List Bool} {N Q c : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => exactAdjust (N a) (Q a) (c a)) enc encNat := by
  unfold exactAdjust
  simpa only [decide_eq_true_eq] using
    (hN.decide_eq' (const 0)).ite' ((hQ.decide_eq' (const 0)).ite' (const 1) hc)
      (adjust_ciphertext_polyTime hN hQ hc)

private theorem exactAdjustBundle_polyTime {α : Type} {enc : α ↪ List Bool}
    {N Q : α → ℕ} {B : α → List ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hB : ComputableInPolyTime B enc (encList encNat)) :
    ComputableInPolyTime (fun a => exactAdjustBundle (N a) (Q a) (B a)) enc (encList encNat) := by
  have he := (listIsEmpty' encNat).comp hB
  have hz := cons' (exactAdjust_polyTime hN hQ (const 0)) (const [])
  have hf := fst enc encNat
  have hmap := mapWithInput (f := fun a c => exactAdjust (N a) (Q a) c) hB
    (exactAdjust_polyTime (hN.comp hf) (hQ.comp hf) (snd enc encNat))
  exact he.ite' hz hmap

private noncomputable def exactPreparedInput (S : LevelledSetup) (a : ClosedLaneInput) (bits : List ℕ) : LaneInput :=
  { preparedClosedInput S a bits with
    operands := a.2.2.2.map (exactAdjustBundle a.2.1.N (S.paramTable a.1).Q) }

private theorem exactPreparedInput_of_pos (S : LevelledSetup) (a : ClosedLaneInput) (bits : List ℕ)
    (hN : 0 < a.2.1.N) :
    exactPreparedInput S a bits = preparedClosedInput S a bits := by
  unfold exactPreparedInput preparedClosedInput adjustOperands
  simp only [LaneInput.mk.injEq, true_and]
  apply List.map_congr_left
  intro B _
  have he : exactAdjust a.2.1.N (S.paramTable a.1).Q =
      adjustCiphertext a.2.1.N (S.paramTable a.1).Q := funext fun c => ite_eq_right hN.ne'
  simp only [exactAdjustBundle, adjustBundle, he]

private theorem exactPreparedInput_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ClosedLaneInput × List ℕ => exactPreparedInput S a.1 a.2)
      encClosedLaneWithBits encLaneInput := by
  have h := prepared_closed_input_polyTime S htable
  let ha := (id' (encIn := encClosedLaneWithBits)).fst'
  have hn := encLaneInput_modulus_polyTime h
  have hQ := encParamTable_Q_polyTime (htable.comp ha.fst')
  have hrows := ha.snd'.snd'.snd'
  let hf := fst encClosedLaneWithBits (encList encNat)
  have hrow := exactAdjustBundle_polyTime (hn.comp hf) (hQ.comp hf)
    (snd encClosedLaneWithBits (encList encNat))
  have hrows' := mapWithInput (f := fun a B => exactAdjustBundle a.1.2.1.N (S.paramTable a.1.1).Q B)
    hrows hrow
  exact encLaneInput_mk_polyTime (encLaneInput_lam_polyTime h) (encLaneInput_width_polyTime h)
    (encLaneInput_levels_polyTime h) hn (encLaneInput_transitions_polyTime h)
    (encLaneInput_keyBits_polyTime h) (encLaneInput_nand_polyTime h) hrows'

/-- The executable lane with the exact adjustment at every modulus. -/
@[no_expose] noncomputable def exactClosedLane (S : LevelledSetup) (a : ClosedLaneInput) : ProbComp ℕ := do
  let bits ← (drawDerivedBits (a.2.1.toPublic (S.tp a.1))).run
  preparedLane S (exactPreparedInput S a bits)

private theorem exactAdjusted_index (N Q : ℕ) (B : List ℕ) :
    selectIndex (exactAdjustBundle N Q B).length = selectIndex B.length := by
  cases B with
  | nil => rfl
  | cons a B => simp only [exactAdjustBundle, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_map]

private theorem exactAdjusted_getD (N Q : ℕ) (B : List ℕ) (i : ℕ)
    (hi : i < 2 ^ Nat.log 2 B.length) :
    (exactAdjustBundle N Q B).getD i 0 = exactAdjust N Q (B.getD i 0) := by
  cases B with
  | nil =>
    have hi' : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a B =>
    have hb : i < (a :: B).length := hi.trans_le (Nat.pow_log_le_self 2 (by simp))
    simp only [exactAdjustBundle, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact List.getD_map_of_lt _ _ _ _ hb

private theorem eval_select_exactAdjusted (N Q : ℕ) (B : List ℕ) :
    ProbComp.eval (selectLane (exactAdjustBundle N Q B)).run =
      (ProbComp.eval (selectLane B).run).map (exactAdjust N Q) := by
  simp only [selectLane, drawRun_bind, drawRun_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    exactAdjusted_index, PMF.map_bind, PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro i hi
  have hlt : i < 2 ^ Nat.log 2 B.length := by
    rw [PMF.mem_support_iff, selectIndex, Lib.Samplers.eval_run_drawBits,
      Sanity.Samplers.eval_fairNumber] at hi
    by_contra h
    exact hi (ite_eq_right h)
  rw [exactAdjusted_getD N Q B i hlt]

private theorem eval_mapM_map_eq {α β γ δ : Type}
    (f : α → ProbComp β) (g : γ → ProbComp δ) (x : α → γ) (y : β → δ)
    (h : ∀ a, ProbComp.eval (g (x a)) = (ProbComp.eval (f a)).map y) (xs : List α) :
    ProbComp.eval ((xs.map x).mapM g) =
      (ProbComp.eval (xs.mapM f)).map (List.map y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rw [h, PMF.bind_map]
    congr 1
    funext b
    rw [ih]
    simp only [Function.comp_apply, PMF.bind_map]
    rfl

private theorem eval_exactAdjusted_selections (N Q : ℕ) (B : List (List ℕ)) :
    ProbComp.eval (selectLaneRows (B.map (exactAdjustBundle N Q))).run =
      (ProbComp.eval (selectLaneRows B).run).map (List.map (List.map (exactAdjust N Q))) := by
  simp only [selectLaneRows, drawRun_mapM]
  apply eval_mapM_map_eq
  intro A
  have h := eval_mapM_map_eq (fun _ : ℕ => (selectLane A).run)
    (fun _ : ℕ => (selectLane (exactAdjustBundle N Q A)).run) id (exactAdjust N Q)
    (fun _ => eval_select_exactAdjusted N Q A) (List.range 33)
  simpa only [List.map_id] using h

private theorem exactPrepared_circuit (S : LevelledSetup) (a : ClosedLaneInput)
    (bits : List ℕ) (selected : List (List ℕ)) :
    laneGeneratedCircuit S (exactPreparedInput S a bits)
      (selected.map (List.map (exactAdjust a.2.1.N (S.tp a.1).Q))) =
      S.closedLaneCircuit a.1 a.2.1.N a.2.2.1 selected := by
  have h : laneSquareRows (exactPreparedInput S a bits)
      (selected.map (List.map (exactAdjust a.2.1.N (S.tp a.1).Q))) =
      selected.flatten.map (closedDecodePowers (S.tp a.1).t a.2.1.N (S.tp a.1).Q) := by
    simp only [laneSquareRows, ← List.map_flatten, List.bind_eq_flatMap]
    have hcast : ((selected.flatten.map (exactAdjust a.2.1.N (S.tp a.1).Q)).flatMap
        (fun c : ℕ => (pure (c : ZMod (a.2.1.N ^ 2)) : List (ZMod (a.2.1.N ^ 2))))) =
      (selected.flatten.map (exactAdjust a.2.1.N (S.tp a.1).Q)).map
        (fun c : ℕ => (c : ZMod (a.2.1.N ^ 2))) := List.flatMap_pure_eq_map _ _
    change ((selected.flatten.map (exactAdjust a.2.1.N (S.tp a.1).Q)).flatMap
        (fun c : ℕ => (pure (c : ZMod (a.2.1.N ^ 2)) : List (ZMod (a.2.1.N ^ 2))))).map
        (fun c => List.ofFn fun i : Fin (4 * (S.tp a.1).t) => squarings a.2.1.N c i) = _
    rw [hcast, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [closedDecodePowers, Function.comp_apply]
    rw [exactAdjust_eq]
  rw [laneGeneratedCircuit, h]
  cases ht : a.2.2.1 <;>
    simp only [exactPreparedInput, preparedClosedInput, nodeIsNand, ht, LevelledSetup.closedLaneCircuit,
      LevelledSetup.paramTable, LevelledSetup.tp, ite_true, Bool.false_eq_true, ite_false] <;> rfl

private theorem runSlots_key_prefix {π : TransitionParams} {keys keys' : ℕ → TransitionPublic π}
    (C : LeveledCircuit) (bits : List ℕ) (coins : ℕ → ℕ → SlotCoins π) (n : ℕ)
    (h : ∀ i < n, keys i = keys' i) :
    runSlots keys C bits coins n = runSlots keys' C bits coins n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runSlots, runSlots, h _ (Nat.lt_succ_self _), ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]

private theorem exactPrepared_run (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (C : LeveledCircuit) (bits : List ℕ) :
    laneRun (S.tp lam) (S.prm lam).Gamma
      (fun i => ((List.replicate (S.prm lam).Gamma d).getD i default).toPublic (S.tp lam)) C bits =
    laneRun (S.tp lam) (S.prm lam).Gamma (fun _ => d.toPublic (S.tp lam)) C bits := by
  unfold laneRun
  apply congrArg (fun f => drawRunCoins (S.tp lam) C >>= f)
  funext coins
  have he : ∀ i < (S.prm lam).Gamma,
      ((List.replicate (S.prm lam).Gamma d).getD i default).toPublic (S.tp lam) =
        d.toPublic (S.tp lam) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (List.length_replicate.symm ▸ hi), List.getElem_replicate]
  exact congrArg (fun B : List ℕ => (pure (B.getD 0 0) : DrawComp ℕ))
    (runSlots_key_prefix C bits coins _ he)

/-- The executable lane implements the exact capped law on every typed input. -/
theorem exactClosedLane_eval (S : LevelledSetup) (a : ClosedLaneInput) :
    (exactClosedLane S a).eval =
      (S.closedLane a.1 (a.2.1.toPublic (S.tp a.1)) a.2.2.1 a.2.2.2).run.eval := by
  unfold exactClosedLane LevelledSetup.closedLane LevelledSetup.closedLaneWithSelections
  simp only [drawRun_bind, ProbComp.eval_bind]
  let pub := a.2.1.toPublic (S.tp a.1)
  let D := ProbComp.eval (drawDerivedBits pub).run
  let A := ProbComp.eval (selectLaneRows a.2.2.2).run
  let f := fun selected bits =>
    ProbComp.eval (laneRun (S.tp a.1) (S.prm a.1).Gamma (fun _ => pub)
      (S.closedLaneCircuit a.1 pub.N a.2.2.1 selected) bits).run
  change D.bind (fun bits => ProbComp.eval (preparedLane S (exactPreparedInput S a bits))) =
    A.bind (fun selected => D.bind (f selected))
  rw [PMF.bind_comm A D f]
  congr 1
  funext bits
  unfold preparedLane
  simp only [drawRun_bind, ProbComp.eval_bind]
  change (ProbComp.eval (selectLaneRows
      (a.2.2.2.map (exactAdjustBundle a.2.1.N (S.tp a.1).Q))).run).bind _ = _
  rw [eval_exactAdjusted_selections, PMF.bind_map]
  congr 1
  funext selected
  simp only [Function.comp_apply, f]
  rw [exactPrepared_circuit S a bits selected]
  exact congrArg (fun p : DrawComp ℕ => p.run.eval)
    (exactPrepared_run S a.1 a.2.1 _ bits)

/-- Correcting the zero-modulus branch preserves a polynomial bound on supported lane inputs. -/
theorem exactClosedLane_tidy (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p q : Polynomial ℕ}
    (hbits : TidyTimedOn encClosedDerivedInput (encList encNat)
      (fun a : ClosedDerivedInput => (drawDerivedBits (a.2.toPublic (S.tp a.1))).run)
      (fun _ : Unit => {a | ClosedDerivedSupported S a})
      (fun _ a => p.eval (encClosedDerivedInput a).length))
    (hslot : TidyTimedOn encSlotDrawnInput encNat S.slotDrawn S.SlotDrawnSupported
      (fun _ a => q.eval (encSlotDrawnInput a).length)) :
    ∃ r : Polynomial ℕ, TidyTimedOn encClosedLaneInput encNat (exactClosedLane S)
      (fun _ : Unit => {a | ClosedLaneSupported S a}) (fun _ a => r.eval (encClosedLaneInput a).length) := by
  let encTail := encProd encClosedNodeType (encList (encList encNat))
  let encRest := encProd encTransitionData encTail
  let f := fun a : ClosedLaneInput => (a.1, a.2.1)
  let U : Unit → Set ClosedLaneInput := fun _ => {a | ClosedLaneSupported S a}
  have hf : ComputableInPolyTime f encClosedLaneInput encClosedDerivedInput :=
    (fst encUnary encRest).prod ((fst encTransitionData encTail).comp (snd encUnary encRest))
  obtain ⟨r, hdraw⟩ := hbits.preprocess_polytime (U := U) hf (fun _ _ ha => ha)
  obtain ⟨s, hpair⟩ := hdraw.pair (id' (encIn := encClosedLaneInput))
  have hp : TidyTimedOn encClosedLaneInput encClosedLaneWithBits
      (fun a => (fun bits => (a, bits)) <$> (drawDerivedBits (a.2.1.toPublic (S.tp a.1))).run) U
      (fun _ a => (s + r).eval (encClosedLaneInput a).length) := by
    simpa only [Polynomial.eval_add, f] using hpair
  obtain ⟨_, hprep⟩ := hp.map_polytime (exactPreparedInput_polyTime S htable)
  obtain ⟨_, hlane⟩ := prepared_lane_tidy_of_slot S hgen hslot
  obtain ⟨u, h⟩ := hprep.bind_polynomial hlane (fun _ a ha b hb => by
    simp only [ProbComp.eval_map, PMF.map_comp, PMF.mem_support_map_iff, Function.comp_apply] at hb
    obtain ⟨bits, hbits, rfl⟩ := hb
    rw [exactPreparedInput_of_pos S a bits (Lanes.modulus_pos ha.2.1.1)]
    exact prepared_closed_input_supported S a ha hbits)
  refine ⟨u, h.congr fun a => ?_⟩
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, exactClosedLane]
  rfl

end LevelledHE.Lib.KDMAlt

end
