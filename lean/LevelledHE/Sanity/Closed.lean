module

public import LevelledHE.Defs.Closed
public import LevelledHE.Sanity.AppCircuit
public import LevelledHE.Sanity.Params
public import LevelledHE.Sanity.Transition
public import LevelledHE.Statements.lem_closed_correct

/-! Checks of the closed scheme's key shape, adjusted decoding, bundle framing and gate schedule. -/

@[expose] public section

namespace LevelledHE.Sanity.Closed

open Cslib Cslib.Circuits Cslib.Probability MvPolynomial

def bitParams : TransitionParams :=
  { t := 1, Kstar := 0, T := 0, w := fun _ => 0, P := {}, R := {},
    d := fun _ => 0, W := fun _ => 1 }

private theorem bit_dictionary : dictionary bitParams = {∅} := by decide

private theorem bit_fields : rList bitParams = [] := by simp [rList, bitParams]

theorem self_transition {π : TransitionParams} (k : TransitionKey π) (h : k.Valid) :
    k.IsClosed ↔ k.pub.N' = k.pub.N := ⟨And.right, fun he => ⟨h, he⟩⟩

theorem evaluation_key_tags :
    encClosedEvaluationKey bitParams .empty = [] ∧
    encClosedEvaluationKey bitParams .zero = [false] := ⟨rfl, rfl⟩

/-- The transition payload contains one modulus and the monomial residues in their given order. -/
theorem transition_payload :
    encClosedTransitionData bitParams ⟨3, 7, [], [], [5, 4]⟩ =
      writeBits 4 3 ++ writeBits 4 5 ++ writeBits 4 4 := by
  simp only [encClosedTransitionData, bit_fields]
  rfl

theorem evaluation_key_payload :
    encClosedEvaluationKey bitParams (.key ⟨3, 7, [], [], [5, 4]⟩) =
      writeBits 4 3 ++ writeBits 4 5 ++ writeBits 4 4 := transition_payload

theorem public_part :
    encClosedPublicPart bitParams (.modulus 3, .key ⟨3, 7, [], [], [5]⟩) =
      writeBits 4 3 ++ writeBits 4 3 ++ writeBits 4 5 := by
  simp only [encClosedPublicPart, encClosedEvaluationKey, encClosedTransitionData, bit_fields]
  rfl

theorem view_width : closedViewWidth bitParams = 16 := by
  rw [closedViewWidth, numMonomials, bit_dictionary, bit_fields]
  decide

theorem view_framing :
    encClosedView bitParams ⟨.modulus 3, .zero, [true]⟩ =
      writeBits 4 3 ++ [false, true] ++ List.replicate 10 false := by
  rw [encClosedView, view_width]
  rfl

private theorem adjustment_power : (((2 : ZMod 5)⁻¹).val) = 3 := by
  rw [ZMod.inv_eq_of_mul_eq_one _ _ 3 (by decide)]
  rfl

theorem adjusted_operand : closedDecodeOperand 5 2 6 = (16 : ZMod (5 ^ 2)) := by
  unfold closedDecodeOperand
  change (6 : ZMod (5 ^ 2)) ^ (((2 : ZMod 5)⁻¹).val) = _
  rw [adjustment_power]
  decide

theorem adjusted_powers : closedDecodePowers 1 5 2 6 = [16, 6, 11, 21] := by
  unfold closedDecodePowers
  rw [adjusted_operand]
  decide

theorem nonunit_powers : closedDecodePowers 1 5 2 5 = [0, 0, 0, 0] := by
  have h : closedDecodeOperand 5 2 5 = 0 := by
    unfold closedDecodeOperand
    change (5 : ZMod (5 ^ 2)) ^ (((2 : ZMod 5)⁻¹).val) = 0
    rw [adjustment_power]
    decide
  unfold closedDecodePowers
  rw [h]
  decide

def bitPublic : TransitionPublic bitParams :=
  { N := 5, N' := 5, A := fun _ _ _ => 0, y := fun _ i => if i.val = 1 then 1 else 2,
    monomials := fun _ => 6 }

/-- The first two rows give distinct centred read values at the same Boolean point. -/
theorem standard_basis_read :
    boolEval (indicatorPoint ∅) (derivedBitRead bitPublic ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩)) = -1 ∧
    boolEval (indicatorPoint ∅) (derivedBitRead bitPublic ⟨1, by decide⟩ (fun _ => ⟨0, by decide⟩)) = 1 := by
  have h : (Finset.univ : Finset (Var bitParams)) = ∅ := by decide
  simp only [derivedBitRead, Sanity.Transition.boolEval_liftedRead, h, Finset.sum_empty, add_zero]
  decide

/-- On the one-term dictionary, the half-turn factor is two and the result is `6² mod 25`. -/
theorem derived_half_turn :
    derivedBit bitPublic ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) = 1 ∧ derivedBit bitPublic ⟨1, by decide⟩ (fun _ => ⟨0, by decide⟩) = 11 := by
  simp only [derivedBit, evalMonomials, derivedBitPolynomial, dictionaryPoly, bit_dictionary,
    Finset.prod_singleton, Finset.sum_singleton, Finset.sum_empty, mobiusCoeff, Finset.powerset_empty,
    Finset.sdiff_self, Finset.card_empty, pow_zero, one_mul, standard_basis_read,
    monomialOf, Finset.prod_empty, mul_one, coeff_C, ite_true]
  decide

private def indicatorParams : TransitionParams :=
  { bitParams with R := {3}, d := fun _ => 1, w := fun _ => 1 }

private def bitZ1 : Var indicatorParams := ⟨(3, 0, 1), by decide⟩
private def bitZ2 : Var indicatorParams := ⟨(3, 0, 2), by decide⟩

private def indicatorPublic : TransitionPublic indicatorParams where
  N := 5
  N' := 5
  A _ i _ := if i.val = 0 then 1 else 0
  y _ _ := 0
  monomials I := if I = ∅ then 6 else if I = {bitZ1} then 2 else 3

private abbrev firstRow : Fin (4 * indicatorParams.t) := ⟨0, by decide⟩
private def liftOnes : ReadCoins indicatorParams 3 := fun _ => 1

private theorem indicator_dictionary : dictionary indicatorParams = {∅, {bitZ1}, {bitZ2}} := by
  decide

private theorem indicator_read (I : Finset (Var indicatorParams)) :
    boolEval (indicatorPoint I) (derivedBitRead indicatorPublic firstRow liftOnes) =
      (if bitZ2 ∈ I then 1 else 0) - (if bitZ1 ∈ I then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Var indicatorParams)) = {bitZ1, bitZ2} := by decide
  rw [derivedBitRead, Sanity.Transition.boolEval_liftedRead, huniv]
  set ω : Fin (4 * indicatorParams.t) → ZMod 3 := fun j => if j = firstRow then 1 else 0
  have hconst : (ω ⬝ᵥ indicatorPublic.y 3).valMinAbs = 0 := by decide
  have h1 : liftCoeff 3 (kappa indicatorPublic 3 ω bitZ1 rfl) (liftOnes bitZ1) = -1 := by decide
  have h2 : liftCoeff 3 (kappa indicatorPublic 3 ω bitZ2 rfl) (liftOnes bitZ2) = 1 := by decide
  simp only [hconst,
    Finset.sum_insert (by decide : bitZ1 ∉ ({bitZ2} : Finset _)), Finset.sum_singleton,
    (show bitZ1.r = 3 from rfl), (show bitZ2.r = 3 from rfl), dite_true, h1, h2,
    indicatorPoint, decide_eq_true_eq, zero_add]
  split <;> split <;> decide

private theorem indicator_polynomial :
    derivedBitPolynomial indicatorPublic firstRow liftOnes = X bitZ2 := by
  let F := fun z => residueValue 3 1 1 (boolEval z (derivedBitRead indicatorPublic firstRow liftOnes))
  have h0 : mobiusCoeff F ∅ = 0 := by
    simp only [F, mobiusCoeff, Finset.powerset_empty, Finset.sum_singleton, indicator_read]
    decide
  have h1 : mobiusCoeff F {bitZ1} = 0 := by
    rw [mobiusCoeff, show ({bitZ1} : Finset (Var indicatorParams)).powerset = {∅, {bitZ1}} by decide,
      Finset.sum_insert (by decide : (∅ : Finset (Var indicatorParams)) ∉ {{bitZ1}}),
      Finset.sum_singleton]
    simp only [F, indicator_read]
    decide
  have h2 : mobiusCoeff F {bitZ2} = 1 := by
    rw [mobiusCoeff, show ({bitZ2} : Finset (Var indicatorParams)).powerset = {∅, {bitZ2}} by decide,
      Finset.sum_insert (by decide : (∅ : Finset (Var indicatorParams)) ∉ {{bitZ2}}),
      Finset.sum_singleton]
    simp only [F, indicator_read]
    decide
  change dictionaryPoly indicatorParams F = X bitZ2
  rw [dictionaryPoly, indicator_dictionary,
    Finset.sum_insert (by decide : (∅ : Finset (Var indicatorParams)) ∉ {{bitZ1}, {bitZ2}}),
    Finset.sum_insert (by decide :
      ({bitZ1} : Finset (Var indicatorParams)) ∉ ({ {bitZ2} } : Finset _)),
    Finset.sum_singleton, h0, h1, h2]
  simp [monomialOf]

/-- At `R = {3}`, the read is `-z_{3,0,1} + z_{3,0,2}`. Its residue predicate has a
mixed term outside the dictionary, so the restricted polynomial retains only `z_{3,0,2}`.
The distinct monomial units give `3² mod 25`, which would be `1` if coefficient lookup
used squared variables. -/
private theorem derived_with_indicators : derivedBit indicatorPublic firstRow liftOnes = 9 := by
  have hzero : Finsupp.single bitZ2 (1 : ℕ) ≠ 0 := by simp
  have hne : Finsupp.single bitZ2 (1 : ℕ) ≠ Finsupp.single bitZ1 1 := by
    intro h
    have he := congrArg (fun f : Var indicatorParams →₀ ℕ => f bitZ2) h
    simp [show bitZ1 ≠ bitZ2 by decide] at he
  simp only [derivedBit, evalMonomials, indicator_polynomial, indicator_dictionary,
    Finset.prod_insert (by decide : (∅ : Finset (Var indicatorParams)) ∉ {{bitZ1}, {bitZ2}}),
    Finset.prod_insert (by decide :
      ({bitZ1} : Finset (Var indicatorParams)) ∉ ({ {bitZ2} } : Finset _)),
    Finset.prod_singleton, Finset.sum_empty, Finset.sum_singleton, coeff_X, hzero, hne,
    ite_false, ite_true]
  decide

/-- The key-bit reads are numbered by the entire `4t`-bit vector. -/
theorem derived_draws :
    drawDerivedBits bitPublic = (List.finRange 4).mapM (fun i => do
      let u ← drawReadCoins bitParams 3
      pure (derivedBit bitPublic i (readCoinsOf bitParams 3 u))) := rfl

theorem bundle_shape :
    ClosedBundleShape 2 3 [8] ∧ ClosedBundleShape 2 3 [0, 8] ∧
      ¬ ClosedBundleShape 2 3 [9, 0] ∧ ¬ ClosedBundleShape 2 3 [1, 2, 3] := by
  unfold ClosedBundleShape
  decide

/-- The length parser preserves lane order and leaves even out-of-range entries to the caller. -/
theorem lanes_words :
    readClosedLanes 1 2 (writeBits 4 7) = some [7] ∧
    readClosedLanes 1 2 (writeBits 4 7 ++ writeBits 4 9) = some [7, 9] ∧
    readClosedLanes 1 2 (writeBits 4 7 ++ writeBits 4 9 ++ [false]) = none ∧
    readClosedLanes 0 2 [] = none := by decide

/-- Eval rejects an out-of-range lane even if its neighbors have valid representatives. -/
theorem bundle_words :
    readClosedBundle 1 2 3 (writeBits 4 7) = some [7] ∧
    readClosedBundle 1 2 3 (writeBits 4 7 ++ writeBits 4 2) = some [7, 2] ∧
    readClosedBundle 1 2 3 (writeBits 4 9) = none ∧
    readClosedBundle 1 2 3 (writeBits 4 7 ++ writeBits 4 9) = none ∧
    readClosedBundle 1 2 3 ([true, false]) = none := by decide

theorem malformed_fallback : closedInputBundle 1 2 3 (writeBits 4 9) = [1] := by decide

theorem constant_lanes : closedConstantLane 5 false = 1 ∧ closedConstantLane 5 true = 11 := by decide

def project : NandCircuit 1 1 := ⟨Program.empty, ![.input 0]⟩

theorem append_identity :
    closedGateCount project = 1 ∧ closedGateCount (Sanity.AppCircuit.constWire true) = 1 := by
  simp [closedGateCount, closedRelevantGates, project, Sanity.AppCircuit.constWire]

/-- A dead gate is pruned, so only the identity runs on a direct input output. -/
theorem prunes_dead_chain : closedRelevantGates Sanity.AppCircuit.deadChain = [] := by
  classical
  have h (g : Fin Sanity.AppCircuit.deadChain.size) :
      ¬ Kept Sanity.AppCircuit.deadChain (.gate g) := by
    intro hg
    rw [Kept, outWire] at hg
    change Relation.ReflTransGen (fun (u w : Wire 3 Sanity.AppCircuit.deadChain.size) =>
      ∃ k, u = .gate k ∧ GateReads Sanity.AppCircuit.deadChain k w) (.input ⟨0, by decide⟩)
        (.gate g) at hg
    rcases Relation.ReflTransGen.cases_head hg with he | ⟨_, hstep, _⟩
    · cases he
    · obtain ⟨_, bad, _⟩ := hstep
      cases bad
  simp [closedRelevantGates, h]

theorem projection_schedule (S : LevelledSetup) (lam : ℕ) (P : TransitionPublic (S.tp lam))
    (B : List ℕ) :
    S.closedEvalBundles lam P project (fun _ => B) =
      S.closedGateBundle lam P .ident [B] (S.prm lam).nu := by
  simp [LevelledSetup.closedEvalBundles, closedRelevantGates, project]
  rfl

theorem constant_schedule (S : LevelledSetup) (P : TransitionPublic (S.tp 0)) :
    S.closedEvalBundles 0 P (Sanity.AppCircuit.constWire true) (fun i => i.elim0) =
      S.closedGateBundle 0 P .ident [[closedConstantLane P.N true]] (S.prm 0).nu := by
  simp [LevelledSetup.closedEvalBundles, closedRelevantGates, Sanity.AppCircuit.constWire]

private def liveChain : NandCircuit 1 1 :=
  { Sanity.AppCircuit.deadChain with outputs := ![.gate ⟨1, by decide⟩] }

private def firstGate : Fin liveChain.size := ⟨0, by decide⟩
private def secondGate : Fin liveChain.size := ⟨1, by decide⟩

private theorem live_gates : closedRelevantGates liveChain = [firstGate, secondGate] := by
  have h₀ : Kept liveChain (.gate firstGate) :=
    Relation.ReflTransGen.single ⟨secondGate, rfl, 0, rfl⟩
  have h₁ : Kept liveChain (.gate secondGate) := Relation.ReflTransGen.refl
  rw [closedRelevantGates, show List.finRange liveChain.size = [firstGate, secondGate] by decide]
  simp [h₀, h₁]

/-- The second NAND uses the first NAND's bundle, and only the identity uses the delivered count. -/
private theorem live_schedule (S : LevelledSetup) (lam : ℕ) (P : TransitionPublic (S.tp lam)) :
    S.closedEvalBundles lam P liveChain (fun _ => [7]) = (do
      let first ← S.closedGateBundle lam P .nand [[7], [7]] (nuL lam 2)
      let second ← S.closedGateBundle lam P .nand [first, first] (nuL lam 2)
      S.closedGateBundle lam P .ident [second] (S.prm lam).nu) := by
  have h : closedGateCount liveChain = 3 := by simp [closedGateCount, live_gates]
  simp only [LevelledSetup.closedEvalBundles, live_gates, h, List.foldlM_cons, List.foldlM_nil,
    bind_assoc, pure_bind, show closedLaneIndex 3 = 2 by decide]
  rfl

theorem lane_count_index : closedLaneIndex 0 = 0 ∧ closedLaneIndex 4 = 3 := by decide

theorem single_gate_error : closedEvalBound 0 38 1 = Real.exp (-1) := by
  norm_num [closedEvalBound, closedLaneIndex]

theorem three_gate_error :
    closedEvalBound 0 38 3 = 2 * Real.exp (-(16384 : ℝ) / 38) + Real.exp (-1) := by
  norm_num [closedEvalBound, show nuL 0 (closedLaneIndex 3) = 16384 by decide]

theorem single_gate_error_ne_old_exponent :
    closedEvalBound 0 38 1 ≠ Real.exp (-(38 : ℝ) / 50) := by
  rw [single_gate_error]
  intro h
  have he := Real.exp_injective h
  norm_num at he

/-- For a projection the closed correctness bound has only the delivered-bundle term. -/
theorem projection_error_bound (h : Statements.lem_closed_correct) (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (ht : S.Tests lam)
    (key : TransitionKey (S.tp lam)) (hk : key.IsClosed) (B : List ℕ) (bit : Bool)
    (hB : ClosedBundleShape (S.prm lam).nu key.pub.N B ∧ GoodBundle key.pub.N B bit) :
    Pr[ProbComp.eval (DrawComp.run (S.closedGateBundle lam key.pub .ident [B] (S.prm lam).nu)),
      {T | ¬ GoodBundle key.pub.N T bit}] ≤ Real.exp (-((S.prm lam).nu : ℝ) / 38) := by
  have hb : NandCircuit.eval project (fun _ => bit) 0 = bit := rfl
  simpa only [projection_schedule, append_identity.1, hb, closedEvalBound, Nat.sub_self,
    Nat.cast_zero, zero_mul, zero_add] using
    (h S hgen lam ht key hk 1 project (fun _ => bit) (fun _ => B) (fun _ => hB)).1

theorem error_at_small_parameter : closedError 2 = 1 / 2 := by
  norm_num [closedError, Real.logb_self_eq_one, Real.rpow_neg_one]

theorem error_at_one : closedError 1 = 1 := by
  simp [closedError]

theorem closed_error_ne_rounded_log : closedError 2 ≠ 1 / (2 : ℝ) ^ (logLam 2 ^ 2) := by
  rw [error_at_small_parameter, show logLam 2 = 2 by decide]
  norm_num

private theorem tests_zero (S : LevelledSetup) : ¬ S.Tests 0 := by
  intro h
  have ht := h.t_ge
  rw [Sanity.Params.t_eq, show logLam 0 = 1 by decide] at ht
  norm_num at ht

theorem clear_key (S : LevelledSetup) :
    S.closedKeyGen 0 = pure (⟨.empty, .empty, .empty⟩ : ClosedKeys) := by
  simp [LevelledSetup.closedKeyGen, tests_zero]

theorem ordinary_key (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) :
    S.closedKeyGen lam = (do
      let P := S.prm lam
      match ← drawModulus P.t (logLam lam) with
      | none => pure ⟨.modulus 0, .zero, .factors 0 0⟩
      | some (p, q) =>
        let N := p * q
        let (d, _) ← drawTransition P N N
        pure ⟨.modulus N, .key d, .factors p q⟩) := by
  rw [LevelledSetup.closedKeyGen, ite_eq_left h]
  rfl

theorem clear_ciphertext (S : LevelledSetup) :
    S.closedEnc 0 .empty true = pure [true] ∧ S.closedDec 0 .empty [true, false] = true := by
  simp [LevelledSetup.closedEnc, LevelledSetup.enc, LevelledSetup.closedDec, tests_zero]

theorem clear_empty_decryption (S : LevelledSetup) : S.closedDec 0 .empty [] = false := by
  simp [LevelledSetup.closedDec, tests_zero]

theorem clear_view (S : LevelledSetup) :
    S.closedView 0 true = pure (⟨.empty, .empty, [true]⟩ : ClosedView) := by
  simp [LevelledSetup.closedView, clear_key, (clear_ciphertext S).1]

theorem clear_eval (S : LevelledSetup) :
    S.closedEval 0 .zero ⟨0, Sanity.AppCircuit.constWire true⟩ [] = pure [true] := by
  simp only [LevelledSetup.closedEval, ite_eq_right (tests_zero S)]
  rfl

theorem clear_good (S : LevelledSetup) :
    S.ClosedGood 0 .empty [true] true ∧ ¬ S.ClosedGood 0 .empty [true, false] true := by
  simp [LevelledSetup.ClosedGood, tests_zero]

/-- The word evaluator parses the selected input and serializes the identity gate's bundle. -/
theorem ordinary_eval (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam)
    (d : TransitionData) (word : List Bool) :
    S.closedEval lam (.key d) ⟨1, project⟩ [word] = (do
      let P := S.prm lam
      let B ← S.closedGateBundle lam (d.toPublic (S.tp lam)) .ident
        [closedInputBundle P.t P.nu d.N word] P.nu
      pure (B.flatMap (writeBits (4 * P.t)))) := by
  have hword : (fun i : Fin 1 => [word].getD i []) = fun _ => word :=
    funext fun i => by fin_cases i; rfl
  simp only [LevelledSetup.closedEval, ite_eq_left h]
  change (do
    let B ← S.closedEvalBundles lam (d.toPublic (S.tp lam)) project
      (fun i => closedInputBundle (S.prm lam).t (S.prm lam).nu d.N ((fun j : Fin 1 => [word].getD j []) i))
    pure (B.flatMap (writeBits (4 * (S.prm lam).t)))) = _
  rw [hword, projection_schedule]

theorem dummy_eval (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) :
    S.closedEval lam .zero ⟨1, project⟩ [[true]] =
      pure (List.replicate (4 * (S.prm lam).t * (S.prm lam).nu) false) := by
  simp [LevelledSetup.closedEval, h]

/-- A two-lane bundle decrypts to one precisely when both lanes do. -/
theorem ordinary_dec (S : LevelledSetup) (lam p q : ℕ) (h : S.Tests lam) (hn : p * q ≠ 0)
    (word : List Bool) (c₀ c₁ : ℕ)
    (hread : readClosedLanes (S.prm lam).t (S.prm lam).nu word = some [c₀, c₁])
    (hc₀ : c₀ < (p * q) ^ 2) (hc₁ : c₁ < (p * q) ^ 2) :
    S.closedDec lam (.factors p q) word =
      (laneBit (p * q) (decExpOfFactors p q) c₀ && laneBit (p * q) (decExpOfFactors p q) c₁) := by
  simp only [LevelledSetup.closedDec, ite_eq_left h, ite_eq_right hn, hread, List.map_cons,
    List.map_nil, ite_eq_left hc₀, ite_eq_left hc₁]
  cases laneBit (p * q) (decExpOfFactors p q) c₀ <;>
    cases laneBit (p * q) (decExpOfFactors p q) c₁ <;> rfl

/-- Reducing `1821` modulo `35²` would count it as a one, since it is congruent to `596`. -/
theorem lane_bits_35 : laneBit 35 (decExpOfFactors 5 7) 596 = true ∧
    laneBit 35 (decExpOfFactors 5 7) 1821 = true ∧
    laneBit 35 (decExpOfFactors 5 7) 1 = false := by
  have hinv : (24 : ZMod 35)⁻¹ = 19 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have hD : decExpOfFactors 5 7 = 456 := by
    unfold decExpOfFactors
    change 24 * ((24 : ZMod 35)⁻¹).val = 456
    rw [hinv]
    decide
  rw [hD]
  decide

/-- An invalid lane contributes zero to the vote. Confirm both a surviving majority and a tie. -/
theorem delivered_decryption (S : LevelledSetup) (lam n : ℕ) (h : S.Tests lam)
    (ones zeros : List Bool)
    (hones : readClosedLanes (S.prm lam).t (S.prm lam).nu ones =
      some ([596, 1821, 596, 596] ++ List.replicate n 596 ++ List.replicate n 1))
    (hzeros : readClosedLanes (S.prm lam).t (S.prm lam).nu zeros =
      some ([596, 1821, 596, 1] ++ List.replicate n 596 ++ List.replicate n 1)) :
    S.closedDec lam (.factors 5 7) ones = true ∧ S.closedDec lam (.factors 5 7) zeros = false := by
  have h₁ : (if 596 < 35 ^ 2 then laneBit 35 (decExpOfFactors 5 7) 596 else false) = true := by
    rw [ite_eq_left (by decide), lane_bits_35.1]
  have h₀ : (if 1 < 35 ^ 2 then laneBit 35 (decExpOfFactors 5 7) 1 else false) = false := by
    rw [ite_eq_left (by decide), lane_bits_35.2.2]
  simp only [LevelledSetup.closedDec, ite_eq_left h, show 5 * 7 = 35 by decide,
    ite_eq_right (by decide : 35 ≠ 0), hones, hzeros, List.map_cons, List.map_replicate,
    List.map_append, List.map_nil, ite_eq_right (by decide : ¬ 1821 < 35 ^ 2), h₁, h₀, majorityBit]
  simp [List.count_replicate]
  omega

theorem ordinary_good (S : LevelledSetup) (lam N : ℕ) (h : S.Tests lam)
    (word : List Bool) (B : List ℕ) (bit : Bool)
    (hread : readClosedBundle (S.prm lam).t (S.prm lam).nu N word = some B) :
    S.ClosedGood lam (.modulus N) word bit ↔ GoodBundle N B bit := by
  simp [LevelledSetup.ClosedGood, h, hread]

/-- Each lane and each operand selection uses a separate invocation of its draw program. -/
theorem lane_schedule (S : LevelledSetup) (P : TransitionPublic (S.tp 0)) :
    S.closedLane 0 P .ident [[7, 8]] =
      (do
        let selected ← ([[7, 8]] : List (List ℕ)).mapM fun B =>
          (List.range 33).mapM fun _ => selectLane B
        S.closedLaneWithSelections 0 P .ident selected) ∧
    S.closedGateBundle 0 P .nand [[7], [8]] 2 =
      (List.range 2).mapM (fun _ => S.closedLane 0 P .nand [[7], [8]]) := ⟨rfl, rfl⟩

/-- Selected operands supply the adjusted powers and every slot uses the same transition. -/
theorem lane_inputs (S : LevelledSetup) (P : TransitionPublic (S.tp 0)) :
    S.closedLaneCircuit 0 P.N .ident [[7]] =
      S.identGen ((S.tp 0).t, P.N, [closedDecodePowers (S.tp 0).t P.N (S.tp 0).Q 7]) ∧
    S.closedLaneWithSelections 0 P .ident [[7]] =
      (do
        let inputs ← drawDerivedBits P
        laneRun (S.tp 0) (S.prm 0).Gamma (fun _ => P) (S.closedLaneCircuit 0 P.N .ident [[7]]) inputs) :=
  ⟨rfl, rfl⟩

/-- A strategy running the closed adapter can examine the secret key before stopping. -/
theorem clear_run (S : LevelledSetup) :
    S.closedMultiHopRun 0 (fun _ keys history => match keys.sk with
      | .empty => if history.isEmpty then some (.encrypt true) else none
      | .factors _ _ => none) 1 =
      pure (⟨.empty, .empty, .empty⟩, ⟨[([true], true)], 0, true⟩) := by
  simp [LevelledSetup.closedMultiHopRun, clear_key, (clear_ciphertext S).1, DrawComp.run, cappedRun,
    runMultiHop, runMultiHop.go]

end LevelledHE.Sanity.Closed

end
