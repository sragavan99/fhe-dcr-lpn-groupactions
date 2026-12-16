module

public import LevelledHE.Defs.P2.Transition
public import LevelledHE.Defs.P2.TransitionCoefficients
public import LevelledHE.Sanity.P2.Family
public import LevelledHE.Sanity.P2.Params
public import LevelledHE.Sanity.P2.Quantum
public import LevelledHE.Sanity.P2.Primitives
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Sanity checks of the lane transition

The angle table is accessed on particular records. The checks use one-record and one-attempt
examples without materializing the full number of replicas prescribed by the parameters.
-/

@[expose] public section

namespace LevelledHE.Sanity.P2.Transition

open LevelledHE.P2 Cslib Cslib.Probability Cslib.Encoding
open LevelledHE.Sanity.P2.Family (two)
open scoped ENNReal

abbrev small : Params := LevelledHE.P2.params (3 / 5) 1 0

abbrev digit : Fin small.d := ⟨0, by decide +kernel⟩

abbrev oneDigit : Fin (2 ^ small.w) := ⟨1, by decide +kernel⟩

abbrev zeroBit : Fin small.qBits := ⟨0, by decide +kernel⟩

theorem small_dictionary_length : small.dictionaryList.length = 2 := by
  unfold LevelledHE.P2.Params.dictionaryList monomialDictionaryList
  rw [Finset.length_sort]
  decide +kernel

abbrev three : GroupAction 2 where
  data := []
  order := 3
  orderLower := by decide
  orderUpper := by decide
  pointBits := 2
  Point := ZMod 3
  pointFintype := inferInstance
  pointEncoding := groupEncoding (by decide)
  basePoint := 0
  act g x := g + x
  act_zero x := zero_add x
  act_add g h x := (add_assoc g h x).symm
  act_bijective x := (Equiv.addRight x).bijective

private def entries : List (Finset (Fin 1)) := [∅, {0}]

private theorem toyOrder (g : ℕ) (h : 1 ≤ g) : monomialDictionaryList 1 g = entries := by
  have hset : monomialDictionary 1 g = entries.toFinset := by
    unfold monomialDictionary
    rw [min_eq_right h]
    decide +kernel
  have hnd : entries.Nodup := by decide
  unfold monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin 1) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin 1)) ≤ toLex (K.card, K.sort)) entries
  simp [entries, List.pairwise_cons, Prod.Lex.toLex_le_toLex]

section Data

theorem monomial_and_dot :
    monomialBit (![false, true] : BinaryKey 2) ∅ = true ∧
    monomialBit (![false, true] : BinaryKey 2) {0, 1} = false ∧
    monomialBit (![true, true] : BinaryKey 2) {0, 1} = true ∧
    binaryDot (![true, true] : BinaryKey 2) ![true, true] = false ∧
    bitNat true = 1 ∧ bitNat false = 0 := by
  simp [monomialBit, Finset.sort, binaryDot, bitNat]
  decide

theorem empty_binary_key :
    ProbComp.eval (drawBinaryKey 0) = PMF.pure (Fin.elim0 : BinaryKey 0) := by
  simp [drawBinaryKey]

theorem directed_pair :
    actionPair three 0 1 true 1 = (1, 0) ∧
    actionPairFromPublic three 0 1 true 1 = (1, 0) ∧
    HasHiddenShift three (1, 0) 2 ∧ ¬ HasHiddenShift three (0, 1) 2 := by
  change (1, 0) = ((1, 0) : ZMod 3 × ZMod 3) ∧
    (1, 0) = ((1, 0) : ZMod 3 × ZMod 3) ∧
    (2 : ZMod 3) + 1 = 0 ∧ ¬ (2 : ZMod 3) + 0 = 1
  decide

theorem pair_codec :
    pointPairWord three (1, 2) = [true, false, false, true] ∧
    decodePointPair 2 [true, false, false, true] = some (encodePointPair three (1, 2)) ∧
    decodePointPair 2 [true, false, false] = none := by decide

theorem rounding_branches :
    angleNumerator small three 1 digit oneDigit = 4096 ∧
    roundAngle small three 1 digit oneDigit 0 = 1366 ∧
    roundAngle small three 1 digit oneDigit 1 = 1365 ∧
    roundAngle small two 1 digit oneDigit 0 = 2048 := by decide +kernel

theorem rounding_signed :
    angleRoundingError small three 1 digit oneDigit 1366 = 2 / 3 ∧
    angleRoundingError small three 1 digit oneDigit 1365 = -(1 / 3) := by
  rw [angleRoundingError, angleRoundingError, rounding_branches.1]
  change (1366 : ℝ) - 4096 / 3 = 2 / 3 ∧ (1365 : ℝ) - 4096 / 3 = -(1 / 3)
  norm_num

theorem zero_noise_bits :
    ProbComp.eval (drawRowError small) = PMF.pure true := by
  rw [drawRowError, show small.noiseBits = 0 by decide +kernel]
  simp [BitString.sampleList]

abbrev firstReplica : Fin small.c := ⟨0, by decide +kernel⟩
abbrev highBit : Fin small.qBits := ⟨11, by decide +kernel⟩

private theorem project_pi {m : ℕ} {A B : Type}
    (programs : Fin m → ProbComp A) (j : Fin m) (f : A → B) :
    (ProbComp.eval (OracleComp.pi programs)).map (fun values => f (values j)) =
      (ProbComp.eval (programs j)).map f := by
  change (ProbComp.eval (OracleComp.pi programs)).map (f ∘ fun values => values j) = _
  rw [← PMF.map_comp, ProbComp.eval_pi_eq_piFin, Cslib.Probability.PMF.piFin_map_eval]

private theorem exact_half_turn (draw : ℕ) : roundAngleNat small 2 1 digit oneDigit draw = 2048 := by
  have numerator : angleNumeratorNat small 1 digit oneDigit = 4096 := by decide +kernel
  simp [roundAngleNat, numerator, bitNat]

/-- In the order-two fixture the digit contributes a half turn. The always-on toy row error
flips its highest bit even after removing the inner product with the key. -/
theorem sampled_half_turn (draw : ProbComp ℕ) (s : BinaryKey small.n) :
    (ProbComp.eval (sampleAngleTableWithNatDraw small 2 draw 1 s)).map
      (fun t => (t.rounding digit oneDigit firstReplica,
        (t.table digit oneDigit firstReplica highBit).recovered s)) = PMF.pure (2048, false) := by
  simp only [sampleAngleTableWithNatDraw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  let read (r : ℕ × AngleRecord small) := (r.1, (r.2 highBit).recovered s)
  change (ProbComp.eval _).map (fun v : Fin small.d → Fin (2 ^ small.w) → Fin small.c →
    ℕ × AngleRecord small => read (v digit oneDigit firstReplica)) = _
  rw [project_pi (j := digit)
      (f := fun v : Fin (2 ^ small.w) → Fin small.c → ℕ × AngleRecord small =>
        read (v oneDigit firstReplica)),
    project_pi (j := oneDigit) (f := fun v : Fin small.c → ℕ × AngleRecord small => read (v firstReplica)),
    project_pi (j := firstReplica) (f := read)]
  simp only [ProbComp.eval_bind, exact_half_turn, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map,
    PMF.bind_const]
  change (ProbComp.eval _).map (fun rows : AngleRecord small =>
    (2048, (rows highBit).recovered s)) = _
  rw [project_pi (j := highBit) (f := fun row : BinaryRow small.n => (2048, row.recovered s))]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, zero_noise_bits, PMF.pure_bind, PMF.map_bind]
  have bitSet : (2048 % small.q).testBit highBit = true := by decide +kernel
  simp only [PMF.pure_map, BinaryRow.recovered, bitSet]
  have cancel (bit : Bool) : (bit ^^ true ^^ true ^^ bit) = false := by cases bit <;> decide
  simp only [cancel, PMF.bind_const]

theorem exact_table_half_turn (s : BinaryKey small.n) :
    (ProbComp.eval (sampleAngleTableExact small two 1 s)).map
      (fun t => (t.rounding digit oneDigit firstReplica,
        (t.table digit oneDigit firstReplica highBit).recovered s)) = PMF.pure (2048, false) :=
  sampled_half_turn _ s

theorem capped_table_half_turn (s : BinaryKey small.n) :
    (ProbComp.eval (sampleAngleTable small two 1 s)).map
      (fun t => (t.rounding digit oneDigit firstReplica,
        (t.table digit oneDigit firstReplica highBit).recovered s)) = PMF.pure (2048, false) :=
  sampled_half_turn _ s

def record : AngleRecord small :=
  fun k => ⟨fun _ => k.val == 0, false⟩

def emptyRecord : AngleRecord small := fun _ => ⟨fun _ => false, false⟩

def table : AngleTable small :=
  fun _ y replica => if y.val = 0 ∧ replica.val = 0 then record else emptyRecord

def key : BinaryKey small.n := fun _ => true

def crossedLane : Lane small where
  theta := ⟨1026, by decide +kernel⟩
  outcome := false
  records := fun _ => record

theorem read_high_bit_boundary :
    wordMSB 4 (-1) = true ∧ wordMSB 4 (-4) = false ∧
    wordMSB 4 2 = true ∧ wordMSB 4 1 = false ∧
    readCorrection 4 2 0 = true ∧ readCorrection 4 2 1 = false := by decide

/-- The correction uses the negative of the angle, including angles away from the halfway point. -/
theorem read_angle_sign : readCorrection 4 1 0 = false ∧ readCorrection 4 3 0 = true := by
  decide

theorem lane_readout :
    (record zeroBit).word = [true, false] ∧
    crossedLane.recoveredBits key digit zeroBit = true ∧
    crossedLane.recoveredValue key = 1 ∧ crossedLane.read key = true := by decide +kernel

theorem lane_default :
    (defaultLane table).theta.val = 0 ∧ (defaultLane table).outcome = false ∧
    ((defaultLane table).records digit zeroBit).word = [true, false] ∧
    (defaultLane table).read key = false := by decide +kernel

theorem lane_record_offset :
    (readRecordAt small [false, true, false, true] 2 zeroBit).word = [false, true] := by
  decide +kernel

theorem lane_codec :
    crossedLane.word.length = laneWidth small ∧
    (decodeLane small crossedLane.word).map (fun l => (l.theta.val, l.outcome, l.read key)) =
      some (1026, false, true) ∧
    (decodeLane small (crossedLane.word ++ [false])).isNone ∧
    (decodeBundle small 2 (bundleWord [crossedLane, defaultLane table])).map
      (fun ls => ls.map (fun lane => lane.read key)) = some [true, false] ∧
    (decodeBundle small 1 (bundleWord [crossedLane, defaultLane table])).isNone ∧
    (decodeAngleTable small []).isNone := by decide +kernel

theorem bundle_threshold :
    LevelledHE.P2.GoodBundle key true (List.replicate 7 crossedLane ++ List.replicate 3 (defaultLane table)) ∧
    ¬ LevelledHE.P2.GoodBundle key true
      (List.replicate 6 crossedLane ++ List.replicate 4 (defaultLane table)) := by
  simp [LevelledHE.P2.GoodBundle, LaneVotes.IsGood, LaneVotes.correctCount,
    lane_readout.2.2.2, lane_default.2.2.2]
  norm_num

abbrev firstDictionaryPair : Fin small.dictionaryList.length :=
  ⟨0, by rw [small_dictionary_length]; decide⟩

/-- The empty monomial adds one to the shift even when the key is zero. The only actor
producing the pair (0, 2) is zero, and no actor produces (0, 1). -/
theorem first_sampled_pair :
    let law := (ProbComp.eval (sampleActionPairs small three 0 1 (fun _ => false))).map
      (fun pairs => pairs firstDictionaryPair)
    law (0, 2) = 1 / 3 ∧ law (0, 1) = 0 := by
  have hfirst : small.dictionaryList[0]? = some ∅ := by
    change (monomialDictionaryList 1 small.g)[0]? = some ∅
    rw [toyOrder _ (show 1 ≤ small.g by decide +kernel)]
    rfl
  rw [List.getElem?_eq_getElem firstDictionaryPair.isLt, Option.some.injEq] at hfirst
  change small.dictionaryList.get firstDictionaryPair = ∅ at hfirst
  have hmonomial : monomialBit (fun _ => false) (small.dictionaryList.get firstDictionaryPair) =
      true := by
    rw [hfirst]
    simp [monomialBit]
  dsimp only
  rw [sampleActionPairs, ProbComp.eval_pi_eq_piFin, Cslib.Probability.PMF.piFin_map_eval]
  simp only [hmonomial, ProbComp.eval_map, ProbComp.eval_uniform]
  constructor
  · rw [PMF.map_apply, tsum_eq_single (0 : three.Group)]
    · have hzero : (0, 2) = actionPair three 0 1 true 0 := by decide
      rw [ite_eq_left hzero]
      change (PMF.uniformOfFintype (ZMod 3)) 0 = _
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
      norm_num [one_div]
    · intro actor hactor
      apply ite_eq_right
      intro h
      have first := congrArg Prod.fst h
      change 0 = (actor : ZMod 3) + 0 at first
      exact hactor (by simpa using first.symm)
  · have hwrong : ∀ a : three.Group, (0, 1) ≠ actionPair three 0 1 true a := by decide +kernel
    simp [PMF.map_apply, hwrong]

/-- The comparison table gives a fair label at the selected coordinate. -/
theorem uniform_table_label :
    (ProbComp.eval (sampleUniformAngleTable small)).map
      (fun t => (t digit oneDigit firstReplica zeroBit).b) = PMF.uniformOfFintype Bool := by
  rw [sampleUniformAngleTable,
    project_pi (j := digit) (f := fun v : Fin (2 ^ small.w) → Fin small.c → AngleRecord small =>
      (v oneDigit firstReplica zeroBit).b),
    project_pi (j := oneDigit) (f := fun v : Fin small.c → AngleRecord small =>
      (v firstReplica zeroBit).b),
    project_pi (j := firstReplica) (f := fun v : AngleRecord small => (v zeroBit).b),
    project_pi (j := zeroBit) (f := fun row : BinaryRow small.n => row.b)]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map_bind, PMF.pure_map, PMF.bind_pure, PMF.bind_const]

abbrev zeroDigit : Fin (2 ^ small.w) := ⟨0, by decide +kernel⟩

private theorem first_flattened_word {n : ℕ} (h : 0 < n) (f : Fin n → List Bool) :
    ∃ tail, (List.finRange n).flatMap f = f ⟨0, h⟩ ++ tail := by
  cases n with
  | zero => omega
  | succ n =>
      rw [List.finRange_succ, List.flatMap_cons]
      exact ⟨_, rfl⟩

/-- The first serialized row uses the first replica and writes direction before label. -/
theorem first_serialized_angle_row : (angleTableWord table).take 2 = [true, false] := by
  obtain ⟨moreDigits, hDigit⟩ := first_flattened_word digit.isLt (fun i =>
    (List.finRange (2 ^ small.w)).flatMap fun y =>
      (List.finRange small.c).flatMap fun u => angleRecordWord (table i y u))
  obtain ⟨moreValues, hValue⟩ := first_flattened_word zeroDigit.isLt (fun y =>
    (List.finRange small.c).flatMap fun u => angleRecordWord (table digit y u))
  obtain ⟨moreReplicas, hReplica⟩ := first_flattened_word firstReplica.isLt (fun u =>
    angleRecordWord (table digit zeroDigit u))
  change (List.finRange small.d).flatMap _ = _ at hDigit
  change (List.finRange (2 ^ small.w)).flatMap _ = _ at hValue
  change (List.finRange small.c).flatMap _ = _ at hReplica
  rw [angleTableWord, hDigit, hValue, hReplica, List.append_assoc, List.append_assoc,
    List.take_append_of_le_length (show 2 ≤ (angleRecordWord
      (table digit zeroDigit firstReplica)).length by decide +kernel)]
  decide +kernel

end Data

section LaneProgram

def zeroPair : RawPointPair 2 := (fun _ => false, fun _ => false)

def phase : Program 2 2 (phaseRunQubits 2 2) (QWord 2 × ZMod 3) :=
  phaseRunProgram 2 3 2 zeroPair

def frequencyBits (value : QWord 2 × ZMod 3) : List Bool :=
  [value.2.val.testBit 0, value.2.val.testBit 1]

/-- Two Fourier calls surround the coherent action, and Fourier word one is returned as
frequency two modulo three. -/
theorem phase_commands :
    phase.command frequencyBits 0 [] = some ([false, false, true] ++ encPaperGate (.h 0)) ∧
    phase.command frequencyBits 1 [] = some ([false, true, true] ++ encList encNat [1, 2]) ∧
    phase.command frequencyBits 2 [] = some ([true, false, false] ++ encList encNat [1, 2, 3, 4, 5, 6]) ∧
    phase.command frequencyBits 3 [] = some ([false, true, false] ++ encNat 5) ∧
    phase.command frequencyBits 5 [false, false] = some ([false, true, true] ++ encList encNat [1, 2]) ∧
    phase.command frequencyBits 8 [false, false, true, false] = some [false, false, false, false, true] ∧
    (phase.command frequencyBits 8 [false, false, true]).isNone := by decide +kernel

/-- The target point words differ on both wires. The first point loads a flip on wire three,
and the phase qubit controls both point wires. The same load sequence clears the point register. -/
theorem phase_controlled_load_commands :
    let prog := phaseRunProgram 2 3 2 (![true, false], ![false, true])
    let gate := fun code => [false, false, true] ++ encPaperGate code
    let fourier := [false, true, true] ++ encList encNat [1, 2]
    let load := [.h 3, .t 3, .t 3, .t 3, .t 3, .h 3, .cnot 0 3, .cnot 0 4].map gate
    let action := [true, false, false] ++ encList encNat [1, 2, 3, 4, 5, 6]
    (List.range 21).map (fun step => prog.command frequencyBits step
      (if step = 20 then [true] else [])) =
      ([gate (.h 0), fourier] ++ load ++ [action] ++ load ++
        ([(5 : ℕ), 6].map fun wire => [false, true, false] ++ encNat wire)).map some := by
  decide +kernel

theorem phase_call_count : phase.maxOperations true = 3 ∧ phase.maxOperations false = 8 := by
  decide +kernel

theorem phase_window :
    laneWindowAccept small (2 : ZMod 4) = true ∧
    laneWindowAccept small (1 : ZMod 4) = false ∧
    laneWindowAccept small (3 : ZMod 4) = false := by decide +kernel

/-- The implemented integer comparison is exactly the real circular window at positive order. -/
theorem laneWindowAccept_eq (p : Params) {order : ℕ} [NeZero order] :
    laneWindowAccept p (order := order) = fun ξ => @decide _ (Classical.propDecidable (InPhaseWindow p.window ξ)) := by
  classical
  funext ξ
  have orderPos : (0 : ℝ) < order := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne order)
  have valLt : (ξ.val : ℝ) < order := by exact_mod_cast ξ.val_lt
  have lower : (0 : ℝ) ≤ groupTurns ξ := div_nonneg (Nat.cast_nonneg _) orderPos.le
  have upper : groupTurns ξ < 1 := (div_lt_iff₀ orderPos).2 (by simpa using valLt)
  have roundZero : round (groupTurns ξ - 1 / 2) = 0 :=
    round_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  have dictPos : 0 < p.J := by
    have hone : 1 ≤ p.J := by
      unfold Params.J
      simpa only [Nat.choose_zero_right] using
        (Finset.single_le_sum (f := p.n.choose) (fun _ _ => Nat.zero_le _)
          (show 0 ∈ Finset.range (min p.g p.n + 1) by simp))
    omega
  have scalePos : (0 : ℝ) < 10 ^ 4 * p.J := mul_pos (by norm_num) (by exact_mod_cast dictPos)
  have hcast : (↑((2 * (ξ.val : ℤ) - (order : ℤ)).natAbs) : ℝ) =
      |2 * (ξ.val : ℝ) - (order : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs]
    push_cast
    rfl
  have hmath : ((2 * (ξ.val : ℤ) - (order : ℤ)).natAbs * (10 ^ 4 * p.J) ≤ 2 * order) ↔
      InPhaseWindow p.window ξ := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast]
    rw [InPhaseWindow, LevelledHE.distToInt, roundZero, Int.cast_zero, sub_zero,
      groupTurns, Params.window]
    have rearranged : (ξ.val : ℝ) / order - 1 / 2 =
        (2 * (ξ.val : ℝ) - order) / (2 * order) := by field_simp
    rw [rearranged, abs_div, abs_of_pos (mul_pos two_pos orderPos),
      div_le_iff₀ (mul_pos two_pos orderPos), div_mul_eq_mul_div,
      le_div_iff₀ scalePos, one_mul]
  exact Bool.eq_iff_iff.2 (by simpa only [laneWindowAccept, decide_eq_true_eq] using hmath)

/-- The digits are little-endian with the same radix weights used to form the angle table. -/
theorem frequencyDigit_sum (p : Params) {order : ℕ} (ξ : ZMod order) (fit : ξ.val < 2 ^ (p.w * p.d)) :
    ∑ i : Fin p.d, (frequencyDigit p ξ i).val * 2 ^ (p.w * i.val) = ξ.val := by
  let x : Fin ((2 ^ p.w) ^ p.d) := ⟨ξ.val, by rwa [← Nat.pow_mul]⟩
  have digitEq (i : Fin p.d) :
      finFunctionFinEquiv.symm x i = frequencyDigit p ξ i := by
    apply Fin.ext
    change ξ.val / (2 ^ p.w) ^ i.val % 2 ^ p.w = ξ.val / 2 ^ (p.w * i.val) % 2 ^ p.w
    rw [Nat.pow_mul]
  simpa only [finFunctionFinEquiv_apply, digitEq, ← Nat.pow_mul, x] using
    congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply x)

theorem exact_phase_window : InPhaseWindow 0 (2 : ZMod 4) := by
  unfold InPhaseWindow groupTurns distToInt
  change |((2 : ℝ) / 4 - 1 / 2) - (round ((2 : ℝ) / 4 - 1 / 2) : ℝ)| ≤ 0
  norm_num

theorem phase_cap_zero :
    phaseSamplingProgram 2 3 2 0 (fun _ => true) zeroPair = Program.done none := rfl

theorem phase_cap_one :
    (phaseSamplingProgram 2 3 2 1 (fun ξ => decide (ξ = 2)) zeroPair).command
        (fun result => [result.isSome]) 8 [false, false, true, false] =
      some [false, false, false, true] ∧
    (phaseSamplingProgram 2 3 2 1 (fun _ => false) zeroPair).command
        (fun result => [result.isSome]) 8 [false, false, true, false] =
      some [false, false, false, false] := by decide +kernel

theorem phase_slots_and_fusion :
    (sampleWire (κ := 2) (width := 2) (2 : Fin 4)).val = 14 ∧
    fusionSign false (1 : ZMod 3) = 1 ∧ fusionSign true (1 : ZMod 3) = 2 ∧
    (frequencyDigit small (3 : ZMod 4) digit).val = 1 := by decide +kernel

theorem lane_program_dimensions :
    replicaBits small = 21 ∧ lanePrimitiveBound small = 120001 ∧
    (laneProcedure small three [] table).qubits = 34 ∧
    (laneProcedureRaw small 2 3 2 [zeroPair] table).qubits = 140034 := by decide +kernel

end LaneProgram

section Coefficients

def carryRecords : Fin 2 → Fin 2 → BinaryRow 1 :=
  fun _ k => ⟨fun _ => k = 0, false⟩

theorem sparse_xor_and_union :
    BinaryPolynomial.add ([{0}] : BinaryPolynomial 2) [{0}] = [] ∧
    BinaryPolynomial.mul ([{0}] : BinaryPolynomial 2) [{0, 1}] = [{0, 1}] ∧
    BinaryPolynomial.affine (⟨![true, false], true⟩ : BinaryRow 2) = [∅, {0}] := by
  decide

theorem coefficient_carry :
    laneReadPolynomial 1 2 2 1 false carryRecords = [{0}] ∧
    laneReadPolynomial 1 2 2 1 true carryRecords = [∅, {0}] ∧
    lanePolynomialFromWord 1 2 2 1
      (List.replicate 11 false ++ [true, false, false, true, false, false, false,
        true, false, false, false]) = [{0}] := by decide +kernel

theorem majority_coefficients_three :
    majoritySymmetricCoefficients 3 = #[false, false, true, false] ∧
    majorityReadPolynomial ([[], [{0}], [{1}]] : List (BinaryPolynomial 2)) = [{0, 1}] ∧
    binomialParity 3 2 = true ∧ binomialParity 2 1 = false := by decide +kernel

private theorem zeroBits (m : ℕ) : LevelledHE.natOfBits (List.replicate m false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [LevelledHE.natOfBits, Nat.testBit_ofBits]

private theorem zeroLane (m j : ℕ) :
    lanePolynomialFromWord 1 2 1 j (List.replicate m false) = [] := by
  have getFalse (k : ℕ) : (List.replicate m false)[k]?.getD false = false := by
    rw [List.getElem?_replicate]
    split <;> rfl
  unfold lanePolynomialFromWord
  simp only [List.drop_replicate, List.take_replicate, zeroBits, getFalse]
  decide +kernel

private def elementaryZero (m : ℕ) : Array (BinaryPolynomial 1) :=
  Array.ofFn fun j : Fin (m + 1) => if j.val = 0 then [∅] else []

private theorem multiplyZero (m weight : ℕ) :
    multiplyReadFactor m weight [] (elementaryZero m) = elementaryZero m := by
  apply Array.ext_getElem?
  intro i
  simp only [multiplyReadFactor, elementaryZero, Array.getElem?_ofFn, BinaryPolynomial.add,
    BinaryPolynomial.mul, List.foldl_nil, ite_self]
  split <;> simp_all

private theorem zeroRowsFold (target gridBits : ℕ) (bits : List (Fin gridBits)) :
    bits.foldl (fun acc k => multiplyReadFactor target (2 ^ k.val)
      (BinaryPolynomial.affine (⟨fun _ : Fin 1 => false, false⟩ : BinaryRow 1)) acc)
      (elementaryZero target) = elementaryZero target := by
  induction bits with
  | nil => rfl
  | cons k bits ih =>
    have affineZero : BinaryPolynomial.affine
        (⟨fun _ : Fin 1 => false, false⟩ : BinaryRow 1) = [] := by decide
    simpa only [List.foldl_cons, affineZero, multiplyZero] using ih

private theorem quarterGridZeroRows (bits : ℕ) (positive : 0 < 2 ^ bits / 2) :
    laneReadPolynomial 1 bits 1 (2 ^ bits / 4) true
      (fun _ _ => ⟨fun _ => false, false⟩) = [∅] := by
  have initial (target : ℕ) :
      (Array.ofFn fun j : Fin (target + 1) => if binomialParity 0 j.val then [∅] else []) =
      elementaryZero target := by
    simp [elementaryZero, binomialParity, eq_comm]
  have offset : res ((2 ^ bits / 4 : ℕ) - ((2 ^ bits / 4 : ℕ) : ℤ)) (2 ^ bits) = 0 := by
    simp [res]
  simp only [laneReadPolynomial, offset, initial, ite_true]
  rw [show List.finRange 1 = [0] by decide, List.foldl_cons, List.foldl_nil, zeroRowsFold]
  have elem (target : ℕ) (h : 0 < target) : (elementaryZero target)[target]?.getD [] = [] := by
    simp [elementaryZero, Nat.ne_of_gt h]
  rw [elem _ positive]
  rfl

def signedLane : Lane small :=
  ⟨⟨1024, by decide +kernel⟩, true, fun _ _ => ⟨fun _ => false, false⟩⟩

private theorem signedLane_coefficients :
    lanePolynomialFromWord small.n small.qBits small.d 0 signedLane.word = ([∅] : BinaryPolynomial 1) := by
  let header := List.replicate 10 false ++ [true, false, true]
  have hword : signedLane.word = header ++ List.replicate 24 false := by decide +kernel
  have getFalse (j : ℕ) (hj : 13 ≤ j) : signedLane.word[j]?.getD false = false := by
    rw [hword, List.getElem?_append_right (by simpa [header] using hj),
      List.getElem?_replicate]
    split <;> rfl
  have htheta : LevelledHE.natOfBits (signedLane.word.take 12) = 1024 := by decide +kernel
  have houtcome : signedLane.word[12]?.getD false = true := by decide +kernel
  have hrecords :
      (fun (i : Fin 1) (k : Fin 12) =>
        (⟨fun (j : Fin 1) => signedLane.word[13 + (i.val * 12 + k.val) * 2 + j.val]?.getD false,
          signedLane.word[13 + (i.val * 12 + k.val) * 2 + 1]?.getD false⟩ : BinaryRow 1)) =
      fun _ _ => ⟨fun _ => false, false⟩ := by
    funext i k
    congr
    · funext j
      exact getFalse _ (by omega)
    · exact getFalse _ (by omega)
  change laneReadPolynomial 1 12 1 (LevelledHE.natOfBits (signedLane.word.take 12))
    (signedLane.word[12]?.getD false)
      (fun i k => ⟨fun j => signedLane.word[13 + (i.val * 12 + k.val) * 2 + j.val]?.getD false,
        signedLane.word[13 + (i.val * 12 + k.val) * 2 + 1]?.getD false⟩) = _
  rw [htheta, houtcome, hrecords]
  exact quarterGridZeroRows 12 (by decide +kernel)

/-- On the quarter-grid lane, the serialized coefficient polynomial and the direct read agree
on the same nonzero key. The angle is neither zero nor half the grid. -/
theorem serialized_lane_read :
    signedLane.theta.val = 1024 ∧ signedLane.theta.val ≠ small.q / 2 ∧
    ((lanePolynomialFromWord small.n small.qBits small.d 0 signedLane.word).foldl
      (fun acc monomial => acc ^^ monomialBit key monomial) false) =
      signedLane.read key ∧ signedLane.read key = true := by
  have read : signedLane.read key = true := by decide +kernel
  have polynomial :
      ((lanePolynomialFromWord 1 12 1 0 signedLane.word).foldl
        (fun acc monomial => acc ^^ monomialBit ((fun _ => true) : BinaryKey 1) monomial) false) =
      true := by
    rw [show lanePolynomialFromWord 1 12 1 0 signedLane.word = [∅] from signedLane_coefficients]
    simp [monomialBit]
  exact ⟨rfl, by decide +kernel, polynomial.trans read.symm, read⟩

private theorem firstCoefficientZero (m : ℕ) :
    (majoritySymmetricCoefficients m)[0]? = some false := by
  unfold majoritySymmetricCoefficients
  rw [List.range_succ_eq_map, List.foldl_cons]
  apply List.foldlRecOn (motive := fun coefficients : Array Bool => coefficients[0]? = some false)
  · simp
  · intro coefficients h _ _
    have hp : 0 < coefficients.size := by
      by_contra! hn
      simp [Nat.not_lt_of_ge hn] at h
    rw [Array.getElem?_push_lt hp]
    simpa [hp] using h

private theorem zeroMajority (m : ℕ) :
    majorityReadPolynomial (n := 1) (List.replicate m []) = [] := by
  have hfold (r : ℕ) : (List.replicate r ([] : BinaryPolynomial 1)).foldl
      (fun acc read => multiplyReadFactor m 1 read acc) (elementaryZero m) = elementaryZero m := by
    induction r with
    | zero => rfl
    | succ r ih => simpa [List.replicate_succ, multiplyZero] using ih
  simp only [majorityReadPolynomial, List.length_replicate]
  rw [← elementaryZero, List.length_replicate, hfold]
  apply List.foldlRecOn (motive := fun output : BinaryPolynomial 1 => output = [])
  · rfl
  · rintro acc rfl j hj
    by_cases h : j = 0
    · subst j
      simp [firstCoefficientZero]
    · have elem : (elementaryZero m)[j]?.getD [] = [] := by
        have hj' : j < m + 1 := List.mem_range.mp hj
        simp [elementaryZero, h, hj']
      simp [elem, BinaryPolynomial.add]

/-- Every lane encodes zero angle, zero outcome and two zero rows on the four-angle grid. -/
private def coefficientFixture (nand : Bool) : CoefficientInput :=
  (1, 2, 1, nand, List.replicate (if nand then 402 * 7 else 201 * 7) false)

private theorem allZeroWordCoefficients (nand : Bool) (wordLen : ℕ) :
    dictionaryCoefficientWord (1, 2, 1, nand, List.replicate wordLen false) = [nand, false] := by
  have hdict := toyOrder (201 * 2 ^ 2) (by decide)
  have voteOffset (wordLen start : ℕ) :
      majorityReadPolynomial ((List.range 201).map fun j =>
        lanePolynomialFromWord 1 2 1 (start + j) (List.replicate wordLen false)) = [] := by
    simp only [zeroLane, List.map_const', List.length_range, zeroMajority]
  have vote (wordLen : ℕ) :
      majorityReadPolynomial ((List.range 201).map fun j =>
        lanePolynomialFromWord 1 2 1 j (List.replicate wordLen false)) = [] := by
    simpa only [Nat.zero_add] using voteOffset wordLen 0
  have hfalse : ¬ ((false : Bool) = true) := by decide
  cases nand
  · simp only [dictionaryCoefficientWord, ite_eq_right hfalse, hdict]
    rw [vote wordLen]
    decide
  · simp only [dictionaryCoefficientWord, hdict]
    rw [vote wordLen, voteOffset wordLen 201]
    decide

private theorem outputCoefficients (nand : Bool) :
    dictionaryCoefficientWord (coefficientFixture nand) = [nand, false] :=
  allZeroWordCoefficients nand _

private def selectFixture (word : List Bool) : List (PointPair ℕ) :=
  selectActionPairs small (fun j => word[j.val]?.getD false)
    (fun j => (10 + j.val, 20 + j.val))

private theorem selectFixture_eq (word : List Bool) :
    selectFixture word = ((List.range small.dictionaryList.length).filterMap fun j =>
      if word[j]?.getD false then some (10 + j, 20 + j) else none) := by
  unfold selectFixture selectActionPairs
  rw [← List.map_coe_finRange_eq_range, List.filterMap_map]
  rfl

/-- The NAND vote selects the empty monomial’s pair. The identity vote on the same lane fixture omits it. -/
private theorem coefficient_input_output_and_selection :
    selectFixture (dictionaryCoefficientWord (coefficientFixture false)) = [] ∧
      selectFixture (dictionaryCoefficientWord (coefficientFixture true)) = [(10, 20)] := by
  rw [selectFixture_eq, selectFixture_eq, small_dictionary_length, outputCoefficients, outputCoefficients]
  decide

private theorem coefficient_pair_order : selectFixture [true, true] = [(10, 20), (11, 21)] ∧
    selectFixture [false, true] = [(11, 21)] := by
  rw [selectFixture_eq, selectFixture_eq, small_dictionary_length]
  decide

private def zeroRecords : Fin small.d → AngleRecord small :=
  fun _ _ => ⟨fun _ => false, false⟩

private def firstLane : Lane small :=
  ⟨⟨3, by decide +kernel⟩, true, zeroRecords⟩

private def secondLane : Lane small :=
  ⟨⟨0, by decide +kernel⟩, false, zeroRecords⟩

private def inputOfIdentity : CoefficientInput :=
  (LaneVoteInput.identity (fun _ => firstLane)).coefficientInput

private def inputOfNand : CoefficientInput :=
  (LaneVoteInput.nand (fun _ => firstLane) (fun _ => secondLane)).coefficientInput

private theorem lane_vote_read :
    (LaneVoteInput.identity (fun _ => firstLane)).read (fun _ => false) = true ∧
    (LaneVoteInput.nand (fun _ => firstLane) (fun _ => secondLane)).read (fun _ => false) = true ∧
    (LaneVoteInput.nand (fun _ => firstLane) (fun _ => firstLane)).read (fun _ => false) = false := by
  have first : firstLane.read (fun _ => false) = true := by decide +kernel
  have second : secondLane.read (fun _ => false) = false := by decide +kernel
  simp only [LaneVoteInput.read, first, second, List.ofFn_const]
  decide +kernel

private theorem lane_vote_input_prefix : inputOfNand.1 = 1 ∧ inputOfNand.2.1 = 12 ∧ inputOfNand.2.2.1 = 1 ∧
    inputOfNand.2.2.2.1 = true ∧ inputOfIdentity.2.2.2.1 = false ∧
    inputOfNand.2.2.2.2.take 15 = [true, true] ++ List.replicate 10 false ++ [true, false, false] ∧
    inputOfIdentity.2.2.2.2.take 15 = inputOfNand.2.2.2.2.take 15 := by decide +kernel

theorem coefficient_input_encoding : encCoefficientInput (1, 2, 1, true, [false, true]) =
    [true, true, false] ++ [true, false, true, true, false] ++ [true, true, false] ++
      [true, true, false] ++ [false, true] := by decide

private def voteLane (usesKey outcome : Bool) : Lane small :=
  { signedLane with
    outcome
    records := fun _ k => ⟨fun _ => usesKey && (k.val == 11), false⟩ }

private def keyBitLanes (i : Fin 201) : Lane small :=
  if i.val < 101 then voteLane true false else voteLane false false

private def keyBitIdentityVote : LaneVoteInput small := .identity keyBitLanes

private def keyBitNandVote : LaneVoteInput small := .nand keyBitLanes (fun _ => voteLane false true)

private theorem flattened_fixed_width {m : ℕ} (words : Fin m → List Bool) (width : ℕ)
    (h : ∀ i, (words i).length = width) :
    (List.ofFn words).flatten.length = m * width := by
  rw [List.length_flatten, List.map_ofFn, show List.length ∘ words = (fun _ => width) from funext h,
    List.ofFn_const, List.sum_replicate_nat]

private theorem small_vote_lane_width (lane : Lane small) : lane.word.length = 37 := by
  have recordWidth (record : AngleRecord small) : (angleRecordWord record).length = 24 := by
    exact flattened_fixed_width (fun i => (record i).word) 2
      (by intro i; unfold BinaryRow.word; simp; rfl)
  have tableWidth :
      (List.ofFn fun i => angleRecordWord (lane.records i)).flatten.length = 24 := by
    exact flattened_fixed_width _ 24 (fun i => recordWidth (lane.records i))
  simp only [Lane.word, LevelledHE.writeBits, List.length_append, List.length_ofFn,
    List.length_cons, List.length_nil, tableWidth]
  decide +kernel

private theorem small_word_coefficient_at (lane : Lane small) (before after : List Bool) (j : ℕ)
    (hbefore : before.length = j * 37) :
    lanePolynomialFromWord 1 12 1 j (before ++ lane.word ++ after) =
      lanePolynomialFromWord 1 12 1 0 lane.word := by
  have hwidth := small_vote_lane_width lane
  have hdrop : (before ++ lane.word ++ after).drop (j * 37) = lane.word ++ after := by
    rw [← hbefore, List.append_assoc, List.drop_append_length]
  have atOffset (i : ℕ) (hi : i < 37) :
      (before ++ lane.word ++ after)[j * 37 + i]? = lane.word[i]? := by
    rw [← List.getElem?_drop, hdrop, List.getElem?_append_left (by omega)]
  unfold lanePolynomialFromWord
  simp only [show 1 + (1 + 1 * (1 + 1)) * 12 = 37 by decide, hdrop, Nat.zero_mul, Nat.zero_add,
    List.drop_zero, List.take_append_of_le_length (by omega : 12 ≤ lane.word.length)]
  rw [atOffset 12 (by decide)]
  congr 1
  funext i k
  simp only [Nat.add_assoc]
  congr 1
  · funext coordinate
    rw [atOffset _ (by omega)]
  · rw [atOffset _ (by omega)]

private theorem small_word_coefficient_reads {m : ℕ} (lanes : Fin m → Lane small)
    (before after : List Bool) (start : ℕ) (hbefore : before.length = start * 37) :
    ((List.range m).map fun j => lanePolynomialFromWord 1 12 1 (start + j)
      (before ++ (List.ofFn fun i => (lanes i).word).flatten ++ after)) =
      List.ofFn (fun i => lanePolynomialFromWord 1 12 1 0 (lanes i).word) := by
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let words := List.ofFn (fun i => (lanes i).word)
  have hj : j < m := by simpa using hj₁
  have hjw : j < words.length := by simpa [words] using hj
  have prefixWidth : (before ++ (words.take j).flatten).length = (start + j) * 37 := by
    have widths : List.length ∘ (fun i => (lanes i).word) = (fun _ => 37) :=
      funext fun i => small_vote_lane_width (lanes i)
    simp only [List.length_append, hbefore, List.length_flatten, List.map_take, words,
      List.map_ofFn, widths, List.ofFn_const, List.take_replicate,
      Nat.min_eq_left (Nat.le_of_lt hj), List.sum_replicate_nat, Nat.add_mul]
  have splitWord : before ++ words.flatten ++ after =
      (before ++ (words.take j).flatten) ++
        (lanes ⟨j, hj⟩).word ++ ((words.drop (j + 1)).flatten ++ after) := by
    conv_lhs => rw [← List.take_append_drop j words, List.flatten_append, List.drop_eq_getElem_cons hjw]
    simp [words, List.append_assoc]
  change lanePolynomialFromWord 1 12 1 (start + j) (before ++ words.flatten ++ after) =
    lanePolynomialFromWord 1 12 1 0 (lanes ⟨j, hj⟩).word
  rw [splitWord, small_word_coefficient_at _ _ _ _ prefixWidth]

private theorem quarterGridHighRow (bits : ℕ) (usesKey outcome : Bool) :
    laneReadPolynomial 1 (bits + 1) 1 (2 ^ (bits + 1) / 4) outcome
      (fun _ k => ⟨fun _ => usesKey && (k.val == bits), false⟩) =
      let polynomial : BinaryPolynomial 1 := if usesKey then [{0}] else []
      if outcome then BinaryPolynomial.toggle polynomial ∅ else polynomial := by
  let target := 2 ^ bits
  have pos : 0 < target := Nat.pow_pos (by decide)
  have half : 2 ^ (bits + 1) / 2 = target := by
    simp [target, pow_succ]
  have offset : res (((2 ^ (bits + 1) / 4 : ℕ) : ℤ) - ((2 ^ (bits + 1) / 4 : ℕ) : ℤ))
      (2 ^ (bits + 1)) = 0 := by simp [res]
  have initial (m : ℕ) :
      (Array.ofFn fun j : Fin (m + 1) => if binomialParity 0 j.val then [∅] else []) =
        elementaryZero m := by
    simp [elementaryZero, binomialParity, eq_comm]
  unfold laneReadPolynomial
  simp only [half, offset, initial, show List.finRange 1 = [0] by decide, List.foldl_cons,
    List.foldl_nil]
  rw [List.finRange_succ_last, List.foldl_append]
  have zeroFold :
      ((List.finRange bits).map Fin.castSucc).foldl (fun acc k =>
        multiplyReadFactor target (2 ^ k.val)
          (BinaryPolynomial.affine (⟨fun _ => usesKey && (k.val == bits), false⟩ : BinaryRow 1)) acc)
        (elementaryZero target) = elementaryZero target := by
    rw [List.foldl_map]
    apply List.foldlRecOn (motive := fun coefficients => coefficients = elementaryZero target)
    · rfl
    · intro coefficients h k _
      rw [h]
      have hk : k.val ≠ bits := k.isLt.ne
      have rowZero : BinaryPolynomial.affine (⟨fun _ => usesKey && (k.val == bits), false⟩ :
          BinaryRow 1) = [] := by simp [BinaryPolynomial.affine, hk]
      rw [show (Fin.castSucc k).val = k.val from rfl, rowZero, multiplyZero]
  rw [zeroFold]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_last, beq_self_eq_true, Bool.and_true]
  have coefficient :
      (multiplyReadFactor target target
        (BinaryPolynomial.affine (⟨fun _ => usesKey, false⟩ : BinaryRow 1))
        (elementaryZero target))[target]?.getD [] = (if usesKey then [{0}] else []) := by
    simp only [multiplyReadFactor, Array.getElem?_ofFn, Nat.lt_succ_self, dite_true, Option.getD_some,
      Nat.le_refl, ite_true, Nat.sub_self]
    cases usesKey <;>
      simp [elementaryZero, Nat.ne_of_gt pos, BinaryPolynomial.affine,
        List.finRange, BinaryPolynomial.add, BinaryPolynomial.mul, BinaryPolynomial.toggle]
  rw [coefficient]

private theorem voteLane_coefficients (usesKey outcome : Bool) :
    lanePolynomialFromWord 1 12 1 0 (voteLane usesKey outcome).word =
      let polynomial : BinaryPolynomial 1 := if usesKey then [{0}] else []
      if outcome then BinaryPolynomial.toggle polynomial ∅ else polynomial := by
  let word := (voteLane usesKey outcome).word
  have angle : LevelledHE.natOfBits (word.take 12) = 1024 := by
    cases usesKey <;> cases outcome <;> decide +kernel
  have measurement : word[12]?.getD false = outcome := by
    cases usesKey <;> cases outcome <;> decide +kernel
  have records :
      (fun (i : Fin 1) (k : Fin 12) =>
        (⟨fun (j : Fin 1) => word[13 + (i.val * 12 + k.val) * 2 + j.val]?.getD false,
          word[13 + (i.val * 12 + k.val) * 2 + 1]?.getD false⟩ : BinaryRow 1)) =
      fun _ k => ⟨fun _ => usesKey && (k.val == 11), false⟩ := by
    funext i k
    congr 1
    · funext j
      fin_cases j
      fin_cases i
      fin_cases k <;> cases usesKey <;> cases outcome <;> rfl
    · fin_cases i
      fin_cases k <;> cases usesKey <;> cases outcome <;> rfl
  change laneReadPolynomial 1 12 1 (LevelledHE.natOfBits (word.take 12)) (word[12]?.getD false)
    (fun i k => ⟨fun j => word[13 + (i.val * 12 + k.val) * 2 + j.val]?.getD false,
      word[13 + (i.val * 12 + k.val) * 2 + 1]?.getD false⟩) = _
  rw [angle, measurement, records]
  exact quarterGridHighRow 11 usesKey outcome

section RepeatedVote

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000 in
private theorem pascalSmall :
    ∀ (t j : Fin 201),
      binomialParity (t.val + 1) (j.val + 1) =
        (binomialParity t.val (j.val + 1) ^^ binomialParity t.val j.val) := by
  decide +kernel

/-- For positive degrees the elementary coefficients have the same monomial,
with multiplicity given by Pascal parity. The degree-zero coefficient is one. -/
private def repeatedReadCoefficients (I : Finset (Fin 1)) (t : ℕ) : Array (BinaryPolynomial 1) :=
  Array.ofFn fun j : Fin 202 =>
    if j.val = 0 then [∅] else if binomialParity t j.val then [I] else []

private theorem zeroReadStep (coefficients : Array (BinaryPolynomial 1))
    (h : coefficients.size = 202) : multiplyReadFactor 201 1 [] coefficients = coefficients := by
  apply Array.ext_getElem?
  intro j
  simp only [multiplyReadFactor, Array.getElem?_ofFn]
  by_cases hj : j < 202
  · rw [dite_eq_left hj, Array.getElem?_eq_getElem (h.symm ▸ hj)]
    simp [BinaryPolynomial.mul, BinaryPolynomial.add]
  · rw [dite_eq_right hj, Array.getElem?_eq_none (by omega)]

private theorem repeatedReadStep (I : Finset (Fin 1)) (t : ℕ) (ht : t < 201) :
    multiplyReadFactor 201 1 [I] (repeatedReadCoefficients I t) = repeatedReadCoefficients I (t + 1) := by
  apply Array.ext_getElem?
  intro j
  simp only [multiplyReadFactor, repeatedReadCoefficients, Array.getElem?_ofFn]
  by_cases hj : j < 202
  · simp only [dite_eq_left hj, Option.getD_some]
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < 201 := by omega
      have lower : j < 202 := by omega
      have pascal := pascalSmall ⟨t, ht⟩ ⟨j, hj'⟩
      rw [pascal]
      simp only [Nat.succ_ne_zero, ite_false, Nat.le_add_left,
        Nat.add_sub_cancel, dite_eq_left lower, Option.getD_some, ite_true]
      cases j with
      | zero =>
        cases binomialParity t 1 <;>
          simp [binomialParity, BinaryPolynomial.add, BinaryPolynomial.mul,
            BinaryPolynomial.toggle]
      | succ j =>
        cases binomialParity t (j + 1 + 1) <;>
          cases binomialParity t (j + 1) <;>
          simp [BinaryPolynomial.add, BinaryPolynomial.mul, BinaryPolynomial.toggle]
  · simp [hj]

private theorem repeatedReadFold (I : Finset (Fin 1)) (t : ℕ) (ht : t ≤ 201) :
    (List.replicate t ([I] : BinaryPolynomial 1)).foldl
      (fun coeff factor => multiplyReadFactor 201 1 factor coeff) (repeatedReadCoefficients I 0) =
        repeatedReadCoefficients I t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ', List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    exact repeatedReadStep I t (by omega)

/-- Nonzero entries of the symmetric coefficient table for the 201-input majority. -/
private def activeMajorityCoefficient (i : ℕ) : Bool := decide (101 ≤ i ∧ i ≤ 128 ∧ (i - 101) % 8 < 4)

set_option maxHeartbeats 2000000 in
private theorem activeMajorityRecurrence :
    ∀ t : Fin 202,
      (decide (201 < 2 * t.val) ^^ ((List.range t.val).foldl (fun sum r =>
        sum ^^ (binomialParity t.val r && activeMajorityCoefficient r)) false)) = activeMajorityCoefficient t.val := by
  decide +kernel

private theorem majoritySymmetric201 :
    majoritySymmetricCoefficients 201 = Array.ofFn (fun j : Fin 202 => activeMajorityCoefficient j.val) := by
  unfold majoritySymmetricCoefficients
  suffices ∀ (n : ℕ), n ≤ 202 →
    (List.range n).foldl (fun coefficients t =>
      let lower := (List.range t).foldl (fun sum r =>
        sum ^^ (binomialParity t r && coefficients[r]?.getD false)) false
      coefficients.push (decide (201 < 2 * t) ^^ lower)) #[] =
    Array.ofFn (fun j : Fin n => activeMajorityCoefficient j.val) from this 202 (by decide)
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have lower (indices : List ℕ) (h : ∀ r ∈ indices, r < n) (init : Bool) :
        indices.foldl (fun sum r =>
          sum ^^ (binomialParity n r &&
            (Array.ofFn (fun j : Fin n => activeMajorityCoefficient j.val))[r]?.getD false)) init =
        indices.foldl (fun sum r => sum ^^ (binomialParity n r && activeMajorityCoefficient r)) init := by
      induction indices generalizing init with
      | nil => rfl
      | cons r indices ih' =>
        simp only [List.foldl_cons]
        rw [ih' (fun j hj => h j (by simp [hj]))]
        simp only [Array.getElem?_ofFn, dite_eq_left (h r (by simp)), Option.getD_some]
    rw [lower (List.range n) (fun _ h => List.mem_range.mp h)]
    dsimp only
    rw [show (decide (201 < 2 * n) ^^ ((List.range n).foldl (fun sum r =>
      sum ^^ (binomialParity n r && activeMajorityCoefficient r)) false)) = activeMajorityCoefficient n
        from activeMajorityRecurrence ⟨n, by omega⟩]
    exact (Array.ofFn_succ (f := fun j : Fin (n + 1) => activeMajorityCoefficient j.val)).symm

private theorem reduceRepeatedMajority (I : Finset (Fin 1)) (t j : ℕ)
    (selection : (List.range 202).filter (fun i => activeMajorityCoefficient i && binomialParity t i) = [j]) :
    (List.range 202).foldl (fun acc i =>
      if (majoritySymmetricCoefficients 201)[i]?.getD false
      then BinaryPolynomial.add acc ((repeatedReadCoefficients I t)[i]?.getD []) else acc) [] = [I] := by
  rw [majoritySymmetric201]
  have reduce (indices : List ℕ) (h : ∀ i ∈ indices, i < 202) (acc : BinaryPolynomial 1) :
      indices.foldl (fun acc i =>
        if (Array.ofFn (fun j : Fin 202 => activeMajorityCoefficient j.val))[i]?.getD false
        then BinaryPolynomial.add acc ((repeatedReadCoefficients I t)[i]?.getD []) else acc) acc =
      indices.foldl (fun acc i => if activeMajorityCoefficient i && binomialParity t i
        then BinaryPolynomial.toggle acc I else acc) acc := by
    induction indices generalizing acc with
    | nil => rfl
    | cons i indices ih =>
      have hi : i < 202 := h i (by simp)
      have hi' : ∀ j ∈ indices, j < 202 := fun j hj => h j (by simp [hj])
      simp only [List.foldl_cons]
      rw [ih hi']
      simp only [Array.getElem?_ofFn, dite_eq_left hi, repeatedReadCoefficients, Option.getD_some]
      have step :
          (if activeMajorityCoefficient i then
            BinaryPolynomial.add acc (if i = 0 then [∅] else if binomialParity t i then [I] else [])
           else acc) = (if activeMajorityCoefficient i && binomialParity t i
            then BinaryPolynomial.toggle acc I else acc) := by
        by_cases hz : i = 0
        · subst i
          rfl
        · cases activeMajorityCoefficient i <;> cases binomialParity t i <;>
            simp [hz, BinaryPolynomial.add]
      rw [step]
  rw [reduce (List.range 202) (fun _ h => List.mem_range.mp h), ← List.foldl_filter, selection]
  rfl

private theorem repeatedReadStart (I : Finset (Fin 1)) :
    (Array.ofFn (fun j : Fin 202 => if j.val = 0 then [∅] else [])) = repeatedReadCoefficients I 0 := by
  unfold repeatedReadCoefficients
  congr 1
  funext j
  by_cases hj : j.val = 0 <;> simp [binomialParity, hj, eq_comm]

set_option maxHeartbeats 1000000 in
private theorem majorityCopies (I : Finset (Fin 1)) (t j : ℕ) (bound : t ≤ 201)
    (selection : (List.range 202).filter (fun i => activeMajorityCoefficient i && binomialParity t i) = [j]) :
    majorityReadPolynomial (List.replicate t ([I] : BinaryPolynomial 1) ++
      List.replicate (201 - t) []) = [I] := by
  let reads := List.replicate t ([I] : BinaryPolynomial 1) ++ List.replicate (201 - t) []
  have hlen : reads.length = 201 := by
    simp only [reads, List.length_append, List.length_replicate]
    omega
  change majorityReadPolynomial reads = [I]
  unfold majorityReadPolynomial
  rw [hlen]
  dsimp only [reads]
  simp only [repeatedReadStart I, List.foldl_append, repeatedReadFold I t bound]
  have zero (n : ℕ) :
      (List.replicate n ([] : BinaryPolynomial 1)).foldl
        (fun coeff factor => multiplyReadFactor 201 1 factor coeff) (repeatedReadCoefficients I t) =
        repeatedReadCoefficients I t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, zeroReadStep _ (by simp [repeatedReadCoefficients]), ih]
  rw [zero]
  exact reduceRepeatedMajority I t j selection

private theorem keyBitMajority :
    majorityReadPolynomial (List.replicate 101 ([{0}] : BinaryPolynomial 1) ++
      List.replicate 100 []) = [{0}] :=
  majorityCopies {0} 101 101 (by decide) (by decide +kernel)

private theorem oneMajority :
    majorityReadPolynomial (List.replicate 201 ([∅] : BinaryPolynomial 1)) = [∅] :=
  majorityCopies ∅ 201 128 (by decide) (by decide +kernel)

end RepeatedVote

private theorem keyBitVoteReads :
    (List.ofFn fun i => lanePolynomialFromWord 1 12 1 0 (keyBitLanes i).word) =
      List.replicate 101 ([{0}] : BinaryPolynomial 1) ++ List.replicate 100 [] := by
  rw [List.ofFn_add (n := 101) (m := 100)]
  have first (i : Fin 101) :
      lanePolynomialFromWord 1 12 1 0 (keyBitLanes (i.castLE (by decide : 101 ≤ 201))).word =
        ([{0}] : BinaryPolynomial 1) := by
    simp [keyBitLanes, i.isLt, voteLane_coefficients]
  have second (i : Fin 100) :
      lanePolynomialFromWord 1 12 1 0 (keyBitLanes (i.natAdd 101)).word = [] := by
    have threshold : ¬ 101 + i.val < 101 := by omega
    simp [keyBitLanes, threshold, voteLane_coefficients]
  simp only [first, second, List.ofFn_const]

private theorem identityVotePolynomial (after : List Bool) :
    majorityReadPolynomial ((List.range 201).map fun j => lanePolynomialFromWord 1 12 1 j
        ((List.ofFn fun i => (keyBitLanes i).word).flatten ++ after)) = [{0}] := by
  have reads := small_word_coefficient_reads keyBitLanes [] after 0 rfl
  simp only [List.nil_append, Nat.zero_add, keyBitVoteReads] at reads
  rw [reads, keyBitMajority]

private theorem nandRightVotePolynomial :
    majorityReadPolynomial ((List.range 201).map fun j => lanePolynomialFromWord 1 12 1 (201 + j)
        ((List.ofFn fun i => (keyBitLanes i).word).flatten ++
          (List.ofFn fun _ : Fin 201 => (voteLane false true).word).flatten)) = [∅] := by
  have prefixLength : (List.ofFn fun i => (keyBitLanes i).word).flatten.length = 201 * 37 :=
    flattened_fixed_width _ 37 (fun i => small_vote_lane_width (keyBitLanes i))
  have reads := small_word_coefficient_reads
    (fun _ : Fin 201 => voteLane false true) _ [] 201 prefixLength
  simp only [List.append_nil] at reads
  rw [reads]
  simp only [voteLane_coefficients, Bool.false_eq_true, ite_false, ite_true, List.ofFn_const]
  exact oneMajority

/-- The majority has 101 reads of the key bit and 100 zero reads. Its coefficient word
keeps the singleton. -/
private theorem key_bit_identity_coefficients :
    dictionaryCoefficientWord keyBitIdentityVote.coefficientInput = [false, true] := by
  change dictionaryCoefficientWord
    (1, 12, 1, false, (List.ofFn fun i => (keyBitLanes i).word).flatten) = _
  simp only [dictionaryCoefficientWord, Bool.false_eq_true, ite_false,
    toyOrder _ (by decide : 1 ≤ 201 * 2 ^ 12)]
  have majority := identityVotePolynomial []
  simp only [List.append_nil] at majority
  rw [majority]
  decide +kernel

/-- NAND with the constant-one vote complements the key bit, so it keeps both monomials. -/
private theorem key_bit_nand_coefficients :
    dictionaryCoefficientWord keyBitNandVote.coefficientInput = [true, true] := by
  change dictionaryCoefficientWord
    (1, 12, 1, true, (List.ofFn fun i => (keyBitLanes i).word).flatten ++
      (List.ofFn fun _ : Fin 201 => (voteLane false true).word).flatten) = _
  simp only [dictionaryCoefficientWord, toyOrder _ (by decide : 1 ≤ 201 * 2 ^ 12)]
  rw [identityVotePolynomial, nandRightVotePolynomial]
  decide +kernel

/-- The computed dictionary coefficients select the same slots used by Eval, in order. -/
private theorem key_bit_coefficients_select_pairs :
    selectActionPairs small (dictionaryCoefficients small keyBitIdentityVote)
        (fun j => (10 + j.val, 20 + j.val)) = [(11, 21)] ∧
      selectActionPairs small (dictionaryCoefficients small keyBitNandVote)
        (fun j => (10 + j.val, 20 + j.val)) = [(10, 20), (11, 21)] := by
  change selectFixture (dictionaryCoefficientWord keyBitIdentityVote.coefficientInput) = _ ∧
    selectFixture (dictionaryCoefficientWord keyBitNandVote.coefficientInput) = _
  rw [key_bit_identity_coefficients, key_bit_nand_coefficients]
  exact ⟨coefficient_pair_order.2, coefficient_pair_order.1⟩

end Coefficients

open Cslib.Quantum Matrix

section Fusion

private theorem singleton_placement_hadamard :
    place (oneWire (0 : Fin 1)) Gate.hadamard = Gate.hadamard := by
  apply Subtype.ext
  ext y x
  rw [place_apply, ite_eq_left]
  · have hr (w : QWord 1) : w ∘ oneWire 0 = w := by
      funext i
      exact congrArg w (Subsingleton.elim _ _)
    rw [hr, hr]
  · intro j h
    exact (h ⟨0, Subsingleton.elim _ _⟩).elim

private theorem zero_phase_preparation :
    (Density.basis (fun _ : Fin 1 => false)).applyUnitary Gate.hadamard =
      LevelledHE.P2.equatorialDensity 0 := by
  have hphase : turnPhaseGate 0 = 1 := by
    apply Subtype.ext
    change diagonal (fun x : QWord 1 => if x 0 then turnPhase 0 else 1) = 1
    simp [turnPhase, ← diagonal_one]
  apply Subtype.ext
  simp only [LevelledHE.P2.equatorialDensity, equatorial, hphase, one_mul,
    Density.applyUnitary, Density.basis, star_eq_conjTranspose, mul_pureState_mul_conjTranspose]
  rfl

/-- The exact empty fusion run prepares the accumulator in the plus state and returns
zero frequency with an empty measurement record. -/
theorem empty_fusion_law :
    (fusionProgram 2 2 2 0 Fin.elim0).runExact two (fusionInput Fin.elim0) =
      PMF.pure ([], (0 : ZMod 2), LevelledHE.P2.equatorialDensity 0) := by
  change PMF.pure ([], (0 : ZMod 2),
    (Density.basis (fun _ : Fin 1 => false)).applyUnitary
      (place (oneWire 0) Gate.hadamard)) = _
  rw [singleton_placement_hadamard, zero_phase_preparation]

open LevelledHE.Sanity.P2.Quantum (apply_basis measure_basis)

def oneInputFusion : Program 1 0 2 (ZMod 3) := fusionProgram 1 0 3 1 (fun _ => 1)

def fusedFrequencyBits (value : ZMod 3) : List Bool :=
  [value.val.testBit 0, value.val.testBit 1]

/-- The controller initializes wire zero, applies CNOT from zero to one, and reads wire one.
The output is one on the false branch and two on the true branch modulo three. -/
theorem fusion_commands :
    oneInputFusion.command fusedFrequencyBits 0 [] =
      some ([false, false, true] ++ encPaperGate (.h 0)) ∧
    oneInputFusion.command fusedFrequencyBits 1 [] =
      some ([false, false, true] ++ encPaperGate (.cnot 0 1)) ∧
    oneInputFusion.command fusedFrequencyBits 2 [] = some ([false, true, false] ++ encNat 1) ∧
    oneInputFusion.command fusedFrequencyBits 3 [false] = some [false, false, false, true, false] ∧
    oneInputFusion.command fusedFrequencyBits 3 [true] = some [false, false, false, false, true] := by
  decide +kernel

private theorem update_eq {n : ℕ} (w : Fin n) (x y : QWord n) (b : Bool) :
    y = Function.update x w b ↔ y w = b ∧ (∀ j, j ≠ w → y j = x j) := by
  constructor
  · rintro rfl
    simp [Function.update]
  · rintro ⟨atWire, offWire⟩
    funext j
    by_cases h : j = w
    · simpa [h] using atWire
    · simpa [Function.update_of_ne h] using offWire j h

private theorem placedCnotColumn {n : ℕ} (wires : Fin 2 ↪ Fin n) (x y : QWord n) :
    (place wires Gate.cnot).val y x =
      if y = Function.update x (wires 1) (x (wires 1) ^^ x (wires 0)) then 1 else 0 := by
  simp only [place_apply, update_eq]
  unfold Gate.cnot Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if ∀ j, (¬∃ i, wires i = j) → y j = x j then
    (if y ∘ wires = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0) then 1 else 0)
    else 0) = _
  have localEq : (y ∘ wires) = Function.update (x ∘ wires) 1 ((x ∘ wires) 1 ^^ (x ∘ wires) 0) ↔
      y (wires 1) = (x (wires 1) ^^ x (wires 0)) ∧ y (wires 0) = x (wires 0) := by
    constructor
    · intro h
      exact ⟨congrFun h 1, congrFun h 0⟩
    · rintro ⟨h1, h0⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  simp only [localEq]
  have off : (∀ j, j ≠ wires 1 → y j = x j) ↔
      y (wires 0) = x (wires 0) ∧ (∀ j, (¬∃ i, wires i = j) → y j = x j) := by
    constructor
    · intro h
      refine ⟨h _ (fun eq => (by decide : (0 : Fin 2) ≠ 1) (wires.injective eq)), ?_⟩
      exact fun j hj => h j (fun eq => hj ⟨1, eq.symm⟩)
    · rintro ⟨h₀, h⟩ j hj
      by_cases h0 : wires 0 = j
      · rwa [← h0]
      · apply h j
        rintro ⟨i, hi⟩
        fin_cases i
        · exact h0 hi
        · exact hj hi.symm
  simp only [off]
  aesop

private theorem fusionStep_basis (execute : RunPrimitive 1 0 2) (control target : Fin 2)
    (distinct : control ≠ target) (x : QWord 2) :
    let y := Function.update x target (x target ^^ x control)
    (fusionStep control target distinct).runWith execute (Density.basis x) 0 [] =
      PMF.pure ([y target], y target, Density.basis y) := by
  dsimp only
  let code := PaperGate.cnot control target
  have valid : code.WellFormed 2 :=
    ⟨control.isLt, target.isLt, fun h => distinct (Fin.ext h)⟩
  have applied : (Density.basis x).applyUnitary (code.matrix valid) =
      Density.basis (Function.update x target (x target ^^ x control)) := by
    apply apply_basis
    intro z
    simp only [code, PaperGate.matrix.eq_def]
    apply placedCnotColumn
  change (Program.gate code valid (Program.measure target Program.done)).runWith execute
    (Density.basis x) 0 [] = _
  simp [Program.runWith, applied, measure_basis]

/-- Reversing control and target leaves the same input basis state unchanged. -/
theorem fusion_wire_direction (execute : RunPrimitive 1 0 2) :
    (fusionStep 0 1 (by decide)).runWith execute (Density.basis ![true, false]) 0 [] =
      PMF.pure ([true], true, Density.basis ![true, true]) ∧
    (fusionStep 1 0 (by decide)).runWith execute (Density.basis ![true, false]) 0 [] =
      PMF.pure ([true], true, Density.basis ![true, false]) := by
  let x : QWord 2 := ![true, false]
  constructor
  · rw [fusionStep_basis]
    have h : Function.update x 1 (x 1 ^^ x 0) = ![true, true] := by
      decide +kernel
    rw [h]
    rfl
  · rw [fusionStep_basis]
    have h : Function.update x 0 (x 0 ^^ x 1) = ![true, false] := by
      decide +kernel
    rw [h]
    rfl

open scoped Kronecker

private noncomputable def phaseAmplitude (φ : ℝ) (bit : Bool) : ℂ :=
  if bit then turnPhase φ else 1

private theorem invSqrtTwoSquared :
    ((↑(Real.sqrt 2))⁻¹ : ℂ) * ((↑(Real.sqrt 2))⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem unitary_ket_entry {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitaryGroup I ℂ) (x y : I) : (unitaryEquiv U (ket x)).ofLp y = U.val y x := by
  simp [Matrix.mulVec, dotProduct]

private theorem phase_amp_conj (φ : ℝ) (bit : Bool) :
    star (phaseAmplitude φ bit) = phaseAmplitude (-φ) bit := by
  cases bit
  · simp [phaseAmplitude]
  · unfold phaseAmplitude turnPhase
    simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring

private theorem phase_amp_unit (φ : ℝ) (bit : Bool) :
    phaseAmplitude φ bit * star (phaseAmplitude φ bit) = 1 := by
  cases bit
  · simp [phaseAmplitude]
  · rw [phase_amp_conj]
    simp only [phaseAmplitude, ↓reduceIte, turnPhase, ← Complex.exp_add]
    rw [show (↑(2 * Real.pi * φ) * Complex.I + ↑(2 * Real.pi * -φ) * Complex.I : ℂ) = 0 by
      push_cast; ring, Complex.exp_zero]

private theorem phase_entry (φ : ℝ) (x y : QWord 1) :
    (LevelledHE.P2.equatorialDensity φ).val x y =
      phaseAmplitude φ (x 0) * star (phaseAmplitude φ (y 0)) / 2 := by
  have amp (w : QWord 1) :
      (equatorial φ false).ofLp w = phaseAmplitude φ (w 0) * ((↑(Real.sqrt 2))⁻¹ : ℂ) := by
    rw [equatorial, unitary_ket_entry]
    change (diagonal (fun x : QWord 1 => phaseAmplitude φ (x 0)) * Gate.hadamard.val) w
      (fun _ => false) = _
    rw [diagonal_mul, Gate.hadamard_apply]
    simp
  change pureState (equatorial φ false) x y = _
  rw [pureState_apply, amp, amp, star_mul, show star ((↑(Real.sqrt 2))⁻¹ : ℂ) =
    ((↑(Real.sqrt 2))⁻¹ : ℂ) by simp]
  calc
    _ = (phaseAmplitude φ (x 0) * star (phaseAmplitude φ (y 0))) *
        (((↑(Real.sqrt 2))⁻¹ : ℂ) * ((↑(Real.sqrt 2))⁻¹ : ℂ)) := by ring
    _ = _ := by rw [invSqrtTwoSquared]; ring

private theorem phase_zero_entry (x y : QWord 1) :
    (LevelledHE.P2.equatorialDensity 0).val x y = 1 / 2 := by
  rw [phase_entry]
  simp [phaseAmplitude, turnPhase]

private theorem fusion_input_entry {m : ℕ} (phases : Fin (m + 1) → ℝ)
    (x y : QWord (1 + (m + 1))) :
    (fusionInput phases).val x y =
      (fusionInput (fun i : Fin m => phases i.castSucc)).val (fun i => x (Fin.castAdd 1 i))
        (fun i => y (Fin.castAdd 1 i)) *
      (LevelledHE.P2.equatorialDensity (phases (Fin.last m))).val
        (fun i => x (Fin.natAdd (1 + m) i)) (fun i => y (Fin.natAdd (1 + m) i)) := rfl

/-- The two different phases occupy input wires 1 and 2 respectively. The two
off-diagonal entries distinguish reversal without treating the register as a classical word. -/
theorem fusion_input_wire_order (φ ψ : ℝ) :
    (fusionInput ![φ, ψ]).val ![false, true, false] ![false, false, false] = turnPhase φ / 4 ∧
    (fusionInput ![φ, ψ]).val ![false, false, true] ![false, false, false] = turnPhase ψ / 4 := by
  simp only [fusion_input_entry (m := 1), fusion_input_entry (m := 0)]
  simp only [fusionInput, LevelledHE.Sanity.P2.Quantum.basis_entry, phase_entry]
  change (if (fun _ : Fin 1 => false) = (fun _ => false) ∧
      (fun _ : Fin 1 => false) = (fun _ => false) then (1 : ℂ) else 0) *
      (phaseAmplitude φ true * star (phaseAmplitude φ false) / 2) *
      (phaseAmplitude ψ false * star (phaseAmplitude ψ false) / 2) = _ ∧
    (if (fun _ : Fin 1 => false) = (fun _ => false) ∧
      (fun _ : Fin 1 => false) = (fun _ => false) then (1 : ℂ) else 0) *
      (phaseAmplitude φ false * star (phaseAmplitude φ false) / 2) *
      (phaseAmplitude ψ true * star (phaseAmplitude ψ false) / 2) = _
  constructor <;> simp [phaseAmplitude] <;> ring

private theorem apply_permutation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (U : unitaryGroup I ℂ) (perm : Equiv.Perm I)
    (entry : ∀ y x, U.val y x = if y = perm x then 1 else 0) :
    ρ.applyUnitary U = ρ.reindex perm.symm := by
  apply Subtype.ext
  ext i j
  have charge (x k : I) : x = perm k ↔ perm.symm x = k := by
    rw [Equiv.symm_apply_eq]
  have left (x y : I) : (U.val * ρ.val) x y = ρ.val (perm.symm x) y := by
    simp only [Matrix.mul_apply, entry, charge, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  change (U.val * ρ.val * star U.val) i j = ρ.val (perm.symm i) (perm.symm j)
  simp only [Matrix.mul_apply, left, Matrix.star_apply, entry, charge,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

private def cnotTwo : Equiv.Perm (QWord 2) where
  toFun w := ![w 0, w 1 ^^ w 0]
  invFun w := ![w 0, w 1 ^^ w 0]
  left_inv w := by funext j; fin_cases j <;> simp
  right_inv w := by funext j; fin_cases j <;> simp

private theorem cnot_two_matrix (x y : QWord 2) :
    ((PaperGate.cnot 0 1).matrix (by unfold PaperGate.WellFormed; decide : (PaperGate.cnot 0 1).WellFormed 2)).val y x =
      if y = cnotTwo x then 1 else 0 := by
  rw [PaperGate.matrix.eq_def, placedCnotColumn]
  change (if y = Function.update x 1 (x 1 ^^ x 0) then (1 : ℂ) else 0) = _
  have update : Function.update x 1 (x 1 ^^ x 0) = cnotTwo x := by
    funext j
    fin_cases j <;> simp [cnotTwo]
  rw [update]

private theorem fusion_prepare (φ : ℝ) :
    (fusionInput ![φ]).applyUnitary ((PaperGate.h 0).matrix (by unfold PaperGate.WellFormed; decide : (PaperGate.h 0).WellFormed 2)) =
      ((LevelledHE.P2.equatorialDensity 0).tensor
        (LevelledHE.P2.equatorialDensity φ)).reindex (splitWord 1 1) := by
  let e := splitWord 1 1
  let U := (PaperGate.h 0).matrix (by unfold PaperGate.WellFormed; decide : (PaperGate.h 0).WellFormed 2)
  have matrix : U.val = (Gate.hadamard.val ⊗ₖ (1 : Matrix (QWord 1) (QWord 1) ℂ)).submatrix e e := by
    ext x y
    change (place (oneWire (0 : Fin 2)) Gate.hadamard).val x y = _
    rw [place_apply, submatrix_apply, kronecker_apply, Matrix.one_apply]
    have key : (∀ j : Fin 2, (¬∃ i, oneWire (0 : Fin 2) i = j) → x j = y j) ↔
        (e x).2 = (e y).2 := by
      have atOne : (e x).2 = (e y).2 ↔ x 1 = y 1 := by
        constructor
        · exact fun h => congrFun h 0
        · intro h
          funext i
          rw [Fin.eq_zero i]
          exact h
      rw [atOne]
      constructor
      · intro h
        exact h 1 (by decide)
      · intro h j m
        fin_cases j
        · exact (m ⟨0, rfl⟩).elim
        · exact h
    simp only [key, mul_ite, mul_one, mul_zero]
    split <;> rfl
  apply Subtype.ext
  change U.val * ((Density.basis (fun _ : Fin 1 => false)).val ⊗ₖ
    (LevelledHE.P2.equatorialDensity φ).val).submatrix e e * star U.val =
    ((LevelledHE.P2.equatorialDensity 0).val ⊗ₖ
    (LevelledHE.P2.equatorialDensity φ).val).submatrix e e
  rw [matrix, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_mul, mul_one]
  exact congrArg (fun m : Matrix (QWord 1) (QWord 1) ℂ =>
    (m ⊗ₖ (LevelledHE.P2.equatorialDensity φ).val).submatrix e e)
    (congrArg Subtype.val zero_phase_preparation)

private noncomputable def fusionPost (φ : ℝ) (bit : Bool) : Density (QWord 2) :=
  ((LevelledHE.P2.equatorialDensity (fusionSign bit φ)).tensor
    (Density.basis ((fun _ => bit) : OutsideWires (oneWire (0 : Fin 2))))).reindex
    (splitEquiv (oneWire (0 : Fin 2)))

private theorem fusion_post_phase (φ : ℝ) (bit : Bool) :
    WireHasPhase (0 : Fin 2) (fusionSign bit φ) (fusionPost φ bit) := by
  classical
  refine ⟨Density.basis (fun _ => bit), ?_⟩
  apply Subtype.ext
  ext x y
  simp [fusionPost, Density.reindex]


private theorem fusion_post_entry (φ : ℝ) (bit : Bool) (x y : QWord 2) :
    (fusionPost φ bit).val x y =
      if x 1 = bit ∧ y 1 = bit then
        phaseAmplitude (fusionSign bit φ) (x 0) *
          star (phaseAmplitude (fusionSign bit φ) (y 0)) / 2
      else 0 := by
  have compare (w : QWord 2) :
      (fun j : {j // ¬∃ i, oneWire (0 : Fin 2) i = j} => w j.val) = (fun _ => bit) ↔
        w 1 = bit := by
    constructor
    · intro h
      exact congrFun h ⟨1, by decide⟩
    · intro h
      funext j
      have hj : j.val = 1 := by
        have nonzero : j.val.val ≠ 0 := fun eq => j.property ⟨0, (Fin.ext eq).symm⟩
        have limit := j.val.isLt
        exact Fin.ext (by omega)
      simpa only [hj] using h
  change (LevelledHE.P2.equatorialDensity (fusionSign bit φ)).val (x ∘ oneWire 0)
    (y ∘ oneWire 0) *
    (Density.basis ((fun _ => bit) : OutsideWires (oneWire (0 : Fin 2)))).val
      (fun j => x j.val) (fun j => y j.val) = _
  simp only [LevelledHE.Sanity.P2.Quantum.basis_entry, compare, phase_entry, mul_ite, mul_one, mul_zero]
  rfl

private theorem phase_xor_gram (φ : ℝ) (bit x y : Bool) :
    phaseAmplitude φ (bit ^^ x) * star (phaseAmplitude φ (bit ^^ y)) =
      phaseAmplitude (fusionSign bit φ) x * star (phaseAmplitude (fusionSign bit φ) y) := by
  have h := phase_amp_unit φ true
  have hneg := phase_amp_unit (-φ) true
  have hc := phase_amp_conj φ true
  have hcneg := phase_amp_conj (-φ) true
  cases bit <;> cases x <;> cases y <;> simp_all [fusionSign, phaseAmplitude]

private noncomputable def oneFusionState (φ : ℝ) : Density (QWord 2) :=
  ((fusionInput ![φ]).applyUnitary ((PaperGate.h 0).matrix
    (by unfold PaperGate.WellFormed; decide : (PaperGate.h 0).WellFormed 2))).applyUnitary
    ((PaperGate.cnot 0 1).matrix (by unfold PaperGate.WellFormed; decide : (PaperGate.cnot 0 1).WellFormed 2))

private theorem one_fusion_entry (φ : ℝ) (x y : QWord 2) :
    (oneFusionState φ).val x y = (1 / 2 : ℂ) *
      (phaseAmplitude φ (x 1 ^^ x 0) * star (phaseAmplitude φ (y 1 ^^ y 0)) / 2) := by
  rw [oneFusionState, fusion_prepare, apply_permutation _ _ cnotTwo (fun y x => cnot_two_matrix x y)]
  let split := splitWord 1 1
  change (LevelledHE.P2.equatorialDensity 0).val (split (cnotTwo.symm x)).1
      (split (cnotTwo.symm y)).1 *
    (LevelledHE.P2.equatorialDensity φ).val (split (cnotTwo.symm x)).2
      (split (cnotTwo.symm y)).2 = _
  rw [phase_zero_entry, phase_entry]
  rfl

private theorem one_fusion_measure (φ : ℝ) :
    (oneFusionState φ).measure (fun w => w 1) =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, fusionPost φ bit)) := by
  apply LevelledHE.Sanity.P2.Quantum.measure_of_branches
  intro bit
  ext x y
  rw [classicalDensityBranch_apply, one_fusion_entry, Matrix.smul_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply, fusion_post_entry]
  by_cases h : x 1 = bit ∧ y 1 = bit
  · simp only [h.1, h.2, phase_xor_gram]
    norm_num [ENNReal.toReal_inv, Algebra.smul_def]
  · simp [h]

/-- Both outcomes of a one-input fusion have probability one half. They retain the plus
state with phase `φ` or `-φ` on wire zero, in tensor product with the measured target. -/
theorem one_input_fusion_law (φ : ℝ) :
    let law := (fusionProgram 2 2 3 1 (fun _ => 1)).runExact three (fusionInput ![φ])
    ∃ post : Bool → Density (QWord 2),
      law = (PMF.uniformOfFintype Bool).map (fun bit =>
        ([bit], fusionSign bit (1 : ZMod 3), post bit)) ∧
      ∀ bit, WireHasPhase (0 : Fin 2) (if bit then -φ else φ) (post bit) := by
  refine ⟨fusionPost φ, ?_, fusion_post_phase φ⟩
  change ((oneFusionState φ).measure (fun w => w 1)).bind (fun (bit, post) =>
    PMF.pure ([bit], (0 : ZMod 3) + fusionSign bit 1, post)) = _
  rw [one_fusion_measure, PMF.bind_map]
  simp only [zero_add, Function.comp_def]
  rfl

end Fusion

section PhaseRun

/- The tagged order-two action uses seven wires. Before the target measurement the pure state
has four terms, with low target bit equal to the XOR of the output and group bits. Measuring
the target leaves two terms. The second Fourier transform puts the resulting phase on wire
zero, with the measured group and target in a separate basis state. -/

open LevelledHE.Sanity.P2.Quantum (hadamard_place_entry measure_of_branches)
open LevelledHE.Sanity.P2.Primitives (two_fourier_hadamard_column)

private noncomputable abbrev invSqrtTwo : ℂ := ↑((Real.sqrt 2)⁻¹ : ℝ)

private def bitSign (b : Bool) : ℂ := if b then -1 else 1

private theorem gate_mul {n : ℕ} (ρ : Density (QWord n)) (u v : Gate n) :
    (ρ.applyUnitary u).applyUnitary v = ρ.applyUnitary (v * u) := by
  apply Subtype.ext
  simp [Density.applyUnitary, star_mul, mul_assoc]

private theorem t_fourth :
    Gate.phaseT ^ 4 = Gate.pauliZ := by
  have entry : Gate.phaseT.val = diagonal (fun x : QWord 1 =>
      if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) := by
    ext y x
    rw [Gate.phaseT_apply, diagonal_apply]
    have eq : y 0 = x 0 ↔ y = x := ⟨fun h => funext fun i => by simpa [Fin.eq_zero i] using h,
      fun h => congrFun h 0⟩
    simp_all
  apply Subtype.ext
  change Gate.phaseT.val ^ 4 = Gate.pauliZ.val
  rw [entry, diagonal_pow]
  ext y x
  rw [Gate.pauliZ_apply]
  have eq : y = x ↔ y 0 = x 0 := ⟨fun h => congrFun h 0,
    fun h => funext fun i => by simpa [Fin.eq_zero i] using h⟩
  simp only [diagonal_apply, eq]
  have exp4 : Complex.exp (Complex.I * (Real.pi / 4)) ^ 4 = -1 := by
    rw [← Complex.exp_natCast_mul,
      show (↑(4 : ℕ) * (Complex.I * (Real.pi / 4)) : ℂ) = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  cases hy : y 0 <;> cases x 0 <;> simp [hy, exp4]

private theorem hzh :
    Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not := by
  apply Subtype.ext
  ext y x
  have column : Gate.not.val y x = if y 0 = !x 0 then 1 else 0 := by
    unfold Gate.not Gate.ofInvolutive
    rw [Gate.ofPerm_apply]
    have eq : (y = fun _ => !x 0) ↔ y 0 = !x 0 := ⟨fun h => congrFun h 0,
      fun h => funext fun i => by simpa [Fin.eq_zero i] using h⟩
    exact if_congr eq rfl rfl
  rw [column, Submonoid.coe_mul, Submonoid.coe_mul]
  have z : Gate.pauliZ.val = diagonal (fun k : QWord 1 => bitSign (k 0)) := by
    ext i j
    rw [Gate.pauliZ_apply, diagonal_apply]
    have eq : i 0 = j 0 ↔ i = j := ⟨fun h => funext fun k => by simpa [Fin.eq_zero k] using h,
      fun h => congrFun h 0⟩
    simp [eq, bitSign]
  rw [z, Matrix.mul_apply]
  simp only [mul_diagonal]
  have sumEq :
      (∑ k : QWord 1, Gate.hadamard.val y k * bitSign (k 0) * Gate.hadamard.val k x) =
      ∑ b : Bool, Gate.hadamard.val y (fun _ => b) * bitSign b *
        Gate.hadamard.val (fun _ => b) x := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    intro k
    have eq : k = (fun _ => k 0) := funext fun i => by rw [Fin.eq_zero i]
    exact congrArg (fun f : QWord 1 => Gate.hadamard.val y f * bitSign (k 0) *
      Gate.hadamard.val f x) eq
  rw [sumEq, Fintype.sum_bool]
  simp only [Gate.hadamard_apply]
  cases x 0 <;> cases y 0 <;> simp [bitSign] <;> ring_nf <;>
    rw [pow_two, invSqrtTwoSquared] <;> norm_num

private theorem placed_flip {n : ℕ} (wire : Fin n) (ρ : Density (QWord n)) :
    ((((((ρ.applyUnitary (place (oneWire wire) Gate.hadamard)).applyUnitary
      (place (oneWire wire) Gate.phaseT)).applyUnitary
      (place (oneWire wire) Gate.phaseT)).applyUnitary
      (place (oneWire wire) Gate.phaseT)).applyUnitary
      (place (oneWire wire) Gate.phaseT)).applyUnitary (place (oneWire wire) Gate.hadamard)) =
    ρ.applyUnitary (place (oneWire wire) Gate.not) := by
  simp only [gate_mul, ← map_mul]
  congr 2
  calc
    _ = Gate.hadamard * (Gate.phaseT ^ 4) * Gate.hadamard := by simp [pow_succ, mul_assoc]
    _ = _ := by rw [t_fourth, hzh]

private theorem placed_not_column {n : ℕ} (wire : Fin n) (x y : QWord n) :
    (place (oneWire wire) Gate.not).val y x =
      if y = Function.update x wire (!x wire) then 1 else 0 := by
  simp only [place_apply, update_eq]
  unfold Gate.not Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  have off : ∀ j : Fin n, (¬∃ i, oneWire wire i = j) ↔ j ≠ wire := by
    intro j
    constructor
    · intro h eq
      exact h ⟨0, eq.symm⟩
    · rintro h ⟨i, hi⟩
      exact h hi.symm
  have bit : (y ∘ oneWire wire) = (fun _ => !x wire) ↔ y wire = !x wire :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  change (if ∀ j, (¬∃ i, oneWire wire i = j) → y j = x j then
    (if (y ∘ oneWire wire) = (fun _ => !x wire) then 1 else 0) else 0) = _
  simp only [bit, off]
  split_ifs <;> simp_all

private noncomputable def amplitudes {I X : Type*} [Fintype X] [DecidableEq I]
    (basis : X → I) (coef : X → ℂ) : I → ℂ :=
  fun w => ∑ x, if w = basis x then coef x else 0

private theorem evolve_amplitudes {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (U : Matrix I I ℂ) (basis : X → I) (coef : X → ℂ) (w : I) :
    (U *ᵥ amplitudes basis coef) w = ∑ x, U w (basis x) * coef x := by
  simp only [Matrix.mulVec, dotProduct, amplitudes, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext x
  simp [mul_ite]

private theorem evolve_pure {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (U : unitaryGroup I ℂ) (v : I → ℂ)
    (pure : ρ.val = pureState (WithLp.toLp 2 v)) :
    (ρ.applyUnitary U).val = pureState (WithLp.toLp 2 (U.val *ᵥ v)) := by
  simp [Density.applyUnitary, pure, star_eq_conjTranspose, mul_pureState_mul_conjTranspose]

private theorem pure_basis {I : Type*} [Fintype I] [DecidableEq I] (x : I) :
    (Density.basis x).val = pureState (WithLp.toLp 2 (amplitudes (fun _ : Unit => x) (fun _ => 1))) := by
  ext y z
  simp [LevelledHE.Sanity.P2.Quantum.basis_entry, amplitudes, pureState_apply]
  split_ifs <;> simp_all

private theorem perm_amplitudes {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (U : Matrix I I ℂ) (basis next : X → I) (coef : X → ℂ)
    (col : ∀ w x, U w (basis x) = if w = next x then 1 else 0) :
    U *ᵥ amplitudes basis coef = amplitudes next coef := by
  funext w
  simp [evolve_amplitudes, col, amplitudes, ite_mul]

private theorem hadamard_column {n : ℕ} (wire : Fin n) (x y : QWord n) :
    (place (oneWire wire) Gate.hadamard).val y x =
      ∑ b : Bool, if y = Function.update x wire b then bitSign (b && x wire) * invSqrtTwo else 0 := by
  change ((PaperGate.h wire.val).matrix wire.isLt).val y x = _
  rw [hadamard_place_entry]
  have same (b) := update_eq wire x y b
  simp only [same, Fintype.sum_bool]
  cases y wire <;> by_cases eq : ∀ j, j ≠ wire → y j = x j <;> simp [bitSign, eq]

private theorem hadamard_amplitudes {n : ℕ} {X : Type*} [Fintype X]
    (wire : Fin n) (basis : X → QWord n) (coef : X → ℂ) :
    (place (oneWire wire) Gate.hadamard).val *ᵥ amplitudes basis coef =
      amplitudes (fun xb : X × Bool => Function.update (basis xb.1) wire xb.2)
        (fun xb => bitSign (xb.2 && basis xb.1 wire) * invSqrtTwo * coef xb.1) := by
  funext y
  rw [evolve_amplitudes]
  simp only [hadamard_column, Finset.sum_mul, amplitudes, Fintype.sum_prod_type, ite_mul, zero_mul]

private theorem placed_evolution {n k : ℕ} (wires : Fin k ↪ Fin n) (gate : Gate k)
    (ρ : Density (QWord n)) :
    ((ρ.reindex (splitEquiv wires).symm).applyUnitary (onFirst gate)).reindex (splitEquiv wires) =
      ρ.applyUnitary (place wires gate) := by
  apply Subtype.ext
  let e := splitEquiv wires
  let u := onFirst (κ := OutsideWires wires) gate
  have equal : (place wires gate).val = u.val.submatrix e e := by
    ext y x
    rw [place_apply, submatrix_apply, onFirst_apply]
    change (if ∀ j, (¬∃ i, wires i = j) → y j = x j then gate.val (y ∘ wires) (x ∘ wires) else 0) =
      gate.val (y ∘ wires) (x ∘ wires) *
        (if (fun j : {j // ¬∃ i, wires i = j} => y j.val) = (fun j => x j.val) then 1 else 0)
    simp [funext_iff, Subtype.forall]
  simp only [Density.reindex, Density.applyUnitary, equal]
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix]
  rw [← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e), submatrix_submatrix]
  simp [e, Function.comp_def]
  rfl

private theorem placed_fourier_run (wires : Fin 2 ↪ Fin 7) (ρ : Density (QWord 7)) :
    (PrimitiveCode.fourier : PrimitiveCode 2 2 2 2 0).placeExact two wires ρ =
      PMF.pure (Fin.elim0, ρ.applyUnitary (place wires (fourierGate two.orderUpper.le))) := by
  change (PMF.pure ((Fin.elim0 : QWord 0), (ρ.reindex (splitEquiv wires).symm).applyUnitary
    (onFirst (fourierGate two.orderUpper.le)))).map
      (fun (w, post) => (w, post.reindex (splitEquiv wires))) = _
  rw [PMF.pure_map]
  exact congrArg (fun state => PMF.pure ((Fin.elim0 : QWord 0), state)) (placed_evolution wires _ ρ)

private theorem placed_action_run (wires : Fin 6 ↪ Fin 7) (ρ : Density (QWord 7)) :
    (PrimitiveCode.action : PrimitiveCode 2 2 6 6 0).placeExact two wires ρ =
      PMF.pure (Fin.elim0, ρ.applyUnitary
        (place wires (coherentActionGate two.orderUpper.le two.pointEncoding two.act))) := by
  change (PMF.pure ((Fin.elim0 : QWord 0), (ρ.reindex (splitEquiv wires).symm).applyUnitary
    (onFirst (coherentActionGate two.orderUpper.le two.pointEncoding two.act)))).map
      (fun (w, post) => (w, post.reindex (splitEquiv wires))) = _
  rw [PMF.pure_map]
  exact congrArg (fun state => PMF.pure ((Fin.elim0 : QWord 0), state)) (placed_evolution wires _ ρ)

private def runGroupWires : Fin 2 ↪ Fin 7 :=
  (Fin.castAddEmb 2).trans ((Fin.castAddEmb 2).trans (Fin.natAddEmb 1))

private abbrev runActionWires : Fin 6 ↪ Fin 7 := Fin.natAddEmb 1

private theorem fourier_run_column (x y : QWord 7) (high : x 2 = false) :
    (place runGroupWires (fourierGate two.orderUpper.le)).val y x =
      (place (oneWire (1 : Fin 7)) Gate.hadamard).val y x := by
  have allowed : (x ∘ runGroupWires) ∈ groupBasis two.orderUpper.le := by
    cases low : x 1
    · refine ⟨(0 : ZMod 2), ?_⟩
      funext j
      fin_cases j
      · exact low.symm
      · exact high.symm
    · refine ⟨(1 : ZMod 2), ?_⟩
      funext j
      fin_cases j
      · exact low.symm
      · exact high.symm
  rw [place_apply, two_fourier_hadamard_column _ _ allowed]
  change (if ∀ j, (¬∃ i, runGroupWires i = j) → y j = x j then
    (place (oneWire (0 : Fin 2)) Gate.hadamard).val (y ∘ runGroupWires) (x ∘ runGroupWires)
    else 0) = _
  rw [place_apply, place_apply]
  have group (j : Fin 7) : (∃ i, runGroupWires i = j) ↔ j = 1 ∨ j = 2 := by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have lowOnly {n : ℕ} (i j : Fin n) : (¬∃ k, oneWire i k = j) ↔ j ≠ i := by
    constructor
    · intro h eq
      exact h ⟨0, eq.symm⟩
    · rintro h ⟨k, hk⟩
      exact h hk.symm
  have inside : (∀ j, (¬∃ i, oneWire (0 : Fin 2) i = j) →
      (y ∘ runGroupWires) j = (x ∘ runGroupWires) j) ↔ y 2 = x 2 := by
    simp only [lowOnly]
    constructor
    · exact fun h => h 1 (by decide)
    · intro h j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact h
  have outside : ((∀ j, (¬∃ i, runGroupWires i = j) → y j = x j) ∧ y 2 = x 2) ↔
      ∀ j, j ≠ 1 → y j = x j := by
    simp only [group, not_or]
    constructor
    · rintro ⟨h, h₂⟩ j hj
      by_cases eq : j = 2
      · simpa [eq] using h₂
      · exact h j ⟨hj, eq⟩
    · intro h
      exact ⟨fun j hj => h j hj.1, h 2 (by decide)⟩
  have coe (w : QWord 7) : (w ∘ runGroupWires) ∘ oneWire (0 : Fin 2) = w ∘ oneWire (1 : Fin 7) := rfl
  simp only [coe, lowOnly, ← outside]
  split_ifs <;> simp_all

private abbrev toyRunWord (q g p tag t flag : Bool) : QWord 7 := ![q, g, false, p, tag, t, flag]

private abbrev preparedWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 false false false false

private abbrev controlledWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 b.1 false false false

private abbrev loadedWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 b.1 true false false

private abbrev actedWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 b.1 true (b.2 ^^ b.1) true

private abbrev unloadedWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 false true (b.2 ^^ b.1) true

private abbrev clearedWord (b : Bool × Bool) : QWord 7 :=
  toyRunWord b.1 b.2 false false (b.2 ^^ b.1) true

private noncomputable def placedCnot (i j : Fin 7) (distinct : i ≠ j) : Gate 7 :=
  (PaperGate.cnot i j).matrix ⟨i.isLt, j.isLt, fun h => distinct (Fin.ext h)⟩

private theorem run_cnot_column (i j : Fin 7) (distinct : i ≠ j) (x y : QWord 7) :
    (placedCnot i j distinct).val y x =
      if y = Function.update x j (x j ^^ x i) then 1 else 0 := by
  let wires : Fin 2 ↪ Fin 7 := ⟨![i, j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩
  exact placedCnotColumn wires x y

private theorem placed_action_column (b : Bool × Bool) (y : QWord 7) :
    (place runActionWires (coherentActionGate two.orderUpper.le two.pointEncoding two.act)).val
      y (loadedWord b) = if y = actedWord b then 1 else 0 := by
  let localAction := coherentActionGate two.orderUpper.le two.pointEncoding two.act
  let perm := coherentBasisEquiv 2 2
  have localEntry (w : QWord 6) :
      localAction.val w (loadedWord b ∘ runActionWires) =
        if w = actedWord b ∘ runActionWires then 1 else 0 := by
    apply (Gate.ofPerm_apply _ _ _).trans
    congr 1
    have output :
        perm.symm (coherentActionBasis two.orderUpper.le two.pointEncoding two.act
          (perm (loadedWord b ∘ runActionWires))) = actedWord b ∘ runActionWires := by
      apply perm.injective
      rw [Equiv.apply_symm_apply]
      have action (g x : ZMod 2) :
          actionMask two.orderUpper.le two.pointEncoding two.act
            (groupEncoding two.orderUpper.le g) (two.pointEncoding x) = two.pointEncoding (g + x) := by
        unfold actionMask
        have ha : ∃ a, groupEncoding two.orderUpper.le a = groupEncoding two.orderUpper.le g :=
          ⟨g, rfl⟩
        have hx : ∃ v, two.pointEncoding v = two.pointEncoding x := ⟨x, rfl⟩
        rw [dite_eq_left ha, dite_eq_left hx,
          (groupEncoding two.orderUpper.le).injective (Classical.choose_spec ha),
          two.pointEncoding.injective (Classical.choose_spec hx)]
      rcases b with ⟨phase, group⟩
      let asGroup (s : Bool) : ZMod 2 := if s then 1 else 0
      have input :
          perm (loadedWord (phase, group) ∘ runActionWires) =
            (groupEncoding two.orderUpper.le (asGroup group),
              two.pointEncoding (asGroup phase), fun _ => false) := by
        cases phase <;> cases group <;> decide +kernel
      rw [input]
      change (groupEncoding two.orderUpper.le (asGroup group), two.pointEncoding (asGroup phase),
        fun j => false ^^ actionMask two.orderUpper.le two.pointEncoding two.act
          (groupEncoding two.orderUpper.le (asGroup group)) (two.pointEncoding (asGroup phase)) j) = _
      rw [action]
      cases phase <;> cases group <;> decide +kernel
    exact congrArg (fun x => w = x) output
  rw [place_apply, localEntry]
  have outside : (∀ j, (¬∃ i, runActionWires i = j) → y j = loadedWord b j) ↔ y 0 = b.1 := by
    constructor
    · exact fun h => h 0 (by decide)
    · intro h j off
      have hz : j = 0 := by
        apply Fin.ext
        by_contra ht
        exact off ⟨⟨j.val - 1, by omega⟩, Fin.ext (by change 1 + (j.val - 1) = j.val; omega)⟩
      simpa [hz] using h
  simp only [outside]
  have full : (y 0 = b.1 ∧ y ∘ runActionWires = actedWord b ∘ runActionWires) ↔ y = actedWord b := by
    constructor
    · rintro ⟨h0, h⟩
      funext j
      by_cases hzero : j.val = 0
      · have eq : j = 0 := Fin.ext hzero
        rw [eq]
        exact h0
      · let pred : Fin 6 := ⟨j.val - 1, by omega⟩
        have eq : runActionWires pred = j := Fin.ext (by change 1 + (j.val - 1) = j.val; omega)
        exact eq ▸ congrFun h pred
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp only [← full]
  split_ifs <;> simp_all

private theorem toy_run_prepared (ρ : Density (QWord 7)) (zero : ρ = Density.basis (fun _ => false)) :
    ((ρ.applyUnitary (place (oneWire 0) Gate.hadamard)).applyUnitary
      (place runGroupWires (fourierGate two.orderUpper.le))).val =
      pureState (WithLp.toLp 2 (amplitudes preparedWord (fun _ => 1 / 2))) := by
  subst ρ
  let first (q : Bool) : QWord 7 := toyRunWord q false false false false false
  have afterH :
      ((Density.basis (fun _ : Fin 7 => false)).applyUnitary (place (oneWire 0) Gate.hadamard)).val =
        pureState (WithLp.toLp 2 (amplitudes first (fun _ => invSqrtTwo))) := by
    rw [evolve_pure _ _ _ (pure_basis _)]
    congr 2
    funext y
    simp only [evolve_amplitudes, Fintype.sum_unique, hadamard_column, mul_one, amplitudes,
      Bool.and_false, bitSign]
    congr 1
    funext b
    have h : Function.update (fun _ : Fin 7 => false) 0 b = first b := by
      funext j
      fin_cases j <;> rfl
    simp [h]
  rw [evolve_pure _ _ _ afterH]
  congr 2
  have column (w : QWord 7) (b : Bool) := fourier_run_column (first b) w rfl
  have same : (place runGroupWires (fourierGate two.orderUpper.le)).val *ᵥ
      amplitudes first (fun _ => invSqrtTwo) =
      (place (oneWire (1 : Fin 7)) Gate.hadamard).val *ᵥ amplitudes first (fun _ => invSqrtTwo) := by
    funext w
    simp only [evolve_amplitudes, column]
  rw [same, hadamard_amplitudes]
  have update (b : Bool × Bool) : Function.update (first b.1) 1 b.2 = preparedWord b := by
    funext j
    fin_cases j <;> rfl
  have half : invSqrtTwo * invSqrtTwo = 1 / 2 := by
    simpa only [Complex.ofReal_inv] using invSqrtTwoSquared
  change amplitudes _ _ = _
  simp only [update, show ∀ b : Bool, first b 1 = false from fun _ => rfl,
    Bool.and_false, bitSign, Bool.false_eq_true, ite_false, one_mul, half]

private noncomputable def toyClearedState (ρ : Density (QWord 7)) : Density (QWord 7) :=
  let s₀ := ρ.applyUnitary (place (oneWire 0) Gate.hadamard)
  let s₁ := s₀.applyUnitary (place runGroupWires (fourierGate two.orderUpper.le))
  let s₂ := s₁.applyUnitary (placedCnot 0 3 (by decide))
  let s₃ := s₂.applyUnitary (place (oneWire 4) Gate.not)
  let s₄ := s₃.applyUnitary (place runActionWires
    (coherentActionGate two.orderUpper.le two.pointEncoding two.act))
  let s₅ := s₄.applyUnitary (placedCnot 0 3 (by decide))
  s₅.applyUnitary (place (oneWire 4) Gate.not)

private theorem toy_run_cleared :
    (toyClearedState (Density.basis (fun _ => false))).val =
      pureState (WithLp.toLp 2 (amplitudes clearedWord (fun _ => 1 / 2))) := by
  have control (w : QWord 7) (b : Bool × Bool) :
      (placedCnot 0 3 (by decide)).val w (preparedWord b) = if w = controlledWord b then 1 else 0 := by
    rw [run_cnot_column]
    have eq : Function.update (preparedWord b) 3 ((preparedWord b) 3 ^^ (preparedWord b) 0) =
        controlledWord b := by
      funext j
      fin_cases j <;> try rfl
      change (false ^^ b.1) = b.1
      cases b.1 <;> rfl
    rw [eq]
  have tag (w : QWord 7) (b : Bool × Bool) :
      (place (oneWire 4) Gate.not).val w (controlledWord b) = if w = loadedWord b then 1 else 0 := by
    rw [placed_not_column]
    have eq : Function.update (controlledWord b) 4 (!(controlledWord b) 4) = loadedWord b := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
  have unload (w : QWord 7) (b : Bool × Bool) :
      (placedCnot 0 3 (by decide)).val w (actedWord b) = if w = unloadedWord b then 1 else 0 := by
    rw [run_cnot_column]
    have eq : Function.update (actedWord b) 3 ((actedWord b) 3 ^^ (actedWord b) 0) =
      unloadedWord b := by
      funext j
      fin_cases j <;> try rfl
      change (b.1 ^^ b.1) = false
      cases b.1 <;> rfl
    rw [eq]
  have untag (w : QWord 7) (b : Bool × Bool) :
      (place (oneWire 4) Gate.not).val w (unloadedWord b) = if w = clearedWord b then 1 else 0 := by
    rw [placed_not_column]
    have eq : Function.update (unloadedWord b) 4 (!(unloadedWord b) 4) = clearedWord b := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
  have prep := toy_run_prepared (Density.basis (fun _ => false)) rfl
  have hcontrol := evolve_pure _ (placedCnot 0 3 (by decide)) _ prep
  rw [perm_amplitudes _ _ _ _ control] at hcontrol
  have htag := evolve_pure _ (place (oneWire 4) Gate.not) _ hcontrol
  rw [perm_amplitudes _ _ _ _ tag] at htag
  have hact := evolve_pure _ (place runActionWires
    (coherentActionGate two.orderUpper.le two.pointEncoding two.act)) _ htag
  rw [perm_amplitudes _ _ _ _ (fun w b => placed_action_column b w)] at hact
  have hunload := evolve_pure _ (placedCnot 0 3 (by decide)) _ hact
  rw [perm_amplitudes _ _ _ _ unload] at hunload
  have huntag := evolve_pure _ (place (oneWire 4) Gate.not) _ hunload
  exact huntag.trans (congrArg (fun v => pureState (WithLp.toLp 2 v))
    (perm_amplitudes _ _ _ _ untag))

private theorem invSqrtTwo_real : star invSqrtTwo = invSqrtTwo := by simp

private theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  simpa only [Complex.ofReal_inv] using invSqrtTwoSquared

private theorem uniform_bit_real (b : Bool) : (PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]

private theorem two_word_amplitude {n : ℕ} (basis : Bool → QWord n) (wire : Fin n)
    (identify : ∀ b, basis b wire = b) (coef : Bool → ℂ) (w : QWord n) :
    amplitudes basis coef w = if w = basis (w wire) then coef (w wire) else 0 := by
  unfold amplitudes
  rw [Finset.sum_eq_single (w wire)]
  · intro b _ hb
    apply ite_eq_right
    intro h
    exact hb ((congrFun h wire).trans (identify b)).symm
  · simp

private theorem uniform_pair_trace {n : ℕ} (basis : Bool → QWord n) (wire : Fin n)
    (identify : ∀ b, basis b wire = b) :
    (pureState (WithLp.toLp 2 (amplitudes basis (fun _ => invSqrtTwo)))).trace = 1 := by
  unfold Matrix.trace
  simp only [diag_apply, pureState_apply, two_word_amplitude _ wire identify]
  have entry (w : QWord n) :
      (if w = basis (w wire) then invSqrtTwo else 0) *
        star (if w = basis (w wire) then invSqrtTwo else 0) =
      (if w = basis false then (1 / 2 : ℂ) else 0) + (if w = basis true then (1 / 2 : ℂ) else 0) := by
    have opposite (b : Bool) : w wire ≠ b → w ≠ basis b :=
      fun hh hw => hh ((congrFun hw wire).trans (identify b))
    cases h : w wire
    · have hb := opposite true (by simp [h])
      by_cases eq : w = basis false
      · simp only [ite_eq_left eq, ite_eq_right hb, invSqrtTwo_real, invSqrtTwo_mul_self, add_zero]
      · simp only [ite_eq_right eq, ite_eq_right hb, star_zero, zero_mul, add_zero]
    · have hb := opposite false (by simp [h])
      by_cases eq : w = basis true
      · simp only [ite_eq_left eq, ite_eq_right hb, invSqrtTwo_real, invSqrtTwo_mul_self, zero_add]
      · simp only [ite_eq_right eq, ite_eq_right hb, star_zero, zero_mul, add_zero]
  simp only [entry, Finset.sum_add_distrib]
  simp; norm_num

private theorem pure_branch {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (ρ post : Density I) (readout : I → A) (result : A) (before after : I → ℂ) (scale : ℂ)
    (pre : ρ.val = pureState (WithLp.toLp 2 before))
    (normalized : post.val = pureState (WithLp.toLp 2 after))
    (mask : ∀ w, (if readout w = result then before w else 0) = scale * after w) :
    classicalDensityBranch readout result ρ.val = (scale * star scale) • post.val := by
  ext x y
  rw [classicalDensityBranch_apply, pre, normalized, Matrix.smul_apply]
  simp only [pureState_apply, smul_eq_mul]
  have factor : (if readout x = result then before x else 0) *
      star (if readout y = result then before y else 0) =
      (scale * star scale) * (after x * star (after y)) := by
    rw [mask, mask, star_mul]
    ring
  by_cases hx : readout x = result <;> by_cases hy : readout y = result <;>
    simpa [hx, hy] using factor

private theorem measure_fixed_fiber {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]
    (ρ : Density I) (readout : I → A) (result : A) (amp : I → ℂ)
    (pure : ρ.val = pureState (WithLp.toLp 2 amp))
    (fiber : ∀ w, readout w ≠ result → amp w = 0) :
    ρ.measure readout = PMF.pure (result, ρ) := by
  rw [← PMF.pure_map (fun a => (a, ρ))]
  apply measure_of_branches
  intro a
  by_cases eq : a = result
  · subst a
    have mask (w : I) : (if readout w = result then amp w else 0) = (1 : ℂ) * amp w := by
      by_cases h : readout w = result <;> simp [h, fiber]
    simpa using pure_branch ρ ρ readout result amp amp 1 pure pure mask
  · have mask (w : I) : (if readout w = a then amp w else 0) = (0 : ℂ) * amp w := by
      by_cases h : readout w = a
      · simp [h, fiber w (h ▸ eq)]
      · simp [h]
    simpa [PMF.pure_apply, eq] using pure_branch ρ ρ readout a amp amp 0 pure pure mask

private abbrev targetWord (t q : Bool) : QWord 7 :=
  toyRunWord q (t ^^ q) false false t true

private noncomputable def targetPost (t : Bool) : Density (QWord 7) :=
  ⟨pureState (WithLp.toLp 2 (amplitudes (targetWord t) (fun _ => invSqrtTwo))),
    ⟨posSemidef_pureState _, uniform_pair_trace (targetWord t) 0 (fun _ => rfl)⟩⟩

private theorem restrict_sum {X : Type*} [Fintype X] {test : Prop} [Decidable test]
    (coef : X → ℂ) :
    (if test then ∑ x, coef x else 0) = ∑ x, if test then coef x else 0 := by
  split <;> simp_all

private theorem target_mask (t : Bool) (w : QWord 7) :
    (if w 5 = t then amplitudes clearedWord (fun _ => 1 / 2) w else 0) =
      invSqrtTwo * amplitudes (targetWord t) (fun _ => invSqrtTwo) w := by
  have f (q g : Bool) : (g ^^ q) = t ↔ g = (t ^^ q) := by
    cases q <;> cases g <;> cases t <;> decide
  have fiber (b : Bool × Bool) (hw : w = clearedWord b) :
      w 5 = t ↔ b.2 = (t ^^ b.1) := by
    rw [hw]
    exact f b.1 b.2
  have mask (b : Bool × Bool) :
      (if w 5 = t then if w = clearedWord b then (1 / 2 : ℂ) else 0 else 0) =
        if w = clearedWord b ∧ b.2 = (t ^^ b.1) then 1 / 2 else 0 := by
    by_cases h : w = clearedWord b
    · rw [ite_eq_left h]
      exact if_congr ((fiber b h).trans (and_iff_right h).symm) rfl rfl
    · simp [h]
  have fiberPoint (q : Bool) : clearedWord (q, t ^^ q) = targetWord t q := by
    cases q <;> cases t <;> rfl
  rw [amplitudes, amplitudes, Finset.mul_sum]
  simp only [restrict_sum, mask, Fintype.sum_prod_type, mul_ite, mul_zero,
    invSqrtTwo_mul_self]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single (t ^^ q)]
  · simp [fiberPoint]
  · intro g _ hg
    simp [hg]
  · simp

private theorem toy_target_measure :
    (toyClearedState (Density.basis (fun _ => false))).measure (fun w => w 5) =
      (PMF.uniformOfFintype Bool).map (fun t => (t, targetPost t)) := by
  apply measure_of_branches
  intro t
  rw [uniform_bit_real]
  have branch := pure_branch _ (targetPost t) (fun w => w 5) t _ _ invSqrtTwo
    toy_run_cleared rfl (target_mask t)
  rw [invSqrtTwo_real, invSqrtTwo_mul_self] at branch
  rw [← algebraMap_smul ℂ]
  push_cast
  exact branch

private theorem toy_target_tag (t : Bool) :
    (targetPost t).measure (fun w => w 6) = PMF.pure (true, targetPost t) := by
  apply measure_fixed_fiber _ _ _ _ rfl
  intro w outside
  rw [two_word_amplitude _ 0 (fun _ => rfl)]
  apply ite_eq_right
  intro hw
  exact outside (congrFun hw 6)

private abbrev outcomeWord (t f q : Bool) : QWord 7 := toyRunWord q f false false t true

private noncomputable def toyFourierState (t : Bool) : Density (QWord 7) :=
  (targetPost t).applyUnitary (place runGroupWires (fourierGate two.orderUpper.le))

private theorem toy_final_fourier (t : Bool) :
    (toyFourierState t).val = pureState (WithLp.toLp 2
      (amplitudes (fun b : Bool × Bool => outcomeWord t b.2 b.1)
        (fun b => bitSign (b.2 && (t ^^ b.1)) * (1 / 2)))) := by
  unfold toyFourierState
  rw [evolve_pure _ _ (amplitudes (targetWord t) (fun _ => invSqrtTwo)) rfl]
  congr 2
  have same : (place runGroupWires (fourierGate two.orderUpper.le)).val *ᵥ
      amplitudes (targetWord t) (fun _ => invSqrtTwo) =
      (place (oneWire 1) Gate.hadamard).val *ᵥ amplitudes (targetWord t) (fun _ => invSqrtTwo) := by
    funext w
    simp only [evolve_amplitudes, fourier_run_column (targetWord t _) _ rfl]
  rw [same, hadamard_amplitudes]
  have updated (b : Bool × Bool) : Function.update (targetWord t b.1) 1 b.2 =
      outcomeWord t b.2 b.1 := by
    funext j
    fin_cases j <;> rfl
  simp only [updated, mul_assoc, invSqrtTwo_mul_self]
  rfl

private noncomputable def outcomePost (t f : Bool) : Density (QWord 7) :=
  ((LevelledHE.P2.equatorialDensity (if f then 1 / 2 else 0)).tensor
    (Density.basis ((outcomeWord t f false ∘ Subtype.val) : OutsideWires (oneWire (0 : Fin 7))))).reindex
      (splitEquiv (oneWire (0 : Fin 7)))

private theorem half_turn_phase : turnPhase (1 / 2) = -1 := by
  unfold turnPhase
  rw [show (((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private theorem phaseAmplitude_bitSign (f q : Bool) :
    phaseAmplitude (if f then 1 / 2 else 0) q = bitSign (f && q) := by
  have zero : turnPhase 0 = 1 := by simp [turnPhase]
  cases f <;> cases q <;> simp only [phaseAmplitude, bitSign, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, Bool.true_and, ite_false, ite_true, half_turn_phase, zero]

private theorem toy_outcome_pure (t f : Bool) :
    (outcomePost t f).val = pureState (WithLp.toLp 2
      (amplitudes (outcomeWord t f) (fun q => bitSign (f && q) * invSqrtTwo))) := by
  ext x y
  have outside (w : QWord 7) :
      ((w ∘ Subtype.val : OutsideWires (oneWire (0 : Fin 7))) = outcomeWord t f false ∘ Subtype.val) ↔
        w = outcomeWord t f (w 0) := by
    constructor
    · intro eq
      funext j
      by_cases hz : j = 0
      · subst j
        rfl
      · have hj : ¬∃ i, oneWire (0 : Fin 7) i = j := by
          rintro ⟨i, hi⟩
          exact hz hi.symm
        have h := congrFun eq ⟨j, hj⟩
        have rest (q : Bool) : outcomeWord t f false j = outcomeWord t f q j := by
          fin_cases j
          · exact (hz rfl).elim
          all_goals rfl
        exact h.trans (rest _)
    · intro eq
      funext j
      have hr : outcomeWord t f (w 0) j.val = outcomeWord t f false j.val := by
        have hz : j.val ≠ 0 := fun h => j.property ⟨0, h.symm⟩
        have h (i : Fin 7) (hi : i ≠ 0) : outcomeWord t f (w 0) i = outcomeWord t f false i := by
          fin_cases i
          · exact (hi rfl).elim
          all_goals rfl
        exact h _ hz
      exact (congrFun eq j.val).trans hr
  let r : OutsideWires (oneWire (0 : Fin 7)) := outcomeWord t f false ∘ Subtype.val
  change (LevelledHE.P2.equatorialDensity (if f then 1 / 2 else 0)).val
    (x ∘ oneWire 0) (y ∘ oneWire 0) * (Density.basis r).val (x ∘ Subtype.val) (y ∘ Subtype.val) = _
  have column (w : QWord 7) :=
    two_word_amplitude (outcomeWord t f) 0 (fun _ => rfl) (fun q => bitSign (f && q) * invSqrtTwo) w
  simp only [phase_entry, LevelledHE.Sanity.P2.Quantum.basis_entry, r, outside,
    phaseAmplitude_bitSign, pureState_apply, column]
  change bitSign (f && x 0) * star (bitSign (f && y 0)) / 2 *
    (if x = outcomeWord t f (x 0) ∧ y = outcomeWord t f (y 0) then (1 : ℂ) else 0) = _
  by_cases h : x = outcomeWord t f (x 0) ∧ y = outcomeWord t f (y 0)
  · simp only [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2, mul_one, star_mul, invSqrtTwo_real]
    calc
      _ = (bitSign (f && x 0) * star (bitSign (f && y 0))) * (1 / 2) := by ring
      _ = _ := by rw [← invSqrtTwo_mul_self]; ring
  · rw [ite_eq_right h, mul_zero]
    rcases not_and_or.mp h with hx | hy
    · simp only [ite_eq_right hx, zero_mul]
    · simp only [ite_eq_right hy, star_zero, mul_zero]

private theorem bitSign_xor (f t q : Bool) :
    bitSign (f && (t ^^ q)) = bitSign (f && t) * bitSign (f && q) := by
  cases f <;> cases t <;> cases q <;> norm_num [bitSign]

private theorem frequency_mask (t f : Bool) (w : QWord 7) :
    (if w 1 = f then amplitudes (fun b : Bool × Bool => outcomeWord t b.2 b.1)
      (fun b => bitSign (b.2 && (t ^^ b.1)) * (1 / 2)) w else 0) =
      (bitSign (f && t) * invSqrtTwo) *
        amplitudes (outcomeWord t f) (fun q => bitSign (f && q) * invSqrtTwo) w := by
  have mask (b : Bool × Bool) :
      (if w 1 = f then if w = outcomeWord t b.2 b.1 then
        bitSign (b.2 && (t ^^ b.1)) * (1 / 2) else 0 else 0) =
      if w = outcomeWord t b.2 b.1 ∧ b.2 = f then bitSign (b.2 && (t ^^ b.1)) * (1 / 2) else 0 := by
    by_cases h : w = outcomeWord t b.2 b.1
    · simp [h]
    · simp [h]
  rw [amplitudes, amplitudes, restrict_sum, Finset.mul_sum]
  simp only [mask]
  simp only [Fintype.sum_prod_type, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single f]
  · simp only [and_true, bitSign_xor]
    split
    · rw [← invSqrtTwo_mul_self]
      ring
    · rfl
  · intro b _ h
    simp [h]
  · simp

private theorem toy_frequency_measure (t : Bool) :
    (toyFourierState t).measure (fun w => w 1) =
      (PMF.uniformOfFintype Bool).map (fun f => (f, outcomePost t f)) := by
  apply measure_of_branches
  intro f
  rw [uniform_bit_real]
  have branch := pure_branch _ (outcomePost t f) (fun w => w 1) f _ _ _
    (toy_final_fourier t) (toy_outcome_pure t f) (frequency_mask t f)
  have unit (b : Bool) : bitSign b * star (bitSign b) = 1 := by cases b <;> simp [bitSign]
  have scale : (bitSign (f && t) * invSqrtTwo) * star (bitSign (f && t) * invSqrtTwo) =
      1 / 2 := by
    rw [star_mul, invSqrtTwo_real]
    calc
      _ = (bitSign (f && t) * star (bitSign (f && t))) * (invSqrtTwo * invSqrtTwo) := by ring
      _ = _ := by rw [unit, invSqrtTwo_mul_self, one_mul]
  rw [scale] at branch
  rw [← algebraMap_smul ℂ]
  push_cast
  exact branch

private theorem toy_frequency_high (t f : Bool) :
    (outcomePost t f).measure (fun w => w 2) = PMF.pure (false, outcomePost t f) := by
  apply measure_fixed_fiber _ _ _ _ (toy_outcome_pure t f)
  intro w outside
  rw [two_word_amplitude _ 0 (fun _ => rfl)]
  apply ite_eq_right
  intro hw
  exact outside (congrFun hw 2)

private noncomputable def runTagFlip (ρ : Density (QWord 7)) : Density (QWord 7) :=
  let h := place (oneWire (4 : Fin 7)) Gate.hadamard
  let t := place (oneWire (4 : Fin 7)) Gate.phaseT
  (((((ρ.applyUnitary h).applyUnitary t).applyUnitary t).applyUnitary t).applyUnitary t).applyUnitary h

private theorem runTagFlip_eq (ρ : Density (QWord 7)) :
    runTagFlip ρ = ρ.applyUnitary (place (oneWire 4) Gate.not) :=
  placed_flip 4 ρ

private theorem phase_run_two_steps :
    let proc := phaseRunProcedure two (0, 1)
    proc.program.runExact two proc.initialState =
      (do
        let (_, state) ← (PrimitiveCode.fourier : PrimitiveCode 2 2 2 2 0).placeExact two runGroupWires
          ((Density.basis (fun _ => false)).applyUnitary (place (oneWire 0) Gate.hadamard))
        let (_, state) ← (PrimitiveCode.action : PrimitiveCode 2 2 6 6 0).placeExact two runActionWires
          (runTagFlip (state.applyUnitary (placedCnot 0 3 (by decide))))
        let (target, state) ← (runTagFlip (state.applyUnitary (placedCnot 0 3 (by decide)))).measure
          (fun w => w 5)
        let (tag, state) ← state.measure (fun w => w 6)
        let (_, state) ← (PrimitiveCode.fourier : PrimitiveCode 2 2 2 2 0).placeExact two runGroupWires state
        let (frequency, state) ← state.measure (fun w => w 1)
        let (high, state) ← state.measure (fun w => w 2)
        pure ([target, tag, frequency, high], (![target, tag], -(wordNat ![frequency, high] : ZMod 2)),
          state)) := by
  rfl

private theorem outcomePost_phase (t f : Bool) :
    WireHasPhase (0 : Fin 7) (if f then 1 / 2 else 0) (outcomePost t f) := by
  classical
  refine ⟨Density.basis (outcomeWord t f false ∘ Subtype.val), ?_⟩
  apply Subtype.ext
  ext i j
  simp [outcomePost, Density.reindex]

private theorem pmf_bind {A B : Type} (p : PMF A) (f : A → PMF B) :
    (p >>= f) = p.bind f := rfl

private theorem pmf_pure {A : Type} (a : A) : (pure a : PMF A) = PMF.pure a := rfl

set_option maxHeartbeats 800000 in
/-- An exact phase run on the tagged order-two fixture at shift one. The target's low bit and
the Fourier frequency are independent fair bits. Each branch retains the qubit in tensor
product with the measured and reset registers, at phase zero or a half turn. -/
theorem phase_run_two :
    let proc := phaseRunProcedure two (0, 1)
    let law := proc.program.runExact two proc.initialState
    HasHiddenShift two (0, 1) 1 ∧
      ∃ post : Bool → Bool → Density (QWord 7),
        law = (PMF.uniformOfFintype Bool).bind (fun target =>
          (PMF.uniformOfFintype Bool).map (fun frequency =>
            ([target, true, frequency, false], (![target, true], if frequency then 1 else 0),
              post target frequency))) ∧
        ∀ target frequency, WireHasPhase (0 : Fin 7) (if frequency then 1 / 2 else 0)
          (post target frequency) := by
  refine ⟨?_, outcomePost, ?_, outcomePost_phase⟩
  · change (1 : ZMod 2) + 0 = 1
    decide
  · rw [phase_run_two_steps]
    simp only [pmf_bind, pmf_pure, placed_fourier_run, placed_action_run, PMF.pure_bind,
      runTagFlip_eq]
    change ((toyClearedState (Density.basis (fun _ => false))).measure (fun w => w 5)).bind _ = _
    rw [toy_target_measure, PMF.bind_map]
    congr 1
    funext t
    simp only [Function.comp_def, toy_target_tag, PMF.pure_bind]
    change ((toyFourierState t).measure (fun w => w 1)).bind _ = _
    rw [toy_frequency_measure, PMF.bind_map]
    simp only [Function.comp_def, toy_frequency_high, PMF.pure_bind]
    change PMF.map _ _ = PMF.map _ _
    congr 1
    funext f
    have frequency : -(wordNat ![f, false] : ZMod 2) = (if f then 1 else 0) := by
      cases f <;> decide
    rw [frequency]
    rfl

end PhaseRun

end LevelledHE.Sanity.P2.Transition

end
