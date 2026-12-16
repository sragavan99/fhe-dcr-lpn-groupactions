module

public import LevelledHE.Defs.P2.LevelledEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
public import CslibFrontier.Foundations.Data.List.RowMajor
public import CslibFrontier.Foundations.Control.Monad.MapM

/-! Round trips for the raw circuit, action description and levelled evaluation key. -/

@[expose] public section

namespace LevelledHE.Sanity.P2.LevelledCodecs

open LevelledHE.P2 Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability

private theorem natOfBits_encNat (n : ℕ) : LevelledHE.natOfBits (encNat n) = n := by
  have h (w : List Bool) : Turing.MultiTapeTM.ofBits w = LevelledHE.natOfBits w := by
    have hw := Turing.MultiTapeTM.ofBits_ofFn (fun i : Fin w.length => w[i.val])
    rw [List.ofFn_getElem, BitString.val_equivFin_eq_ofBits] at hw
    exact hw
  rw [← h, Turing.MultiTapeTM.ofBits_encNat]

private theorem readFrames_delimit_append (fuel : ℕ) (bits rest : List Bool) :
    BooleanCircuit.readFrames (fuel + 1) (delimit bits ++ rest) =
      bits :: BooleanCircuit.readFrames fuel rest := by
  cases bits <;> simp [BooleanCircuit.readFrames]

private theorem readFrames_encList {α : Type} (enc : α ↪ List Bool) (xs : List α)
    (fuel : ℕ) (enough : xs.length ≤ fuel) :
    BooleanCircuit.readFrames fuel (encList enc xs) = xs.map enc := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [encList_cons, readFrames_delimit_append, List.map_cons, ih fuel (by simpa using enough)]

private theorem readFrames_encList_length {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    BooleanCircuit.readFrames (encList enc xs).length (encList enc xs) = xs.map enc := by
  apply readFrames_encList
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [encList_cons, List.length_cons, List.length_append, length_delimit]; omega

/-- Correctness on a parsed circuit and compactness on its raw encoding use the same program. -/
theorem booleanCircuit_decode_enc (C : BooleanCircuit) :
    BooleanCircuit.decode (BooleanCircuit.enc C) = some C := by
  rcases C with ⟨arity, circuit⟩
  have hn : (undelimit (BooleanCircuit.enc ⟨arity, circuit⟩)).length = arity := by
    simp only [BooleanCircuit.enc, LevelledHE.encNandCircuit, Circuit.encCircuit_apply,
      encProd_apply, undelimit_delimit_append, Turing.MultiTapeTM.encUnary_apply,
      List.length_replicate]
  unfold BooleanCircuit.decode
  dsimp only
  rw [hn]
  simp only [BooleanCircuit.enc, LevelledHE.encNandCircuit, Circuit.encCircuit_apply,
    Circuit.encCode, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    readFrames_encList_length, List.map_map, Function.comp_def, natOfBits_encNat,
    List.map_id', Bind.bind, Option.bind]
  rw [Circuit.ofCode_code]
  simp

private theorem readFrame_delimit_append (bits rest : List Bool) :
    readFrame (delimit bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp [readFrame, ih]

/-- Every designated family word decodes to its public order, width and canonical base point. -/
theorem decodeActionDescription_pp {b : ℕ} (D : GroupAction b) :
    decodeActionDescription b D.pp = some ⟨D.order, D.pointBits, D.pointWord D.basePoint⟩ := by
  have ofBits (n : ℕ) : LevelledHE.natOfBits n.bits = n := natOfBits_encNat n
  simp [decodeActionDescription, GroupAction.pp, encProd_apply, readFrame_delimit_append,
    ofBits, D.orderLower, D.orderUpper, GroupAction.pointWord]

private theorem length_blocks {ι : Type} {indices : List ι} {word : ι → List Bool}
    {width : ℕ} (sizes : ∀ i ∈ indices, (word i).length = width) :
    (indices.flatMap word).length = indices.length * width := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
      simp only [List.flatMap_cons, List.length_append, sizes i (by simp),
        ih (fun i hi => sizes i (by simp [hi])), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem block_bit {n width : ℕ} (word : Fin n → List Bool)
    (sizes : ∀ i, (word i).length = width) (i : Fin n) {j : ℕ} (hj : j < width) :
    ((List.finRange n).flatMap word)[i.val * width + j]? = (word i)[j]? := by
  rw [List.getElem?_flatMap_mul_add _ _ width (fun i _ => sizes i)
    (by simp) hj, List.getElem_finRange]
  rfl

private theorem block_slice {n width : ℕ} (word : Fin n → List Bool)
    (sizes : ∀ i, (word i).length = width) (i : Fin n) :
    (((List.finRange n).flatMap word).drop (i.val * width)).take width = word i := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i hj
    exact block_bit word sizes i hj
  · rename_i hj
    exact (List.getElem?_eq_none (by simpa [sizes] using Nat.le_of_not_lt hj)).symm

private theorem within_block {index count offset width : ℕ} (hi : index < count)
    (hj : offset < width) : index * width + offset < count * width := by
  calc index * width + offset < (index + 1) * width := by rw [Nat.succ_mul]; omega
    _ ≤ count * width := Nat.mul_le_mul_right width hi

private theorem row_length {n : ℕ} (row : BinaryRow n) : row.word.length = n + 1 := by
  simp [BinaryRow.word]

private theorem record_as_blocks {p : Params} (record : AngleRecord p) :
    angleRecordWord record = (List.finRange p.qBits).flatMap fun k => (record k).word := by
  rw [angleRecordWord, List.ofFn_eq_map, List.flatMap_def]

private theorem record_length {p : Params} (record : AngleRecord p) :
    (angleRecordWord record).length = p.qBits * (p.n + 1) := by
  rw [record_as_blocks, length_blocks (fun k _ => row_length (record k)), List.length_finRange]

private theorem table_length {p : Params} (table : AngleTable p) :
    (angleTableWord table).length = levelledAngleWidth p := by
  simp [angleTableWord, levelledAngleWidth, Params.tableRows, Params.tableRecords,
    record_length, Nat.mul_assoc]

private theorem table_bit {p : Params} (table : AngleTable p)
    (i : Fin p.d) (y : Fin (2 ^ p.w)) (u : Fin p.c) (k : Fin p.qBits) {j : ℕ}
    (hj : j < p.n + 1) :
    (angleTableWord table)[((i.val * 2 ^ p.w + y.val) * p.c + u.val) *
      p.qBits * (p.n + 1) + k.val * (p.n + 1) + j]? = ((table i y u k).word)[j]? := by
  let rowEnd := k.val * (p.n + 1) + j
  let recordEnd := u.val * (p.qBits * (p.n + 1)) + rowEnd
  let cellEnd := y.val * (p.c * (p.qBits * (p.n + 1))) + recordEnd
  have hr : rowEnd < p.qBits * (p.n + 1) := within_block k.isLt hj
  have hu : recordEnd < p.c * (p.qBits * (p.n + 1)) := within_block u.isLt hr
  have hy : cellEnd < 2 ^ p.w * (p.c * (p.qBits * (p.n + 1))) := within_block y.isLt hu
  have index : ((i.val * 2 ^ p.w + y.val) * p.c + u.val) * p.qBits * (p.n + 1) +
      k.val * (p.n + 1) + j =
      i.val * (2 ^ p.w * (p.c * (p.qBits * (p.n + 1)))) + cellEnd := by
    dsimp [cellEnd, recordEnd, rowEnd]
    ring
  rw [index, angleTableWord]
  rw [block_bit _ (fun _ => by simp [record_length]) i hy]
  change ((List.finRange (2 ^ p.w)).flatMap _)[y.val * (p.c * (p.qBits * (p.n + 1))) +
    recordEnd]? = _
  rw [block_bit _ (fun _ => by simp [record_length]) y hu]
  change ((List.finRange p.c).flatMap _)[u.val * (p.qBits * (p.n + 1)) + rowEnd]? = _
  rw [block_bit _ (fun _ => record_length _) u hr, record_as_blocks]
  exact block_bit _ (fun _ => row_length _) k hj

private theorem decodeAngleTable_encode {p : Params} (table : AngleTable p) :
    decodeAngleTable p (angleTableWord table) = some table := by
  have size : (angleTableWord table).length = p.tableRows * (p.n + 1) := table_length table
  rw [decodeAngleTable, ite_eq_left size]
  congr 1
  funext i y u k
  let t := table i y u k
  change BinaryRow.mk _ _ = BinaryRow.mk t.a t.b
  rw [BinaryRow.mk.injEq]
  constructor
  · funext j
    have h := table_bit table i y u k (Nat.lt_succ_of_lt j.isLt)
    change ((angleTableWord table)[_]?.getD false) = (table i y u k).a j
    rw [h, BinaryRow.word, List.getElem?_append_left (by simp)]
    simp [j.isLt]
  · have h := table_bit table i y u k (Nat.lt_succ_self p.n)
    change ((angleTableWord table)[_]?.getD false) = (table i y u k).b
    rw [h, BinaryRow.word, List.getElem?_append_right (by simp)]
    simp

private abbrev rawWord (width : ℕ) (word : List Bool) : Fin width → Bool :=
  fun i => word[i.val]?.getD false

private def rawTransition {p : Params} (width : ℕ) (t : LevelledTransition p (List Bool)) :
    LevelledTransition p (Fin width → Bool) :=
  ⟨rawWord width t.shiftPoint, fun i => (rawWord width (t.pairs i).1,
    rawWord width (t.pairs i).2), t.table⟩

private theorem pairTable_length {p : Params} {width : ℕ} (pairs : PairTable p (List Bool))
    (sizes : ∀ i, (pairs i).1.length = width ∧ (pairs i).2.length = width) :
    (pairTableWord id pairs).length = 2 * width * p.dictionaryList.length := by
  rw [pairTableWord, length_blocks (width := 2 * width)]
  · simp [Nat.mul_comm]
  · intro i _
    simp [(sizes i).1, (sizes i).2, two_mul]

private theorem decodePairTable_encode {p : Params} {width : ℕ} (pairs : PairTable p (List Bool))
    (sizes : ∀ i, (pairs i).1.length = width ∧ (pairs i).2.length = width) :
    decodePairTable p width (pairTableWord id pairs) =
      some (fun i => (rawWord width (pairs i).1, rawWord width (pairs i).2)) := by
  rw [decodePairTable, ite_eq_left (pairTable_length pairs sizes)]
  congr 1
  funext i
  have hw (k : Fin p.dictionaryList.length) :
      ((pairs k).1 ++ (pairs k).2).length = 2 * width := by
    simp [(sizes k).1, (sizes k).2, two_mul]
  apply Prod.ext <;> funext j
  · change ((pairTableWord id pairs)[i.val * (2 * width) + j.val]?.getD false) = _
    have hj : j.val < 2 * width := by have := j.isLt; omega
    simp only [pairTableWord, id_eq]
    rw [block_bit _ hw i hj, List.getElem?_append_left (by rw [(sizes i).1]; exact j.isLt)]
  · change ((pairTableWord id pairs)[i.val * (2 * width) + width + j.val]?.getD false) = _
    have hj : width + j.val < 2 * width := by have := j.isLt; omega
    simp only [Nat.add_assoc, pairTableWord, id_eq]
    rw [block_bit _ hw i hj, List.getElem?_append_right (by rw [(sizes i).1]; omega)]
    simp [(sizes i).1, rawWord]

private theorem transition_length {p : Params} {width : ℕ}
    (t : LevelledTransition p (List Bool)) (shiftSize : t.shiftPoint.length = width)
    (pairSizes : ∀ i, (t.pairs i).1.length = width ∧ (t.pairs i).2.length = width) :
    (t.word id).length = levelledTransitionPointWidth p width + levelledAngleWidth p := by
  simp [LevelledTransition.word, levelledTransitionPointWidth, shiftSize,
    pairTable_length t.pairs pairSizes, table_length, Nat.add_assoc]

private theorem decodeLevelledTransition_encode {p : Params} {width : ℕ}
    (t : LevelledTransition p (List Bool)) (shiftSize : t.shiftPoint.length = width)
    (pairSizes : ∀ i, (t.pairs i).1.length = width ∧ (t.pairs i).2.length = width) :
    decodeLevelledTransition p width (t.word id) = some (rawTransition width t) := by
  have pointEnd : levelledTransitionPointWidth p width =
      (t.shiftPoint ++ pairTableWord id t.pairs).length := by
    simp [levelledTransitionPointWidth, shiftSize, pairTable_length t.pairs pairSizes]
  have pairPart :
      ((t.word id).take (levelledTransitionPointWidth p width)).drop width =
        pairTableWord id t.pairs := by
    change ((t.shiftPoint ++ pairTableWord id t.pairs ++ angleTableWord t.table).take
      (levelledTransitionPointWidth p width)).drop width = _
    rw [pointEnd, List.take_left, List.drop_left' shiftSize]
  have anglePart : (t.word id).drop (levelledTransitionPointWidth p width) =
      angleTableWord t.table := by
    simp [LevelledTransition.word, pointEnd]
  simp only [decodeLevelledTransition, pairPart, anglePart, decodePairTable_encode t.pairs pairSizes,
    decodeAngleTable_encode, Bind.bind, Option.bind]
  change some (LevelledTransition.mk (rawWord width (t.word id)) _ _) = some (rawTransition width t)
  rw [Option.some.injEq, rawTransition, LevelledTransition.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  funext i
  change ((t.word id)[i.val]?.getD false) = (rawWord width t.shiftPoint) i
  rw [LevelledTransition.word, id_eq, List.append_assoc, List.getElem?_append_left (by
    rw [shiftSize]; exact i.isLt)]

private theorem ceilDiv_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < a ⌈/⌉ b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_pos (by omega) hb

private theorem angleWidth_positive (p : Params) : 0 < levelledAngleWidth p := by
  have vPos : 0 < p.v := by
    change 0 < Nat.clog 2 (p.lam + 2)
    exact Nat.clog_pos (by decide) (by omega)
  have dPos : 0 < p.d := ceilDiv_positive p.kappa_pos (ceilDiv_positive vPos (by decide))
  have clogPos : 0 < Nat.clog 2 (2 ^ 24 * p.d) :=
    Nat.clog_pos (by decide) (by omega)
  have qBitsPos : 0 < p.qBits := ceilDiv_positive clogPos (by decide)
  unfold levelledAngleWidth Params.tableRows Params.tableRecords Params.c
  positivity

/-- A formatted levelled key decodes to the raw fields the stage runner uses. The hypotheses
are exactly the widths of the point words in the key-generation output. -/
theorem decodeLevelledEvalKey_words {p : Params} {L width : ℕ} (key : LevelledKeyDraw p L)
    (originSize : key.pk.origin.length = width)
    (shiftSizes : ∀ i, (key.transitions i).shiftPoint.length = width)
    (pairSizes : ∀ i j,
      ((key.transitions i).pairs j).1.length = width ∧ ((key.transitions i).pairs j).2.length = width) :
    decodeLevelledEvalKey p width key.words.2.1 = some (key.rawEvalKey width) := by
  let header := key.pk.origin ++ angleTableWord key.initial.table
  let words := fun i : Fin L => (key.transitions i).publicKey.word id
  let block := levelledTransitionPointWidth p width + levelledAngleWidth p
  have headerSize : header.length = width + levelledAngleWidth p := by
    simp [header, originSize, table_length]
  have wordSize (i : Fin L) : (words i).length = block :=
    transition_length _ (shiftSizes i) (pairSizes i)
  have raw : key.words.2.1 = header ++ (List.finRange L).flatMap words := rfl
  have total : key.words.2.1.length = header.length + L * block := by
    rw [raw, List.length_append, length_blocks (fun i _ => wordSize i), List.length_finRange]
  have blockPos : 0 < block := Nat.add_pos_right _ (angleWidth_positive p)
  have dataLen : key.words.2.1.length - header.length = L * block := by rw [total]; omega
  have blockCount : (key.words.2.1.length - header.length) / block = L := by
    rw [dataLen, Nat.mul_div_cancel _ blockPos]
  have valid : ¬ (key.words.2.1.length < header.length ∨ block = 0 ∨
      (key.words.2.1.length - header.length) % block ≠ 0) := by
    rw [dataLen, total]
    simp [blockPos.ne']
  have headerPart : (key.words.2.1.take header.length).drop width =
      angleTableWord key.initial.table := by
    rw [raw, List.take_left]
    unfold header
    exact List.drop_left' originSize
  have slices : (List.range L).mapM (fun i =>
      decodeLevelledTransition p width ((key.words.2.1.drop (header.length + i * block)).take block)) =
      some (List.ofFn fun i => rawTransition width (key.transitions i).publicKey) := by
    rw [← List.map_coe_finRange_eq_range, List.mapM_map, List.ofFn_eq_map]
    trans (List.finRange L).mapM (fun i => pure (rawTransition width (key.transitions i).publicKey))
    · apply List.mapM_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      rw [raw, ← List.drop_drop, List.drop_left, block_slice words wordSize i]
      exact decodeLevelledTransition_encode _ (shiftSizes i) (pairSizes i)
    · exact List.mapM_pure
  unfold decodeLevelledEvalKey
  dsimp only
  rw [← headerSize, show levelledTransitionPointWidth p width + levelledAngleWidth p = block from rfl,
    ite_eq_right valid, headerPart, decodeAngleTable_encode]
  change (some key.initial.table).bind _ = _
  simp only [Option.bind_some, blockCount, slices]
  change some (RawLevelledEvalKey.mk (rawWord width key.words.2.1) key.initial.table _) =
    some (key.rawEvalKey width)
  have origin : rawWord width key.words.2.1 = rawWord width key.pk.origin := by
    funext i
    simp only [rawWord, raw, header, List.append_assoc,
      List.getElem?_append_left (by rw [originSize]; exact i.isLt)]
  rw [origin]
  rfl

private theorem actionOr_width (M : ActMachine) (b e : ℕ) (pp actor point fallback : List Bool)
    (size : fallback.length = point.length) (result : List Bool × Bool)
    (supported : result ∈ (ProbComp.eval (runActionOr M b pp e actor point fallback)).support) :
    result.1.length = point.length := by
  rw [runActionOr, ProbComp.eval_map, PMF.mem_support_map_iff] at supported
  obtain ⟨answer, hanswer, rfl⟩ := supported
  rw [runRawAction, ProbComp.eval_map, PMF.mem_support_map_iff] at hanswer
  obtain ⟨raw, _, rfl⟩ := hanswer
  cases raw with
  | none => exact size
  | some word =>
      by_cases same : word.length = point.length
      · simp [Option.filter, same]
      · simpa [Option.filter, same] using size

private theorem drawn_pairs_width {p : Params} (M : ActMachine) (pp origin : List Bool)
    (desc : RawActionDescription) (a : ℕ) (s : BinaryKey p.n)
    (drawn : PairTable p (List Bool) × Bool)
    (supported : drawn ∈ (ProbComp.eval (sampleCappedActionPairs M p pp desc origin a s)).support)
    (i : Fin p.dictionaryList.length) :
    (drawn.1 i).1.length = origin.length ∧ (drawn.1 i).2.length = origin.length := by
  simp only [sampleCappedActionPairs, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at supported
  obtain ⟨pairs, hs, rfl⟩ := supported
  have sampled := (ProbComp.mem_support_pi_iff _ pairs).mp hs i
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at sampled
  obtain ⟨_, _, first, hfirst, second, hsecond, hpairs⟩ := sampled
  change (pairs i).1.1.length = origin.length ∧ (pairs i).1.2.length = origin.length
  rw [hpairs]
  exact ⟨actionOr_width M _ _ _ _ _ _ rfl first hfirst,
    actionOr_width M _ _ _ _ _ _ rfl second hsecond⟩

/-- Every supported ordinary KeyGen draw has the point widths required for the
evaluation-key decoder. -/
theorem decodeLevelledEvalKey_draw (M : ActMachine) (p : Params) (L : ℕ) (pp : List Bool)
    (desc : RawActionDescription) (descSize : desc.basePoint.length = desc.pointBits)
    (key : LevelledKeyDraw p L)
    (duringKeyGen : key ∈ (ProbComp.eval (drawLevelledKey M p L pp desc)).support) :
    decodeLevelledEvalKey p desc.pointBits key.words.2.1 = some (key.rawEvalKey desc.pointBits) := by
  simp only [drawLevelledKey, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at duringKeyGen
  obtain ⟨_, _, origin, hOrigin, keys, _, a, _, secrets, _, initial, _, transitions, hTransitions,
    pk, hpk, rfl⟩ := duringKeyGen
  have originSize := (actionOr_width M _ _ _ _ _ _ rfl origin hOrigin).trans descSize
  simp only [generatePublicActionKey, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpk
  obtain ⟨_, _, _, _, rfl⟩ := hpk
  refine decodeLevelledEvalKey_words _ originSize (fun i => ?_) (fun i j => ?_)
  · have fields := (ProbComp.mem_support_pi_iff _ transitions).mp hTransitions i
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at fields
    obtain ⟨shift, hShift, _, _, _, _, hEq⟩ := fields
    change (transitions i).shiftPoint.length = desc.pointBits
    rw [hEq]
    exact (actionOr_width M _ _ _ _ _ _ rfl shift hShift).trans originSize
  · have fields := (ProbComp.mem_support_pi_iff _ transitions).mp hTransitions i
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at fields
    obtain ⟨_, _, pairs, hPairs, _, _, hEq⟩ := fields
    change ((transitions i).pairs j).1.length = desc.pointBits ∧
      ((transitions i).pairs j).2.length = desc.pointBits
    rw [hEq]
    obtain ⟨first, second⟩ := drawn_pairs_width M pp origin.1 desc (secrets i)
      (keys i.castSucc) pairs hPairs j
    exact ⟨first.trans originSize, second.trans originSize⟩

end LevelledHE.Sanity.P2.LevelledCodecs
