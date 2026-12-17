module

public import LevelledHE.Defs.SE.Closed
import LevelledHE.Sanity.Levelled
import LevelledHE.Lib.Lanes.BundleLaw

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability

/-- The ordinary-key header checks both the flag and exact field length. -/
theorem ordinaryKeyHeader_eq_true {w : ℕ} {word : List Bool} :
    SE.ordinaryKeyHeader w word = true ↔ word.headD false = true ∧ word.length = w := by
  simp only [SE.ordinaryKeyHeader, Bool.and_eq_true, beq_iff_eq, List.length_take]
  refine and_congr_right (fun _ => ?_)
  omega

theorem modulus_field_bound {π : SE.TransitionParams} {N : ℕ} (hN : SE.IsKeyModulus π N) :
    N < 2 ^ (4 * π.t) :=
  hN.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem pair_field_bound {π : SE.TransitionParams} {N : ℕ} (hN : SE.IsKeyModulus π N) :
    N ^ 2 < 2 ^ (4 * π.t) := by
  calc
    N ^ 2 < (2 ^ (2 * π.t)) ^ 2 := Nat.pow_lt_pow_left hN.2.2.1 (by decide)
    _ = 2 ^ (4 * π.t) := by rw [← pow_mul]; congr 1; omega

/-- Round-trip for the secret-key fields shared by closed and levelled KeyGen. -/
theorem readSecretKey_secretKeyWord {π : SE.TransitionParams} {N x : ℕ}
    (hN : SE.IsKeyModulus π N) (hx : x < 2 ^ π.ell) :
    SE.readSecretKey π (SE.secretKeyWord π.t π.ell N x) = some (N, x) := by
  have hn := Sanity.Levelled.length_writeBits (4 * π.t) N
  have he := Sanity.Levelled.length_writeBits π.ell x
  have header : SE.ordinaryKeyHeader (1 + 4 * π.t + π.ell) (SE.secretKeyWord π.t π.ell N x) = true :=
    ordinaryKeyHeader_eq_true.mpr ⟨rfl, by
      simp only [SE.secretKeyWord, List.length_cons, List.length_append, hn, he]
      omega⟩
  change SE.ordinaryKeyHeader (1 + 4 * π.t + π.ell)
    (true :: (writeBits (4 * π.t) N ++ writeBits π.ell x)) = true at header
  simp only [SE.readSecretKey, SE.secretKeyWord, header, ite_true, List.drop_succ_cons,
    List.drop_zero, List.take_left' hn, List.drop_left' hn,
    Sanity.Levelled.natOfBits_writeBits (modulus_field_bound hN),
    Sanity.Levelled.natOfBits_writeBits hx, ite_eq_left hN]

theorem length_pairWord (t : ℕ) (c : SE.Pair) : (SE.pairWord t c).length = 8 * t := by
  simp only [SE.pairWord, List.length_append, Sanity.Levelled.length_writeBits]
  omega

theorem length_publicKeyWord (t : ℕ) (pub : SE.PublicData) :
    (SE.publicKeyWord t pub).length = 1 + 12 * t := by
  simp only [SE.publicKeyWord, SE.publicResiduesWord, List.length_cons, List.length_append,
    Sanity.Levelled.length_writeBits]
  omega

/-- The fixed-width pair occupies its first two fields, even when a suffix follows it. -/
theorem pairOfWord_pairWord {t : ℕ} {c : SE.Pair} (tail : List Bool)
    (hc : c.1 < 2 ^ (4 * t) ∧ c.2 < 2 ^ (4 * t)) :
    SE.pairOfWord t (SE.pairWord t c ++ tail) = c := by
  simp only [SE.pairOfWord, SE.pairWord, List.append_assoc,
    List.take_left' (Sanity.Levelled.length_writeBits (4 * t) c.1),
    List.drop_left' (Sanity.Levelled.length_writeBits (4 * t) c.1),
    List.take_left' (Sanity.Levelled.length_writeBits (4 * t) c.2),
    Sanity.Levelled.natOfBits_writeBits hc.1, Sanity.Levelled.natOfBits_writeBits hc.2]

private theorem readPairArray_succ (t n : ℕ) (word : List Bool) :
    SE.readPairArray t (n + 1) word =
      SE.pairOfWord t word :: SE.readPairArray t n (word.drop (8 * t)) := by
  rw [SE.readPairArray, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map, List.cons.injEq, true_and]
  unfold SE.readPairArray
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop, Nat.mul_succ, Nat.add_comm]

/-- The pair-field analogue of Part I's fixed-width chunk round-trip. -/
theorem readPairArray_flatMap {t : ℕ} {B : List SE.Pair} (tail : List Bool)
    (hB : ∀ c ∈ B, c.1 < 2 ^ (4 * t) ∧ c.2 < 2 ^ (4 * t)) :
    SE.readPairArray t B.length (B.flatMap (SE.pairWord t) ++ tail) = B := by
  induction B with
  | nil => rfl
  | cons c B ih =>
    rw [List.length_cons, readPairArray_succ, List.flatMap_cons, List.append_assoc,
      List.drop_left' (length_pairWord t c), pairOfWord_pairWord _ (hB c List.mem_cons_self),
      ih (fun d hd => hB d (List.mem_cons_of_mem _ hd))]

theorem length_flatMap_pairWord (t : ℕ) (B : List SE.Pair) :
    (B.flatMap (SE.pairWord t)).length = 8 * t * B.length := by
  induction B with
  | nil => simp
  | cons c B ih =>
    simp only [List.flatMap_cons, List.length_append, length_pairWord, List.length_cons, ih,
      Nat.mul_succ, Nat.add_comm]

/-- Adapt Part I's `readClosedLanes_writeBits` to two fields per lane. -/
theorem readClosedLanes_pairWord {t ν : ℕ} {B : List SE.Pair} (ht : 0 < t) (hν : 0 < ν)
    (hlen : B.length = 1 ∨ B.length = ν)
    (hB : ∀ c ∈ B, c.1 < 2 ^ (4 * t) ∧ c.2 < 2 ^ (4 * t)) :
    SE.readClosedLanes t ν (B.flatMap (SE.pairWord t)) = some B := by
  let w := 8 * t
  let word := B.flatMap (SE.pairWord t)
  have hw : 0 < w := by dsimp [w]; omega
  have hword : word.length = w * B.length := length_flatMap_pairWord _ _
  have hle : B.length ≤ ν := by rcases hlen with h | h <;> omega
  have htake : word.take (w * ν + 1) = word := List.take_of_length_le
    (hword ▸ (Nat.mul_le_mul_left w hle).trans (Nat.le_succ _))
  have hshape : ¬ (w = 0 ∨ ν = 0 ∨ (word.length ≠ w ∧ word.length ≠ w * ν)) := by
    rw [hword]
    rcases hlen with h | h <;> simp [h, hw.ne', hν.ne']
  have hwidth : word.length / w = B.length := by rw [hword, Nat.mul_div_cancel_left _ hw]
  change (if w = 0 ∨ ν = 0 ∨ ((word.take (w * ν + 1)).length ≠ w ∧
    (word.take (w * ν + 1)).length ≠ w * ν) then none else some _) = some B
  rw [htake, ite_eq_right hshape, hwidth]
  simpa only [List.append_nil] using congrArg some (readPairArray_flatMap [] hB)

theorem readClosedLanes_length {t ν : ℕ} {word : List Bool} {B : List SE.Pair}
    (h : SE.readClosedLanes t ν word = some B) : B.length = 1 ∨ B.length = ν := by
  unfold SE.readClosedLanes at h
  let w := 8 * t
  let bits := word.take (w * ν + 1)
  change (if w = 0 ∨ ν = 0 ∨ (bits.length ≠ w ∧ bits.length ≠ w * ν) then none
    else some (SE.readPairArray t (bits.length / w) bits)) = some B at h
  split at h
  · contradiction
  · rename_i hok
    rw [← Option.some.inj h, SE.readPairArray, List.length_map, List.length_range]
    have hw : 0 < w := by omega
    have hlen : bits.length = w ∨ bits.length = w * ν := by tauto
    rcases hlen with hlen | hlen
    · left
      rw [hlen, Nat.div_self hw]
    · right
      rw [hlen, Nat.mul_div_cancel_left _ hw]

/-- A successful parse keeps the bit fields within their encoded widths. -/
theorem readClosedLanes_encodable {t ν : ℕ} {word : List Bool} {B : List SE.Pair}
    (h : SE.readClosedLanes t ν word = some B) :
    ∀ c ∈ B, c.1 < 2 ^ (4 * t) ∧ c.2 < 2 ^ (4 * t) := by
  dsimp only [SE.readClosedLanes] at h
  split at h
  · contradiction
  · rw [← Option.some.inj h, SE.readPairArray]
    rintro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    unfold SE.pairOfWord
    constructor <;> exact (Nat.ofBits_lt_two_pow _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

private theorem writeBits_natOfBits {w : ℕ} (word : List Bool) (hw : word.length = w) :
    writeBits w (natOfBits word) = word := by
  subst w
  apply List.ext_getElem (Sanity.Levelled.length_writeBits _ _)
  intro i hi hi'
  simp only [writeBits, List.getElem_ofFn, natOfBits, Nat.testBit_ofBits_lt _ _ hi']
  rfl

private theorem pairWord_pairOfWord_append_drop {t : ℕ} (word : List Bool)
    (hw : 8 * t ≤ word.length) :
    SE.pairWord t (SE.pairOfWord t word) ++ word.drop (8 * t) = word := by
  have hfirst : (word.take (4 * t)).length = 4 * t := by rw [List.length_take]; omega
  have hsecond : ((word.drop (4 * t)).take (4 * t)).length = 4 * t := by
    rw [List.length_take, List.length_drop]
    omega
  simp only [SE.pairWord, SE.pairOfWord, writeBits_natOfBits _ hfirst, writeBits_natOfBits _ hsecond]
  rw [show 8 * t = 4 * t + 4 * t by omega, List.append_assoc, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

private theorem readPairArray_reencode {t n : ℕ} (word : List Bool)
    (hw : word.length = 8 * t * n) :
    (SE.readPairArray t n word).flatMap (SE.pairWord t) = word := by
  induction n generalizing word with
  | zero =>
    have he : word = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst word
    rfl
  | succ n ih =>
    have hdrop : (word.drop (8 * t)).length = 8 * t * n := by
      rw [List.length_drop, hw, Nat.mul_succ]
      omega
    rw [readPairArray_succ, List.flatMap_cons, ih _ hdrop]
    apply pairWord_pairOfWord_append_drop
    rw [hw, Nat.mul_succ]
    omega

/-- Every accepted ciphertext word is exactly the re-encoding of its parsed pairs. -/
theorem readClosedLanes_reencode {t ν : ℕ} {word : List Bool} {B : List SE.Pair}
    (h : SE.readClosedLanes t ν word = some B) :
    B.flatMap (SE.pairWord t) = word := by
  unfold SE.readClosedLanes at h
  let w := 8 * t
  let bits := word.take (w * ν + 1)
  change (if w = 0 ∨ ν = 0 ∨ (bits.length ≠ w ∧ bits.length ≠ w * ν) then none
    else some (SE.readPairArray t (bits.length / w) bits)) = some B at h
  split at h
  · contradiction
  · rename_i hok
    have hw : 0 < w := by omega
    have hν : 0 < ν := by omega
    have hlen : bits.length = w ∨ bits.length = w * ν := by tauto
    have hle : bits.length ≤ w * ν := by
      rcases hlen with hs | hs
      · rw [hs]
        exact Nat.le_mul_of_pos_right _ hν
      · exact hs.le
    have he : bits = word := by
      apply List.take_of_length_le
      dsimp only [bits] at hle
      rw [List.length_take] at hle
      omega
    rw [← Option.some.inj h, ← he]
    apply readPairArray_reencode
    change bits.length = w * (bits.length / w)
    rcases hlen with hs | hs
    · rw [hs, Nat.div_self hw, Nat.mul_one]
    · rw [hs, Nat.mul_div_cancel_left _ hw]

/-- The exact closed evaluation-key framing decodes to the key's self-transition data. -/
theorem readClosedEvaluationKey_words {π : SE.TransitionParams} {key : SE.ClosedKey π}
    (hk : key.Valid)
    (hpub : SE.readPublicKey π (SE.publicKeyWord π.t key.publicData) = some key.publicData) :
    SE.readClosedEvaluationKey π (SE.numMonomials π) key.words.evk =
      some ⟨key.publicData.N, key.table⟩ := by
  let pub := SE.publicKeyWord π.t key.publicData
  let rows := key.table.flatMap (SE.pairWord π.t)
  have hword : (pub ++ rows).length = 1 + 12 * π.t + 8 * π.t * SE.numMonomials π := by
    rw [List.length_append, length_publicKeyWord, length_flatMap_pairWord, hk.2.2.2.2.1]
  have header : SE.ordinaryKeyHeader (1 + 12 * π.t + 8 * π.t * SE.numMonomials π)
      (pub ++ rows) = true :=
    ordinaryKeyHeader_eq_true.mpr ⟨rfl, hword⟩
  have hrows : SE.readPairArray π.t (SE.numMonomials π) rows = key.table := by
    rw [← hk.2.2.2.2.1]
    simpa only [List.append_nil] using readPairArray_flatMap (B := key.table) [] (fun c hc =>
      ⟨((hk.2.2.2.2.2.1 c hc).1).trans (pair_field_bound hk.2.2.2.2.2.2.modulus),
        ((hk.2.2.2.2.2.1 c hc).2).trans (pair_field_bound hk.2.2.2.2.2.2.modulus)⟩)
  change SE.readClosedEvaluationKey π (SE.numMonomials π) (pub ++ rows) = _
  dsimp only [SE.readClosedEvaluationKey]
  rw [ite_eq_left header, List.take_left' (length_publicKeyWord _ _),
    List.drop_left' (length_publicKeyWord _ _), hpub, hrows]
  rfl

/-- Adapt Part I's good-word decryption proof to the SE pair predicate. -/
theorem closedDec_eq_of_good {lam : ℕ} {sk word : List Bool} {b : Bool}
    (hg : SE.closedGood lam sk word b) : SE.closedDec lam sk word = b := by
  cases ht : SE.paramsTestsPass lam
  · simp only [SE.closedGood, ht, Bool.false_eq_true, ite_false] at hg
    simp only [SE.closedDec, ht, Bool.false_eq_true, ite_false, hg, List.headD_cons]
  · simp only [SE.closedGood, ht, ite_true] at hg
    obtain ⟨N, x, B, hs, hc, hg⟩ := hg
    simp only [SE.closedDec, ht, ite_true, SE.closedDecAt, hs]
    change SE.readClosedLanes (SE.params lam).toTransitionParams.t (SE.params lam).nu word = some B at hc
    rw [hc]
    have hν : 0 < (SE.params lam).nu := Nat.pow_pos (by decide)
    have hlen : 0 < B.length := by
      rcases readClosedLanes_length hc with h | h <;> simp only [h, Nat.zero_lt_one, hν]
    classical
    let good := fun c => decide (SE.CorrectLane N x c b)
    apply Lib.Lanes.majorityBit_eq_of_filter _ _ good
    · intro c hgood
      change decide (SE.CorrectLane N x c b) = true at hgood
      exact (decide_eq_true_eq.mp hgood).2
    · unfold SE.GoodBundle LaneVotes.IsGood LaneVotes.correctCount at hg
      change (7 / 8 : ℝ) * ↑B.length ≤ ↑(B.filter good).length at hg
      exact_mod_cast (show (B.length : ℝ) < 2 * ↑(B.filter good).length by
        have hpos : (0 : ℝ) < B.length := by exact_mod_cast hlen
        linarith only [hg, hpos])

end LevelledHE.Lib.SEClosed

end
