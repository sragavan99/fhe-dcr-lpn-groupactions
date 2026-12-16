module

public import LevelledHE.Lib.GClosed.Selection
public import CslibFrontier.Foundations.Data.List.RowMajor

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Encoding Cslib.Probability

theorem width_rawClosedKey_payload {count w : ℕ}
    (points : P2.PointPair (List Bool)) (pairs : Fin count → P2.PointPair (List Bool))
    (hp : points.1.length = w ∧ points.2.length = w)
    (hs : ∀ j, (pairs j).1.length = w ∧ (pairs j).2.length = w) :
    (points.1 ++ points.2 ++ closedPairTableWord id pairs).length =
      2 * w + count * (2 * w) := by
  have hlen (indices : List (Fin count)) :
      (indices.flatMap fun j => (pairs j).1 ++ (pairs j).2).length =
        indices.length * (2 * w) := by
    induction indices with
    | nil => simp
    | cons j indices ih =>
      simp only [List.flatMap_cons, List.length_append, (hs j).1, (hs j).2, ih,
        List.length_cons, Nat.succ_mul]
      omega
  simp only [closedPairTableWord, id_eq, List.length_append, hp.1, hp.2, hlen,
    List.length_finRange]
  omega

theorem decodeClosedEvalFields_payload {count w : ℕ}
    (points : P2.PointPair (List Bool)) (pairs : Fin count → P2.PointPair (List Bool))
    (hp : points.1.length = w ∧ points.2.length = w)
    (hs : ∀ j, (pairs j).1.length = w ∧ (pairs j).2.length = w) :
    decodeClosedEvalFields count w
      (points.1 ++ points.2 ++ closedPairTableWord id pairs) =
      some (⟨(fun i => points.1[i.val]?.getD false, fun i => points.2[i.val]?.getD false),
        fun j => (fun i => (pairs j).1[i.val]?.getD false, fun i => (pairs j).2[i.val]?.getD false)⟩ :
        ClosedEvalKey count w) := by
  let tail := closedPairTableWord id pairs
  have hpoints : (points.1 ++ points.2).length = 2 * w := by
    rw [List.length_append, hp.1, hp.2, two_mul]
  have htail : tail.length = count * (2 * w) := by
    have h := width_rawClosedKey_payload points pairs hp hs
    change (points.1 ++ points.2 ++ tail).length = _ at h
    simp only [List.length_append, hpoints] at h
    omega
  have hfirst : P2.decodePointPair w (points.1 ++ points.2) =
      some (fun i => points.1[i.val]?.getD false, fun i => points.2[i.val]?.getD false) := by
    rw [P2.decodePointPair, ite_eq_left hpoints]
    congr 1
    apply Prod.ext
    · funext i
      change (points.1 ++ points.2)[i.val]?.getD false = points.1[i.val]?.getD false
      rw [List.getElem?_append_left (hp.1.symm ▸ i.isLt)]
    · funext i
      change (points.1 ++ points.2)[w + i.val]?.getD false = points.2[i.val]?.getD false
      rw [List.getElem?_append_right (by rw [hp.1]; omega), hp.1, Nat.add_sub_cancel_left]
  have hread (j : Fin count) (k : ℕ) (hk : k < 2 * w) :
      tail[j.val * (2 * w) + k]? = ((pairs j).1 ++ (pairs j).2)[k]? := by
    unfold tail closedPairTableWord
    have hj : j.val < (List.finRange count).length := by simp
    rw [List.getElem?_flatMap_mul_add _ _ (2 * w) (fun i _ => by
      simp only [id_eq, List.length_append, (hs i).1, (hs i).2, two_mul])
      hj hk]
    have hindex : (List.finRange count)[j.val] = j := by simp
    rw [hindex]
    rfl
  change decodeClosedEvalFields count w (points.1 ++ points.2 ++ tail) = _
  unfold decodeClosedEvalFields
  rw [List.take_left' hpoints, List.drop_left' hpoints, hfirst]
  simp only [Bind.bind, Option.bind, htail, ↓reduceIte]
  congr 1
  congr 1
  funext j
  apply Prod.ext
  · funext i
    change tail[j.val * (2 * w) + i.val]?.getD false = (pairs j).1[i.val]?.getD false
    rw [hread j _ (by omega), List.getElem?_append_left ((hs j).1.symm ▸ i.isLt)]
  · funext i
    change tail[j.val * (2 * w) + w + i.val]?.getD false = (pairs j).2[i.val]?.getD false
    rw [Nat.add_assoc, hread j _ (by omega),
      List.getElem?_append_right (by rw [(hs j).1]; omega), (hs j).1, Nat.add_sub_cancel_left]

theorem closedEval_of_goodKey {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {key : ClosedKey p} (hkey : key.GoodFor F D) (C : P2.BooleanCircuit)
    (ciphertexts : List (List Bool)) (hcount : ciphertexts.length = C.1) :
    closedEval F p (closedKeyWords (some key)).evalKey (some C) ciphertexts =
      EvalProcedure.ofRaw F p.b D.pointBits D.pp
        ⟨(closedStages p D.order D.pointBits C (key.rawEvalKey D.pointBits) ciphertexts).qubits,
          closedDelivered p <$> (closedStages p D.order D.pointBits C
            (key.rawEvalKey D.pointBits) ciphertexts).program⟩ := by
  have hD := hkey.2.1
  have hvalid : some D.pp ∈ (ProbComp.eval (F.setup p.b)).support :=
    (F.descriptionSupport p.b D.pp).mpr ⟨D, hD⟩
  have hpp := F.descriptionWidth p.b D.pp hvalid
  have hw := F.pointWidth p.b D.pp D hD
  have widths (pair : P2.PointPair (List Bool)) (a : D.Group) (h : closedWordHasShift D pair a) :
      pair.1.length = D.pointBits ∧ pair.2.length = D.pointBits := by
    obtain ⟨x, hx, hy⟩ := h
    rw [hx, hy, pointWord_length, pointWord_length]
    exact ⟨rfl, rfl⟩
  have fields : decodeClosedEvalFields p.dictionaryList.length D.pointBits
      (key.points.1 ++ key.points.2 ++ closedPairTableWord id key.pairs) =
      some (key.rawEvalKey D.pointBits) :=
    decodeClosedEvalFields_payload key.points key.pairs (widths _ _ hkey.2.2.2.2.1)
      (fun j => widths _ _ (hkey.2.2.2.2.2 j))
  unfold closedEval
  have hword : (closedKeyWords (some key)).evalKey =
      delimit D.pp ++ (key.points.1 ++ key.points.2 ++ closedPairTableWord id key.pairs) := by
    simp only [closedKeyWords, closedEvalKeyWord, hkey.1, List.append_assoc]
  rw [hword, readClosedKey_delimit hD]
  simp only [hpp, hw, hcount, and_self, ↓reduceIte, fields]

private theorem mapM_option_of_refines {α β : Type} {f g : α → Option β}
    (h : ∀ x y, f x = some y → g x = some y) {xs : List α} {ys : List β}
    (heq : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => simpa only [List.mapM_nil] using heq
  | cons x xs ih =>
    rw [List.mapM_cons] at heq ⊢
    cases hx : f x with
    | none => simp [hx] at heq
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at heq
      | some zs =>
        simp only [hx, Bind.bind, Option.bind, hxs, Pure.pure] at heq
        simp only [h x y hx, Bind.bind, Option.bind, ih hxs, Pure.pure, heq]

theorem decodeBundleOfWidth_of_decodeBundle {p : Grid} {n : ℕ} {word : List Bool}
    {lanes : List (Lane p)} (h : decodeBundle p n word = some lanes) :
    decodeBundleOfWidth p n word = some lanes := by
  unfold decodeBundle decodeBundleWith at h
  unfold decodeBundleOfWidth decodeBundleWith
  split at h
  · rw [ite_eq_left ‹_›]
    refine mapM_option_of_refines (fun i lane hi => ?_) h
    unfold decodeLane at hi
    split at hi
    · exact hi
    · simp at hi
  · simp at h

theorem closedInput_spec {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {C : P2.BooleanCircuit} (s : ClosedEvalSetting F p D C) (i : Fin C.1) :
    (∃ pair : P2.PointPair D.Point, s.input i = .fresh (encodePointPair D pair) ∧
      HasHiddenShift D pair ((s.key.secret : D.Group) + (P2.bitNat (s.bits i) : D.Group))) ∨
    (∃ lanes, s.input i = .evaluated lanes ∧ lanes.length = p.nu ∧
      closedGoodBundle s.key.secret (s.bits i) lanes) := by
  have h := s.ciphertextsGood i
  rcases hw : s.ciphertexts i with _ | ⟨tag, word⟩
  · rw [hw] at h
    exact False.elim h
  · cases tag
    · rw [hw] at h
      obtain ⟨pair, hpair, hshift⟩ := h
      refine Or.inl ⟨pair, ?_, hshift⟩
      simp only [ClosedEvalSetting.input, hw, closedEvalInput, decodeClosedCiphertext,
        ← hpair, decode_pointPairWord D]
      rfl
    · rw [hw] at h
      obtain ⟨lanes, hlanes, hgood⟩ := h
      refine Or.inr ⟨lanes, ?_, length_decodeBundleWith hlanes, hgood⟩
      simp only [ClosedEvalSetting.input, hw, closedEvalInput, decodeClosedCiphertext,
        decodeBundleOfWidth_of_decodeBundle hlanes]
      rfl

theorem closedInput_good {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {C : P2.BooleanCircuit} (s : ClosedEvalSetting F p D C) (i : Fin C.1) :
    LaneVotes.IsGood (7 / 10) s.correct (s.bits i) (s.inputBundle i) := by
  rcases closedInput_spec s i with ⟨pair, hin, hshift⟩ | ⟨lanes, hin, _, hgood⟩
  · rw [ClosedEvalSetting.inputBundle, hin]
    have hc : s.correct (.inl (encodePointPair D pair)) (s.bits i) := ⟨pair, rfl, hshift⟩
    simp [LaneVotes.IsGood, LaneVotes.correctCount, hc]
    norm_num
  · rw [ClosedEvalSetting.inputBundle, hin]
    have hgood := (closedGoodBundle_iff p.grid s.key.secret (s.bits i) lanes).mp hgood
    unfold LaneVotes.IsGood LaneVotes.correctCount at hgood ⊢
    rw [List.length_map, List.filter_map, List.length_map]
    apply hgood.trans
    apply le_of_eq
    congr 2

end LevelledHE.Lib.GClosed
end
