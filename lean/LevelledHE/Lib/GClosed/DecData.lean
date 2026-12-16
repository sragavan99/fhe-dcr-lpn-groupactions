module

public import LevelledHE.Lib.GClosed.KeyWidths
public import LevelledHE.Lib.GClosed.Keys
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GCycle Cslib Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM (ComputableInPolyTime encSilentOption)

/-- Leave room to detect an extra bit beyond either possible closed ciphertext format. -/
def closedDecCutoff (F : ActionFamily) (p : Params) (sk : List Bool) : ℕ :=
  max (closedEvalWidth p) ((readClosedKey F p.b sk).elim 0 fun (_, desc, _) => 1 + 2 * desc.pointBits) + 1

private theorem decodePointPair_bad_width (desc : DescriptionHeader) (word : List Bool)
    (h : 2 * desc.pointBits < word.length) : P2.decodePointPair desc.pointBits word = none := by
  simp only [P2.decodePointPair, ite_eq_right (Nat.ne_of_gt h)]

private theorem decodeBundle_bad_width (p : Params) (word : List Bool)
    (h : p.nu * laneWidth p.grid < word.length) : decodeBundle p.grid p.nu word = none := by
  simp only [decodeBundle, decodeBundleWith, ite_eq_right (Nat.ne_of_gt h)]

private theorem preserves_prefix_of_rejectLong (dec : List Bool → Bool) (limit : ℕ)
    (h : ∀ word : List Bool, limit ≤ word.length → dec word = false) (ciphertext : List Bool) :
    dec (ciphertext.take limit) = dec ciphertext := by
  by_cases hShort : ciphertext.length ≤ limit
  · rw [List.take_of_length_le hShort]
  · have hLong : limit ≤ ciphertext.length := by omega
    rw [h ciphertext hLong, h _ (by rw [List.length_take, Nat.min_eq_left hLong])]

private theorem payload_widths_lt {a b n : ℕ} (h : max (1 + a) (1 + b) + 1 ≤ n + 1) :
    a < n ∧ b < n := by
  have ha := le_max_left (1 + a) (1 + b)
  have hb := le_max_right (1 + a) (1 + b)
  omega

private theorem closedDec_rejectLong (F : ActionFamily) (p : Params) (sk ciphertext : List Bool)
    (h : closedDecCutoff F p sk ≤ ciphertext.length) :
    closedDec F p sk ciphertext = false := by
  rcases hkey : readClosedKey F p.b sk with _ | ⟨pp, desc, fields⟩
  · simp only [closedDec, hkey]
  cases ciphertext with
  | nil => simp [closedDec, hkey]
  | cons tag word =>
    have hWidth : max (1 + p.nu * laneWidth p.grid) (1 + 2 * desc.pointBits) + 1 ≤
        word.length + 1 := by
      simpa only [closedDecCutoff, hkey, Option.elim_some, closedEvalWidth, List.length_cons] using h
    obtain ⟨heval, hfresh⟩ := payload_widths_lt hWidth
    rcases hfields : decodeClosedSecretFields p.b desc.tapeBits fields with _ | ⟨tape, secret⟩
    · cases tag <;> simp only [closedDec, hkey, hfields]
    · cases tag
      · simp only [closedDec, hkey, hfields, decodePointPair_bad_width desc word hfresh, Option.elim_none]
      · simp only [closedDec, hkey, hfields, decodeBundle_bad_width p word heval, Option.elim_none]

theorem closedDec_take (F : ActionFamily) (p : Params) (sk ciphertext : List Bool) :
    closedDec F p sk (ciphertext.take (closedDecCutoff F p sk)) = closedDec F p sk ciphertext :=
  preserves_prefix_of_rejectLong (closedDec F p sk) (closedDecCutoff F p sk)
    (closedDec_rejectLong F p sk) ciphertext

theorem closedDec_take_of_cutoff_le (F : ActionFamily) (p : Params) (sk ciphertext : List Bool)
    {cutoff : ℕ} (hcutoff : closedDecCutoff F p sk ≤ cutoff) :
    closedDec F p sk (ciphertext.take cutoff) = closedDec F p sk ciphertext :=
  preserves_prefix_of_rejectLong (closedDec F p sk) cutoff
    (fun word h => closedDec_rejectLong F p sk word (hcutoff.trans h)) ciphertext

theorem closedDecCutoff_supported_le (F : ActionFamily) (p : Params) {keys : P2.QuantumKeys}
    (hkeys : keys ∈ (ProbComp.eval (closedKeyGen F p)).support) :
    closedDecCutoff F p keys.secretKey ≤ max (closedEvalWidth p) (1 + 2 * F.pointBits p.b) + 1 := by
  rcases closedKeyGen_support F p hkeys with rfl | ⟨D, tape, origin, secret, actors, hD, ht, rfl⟩
  · have he : readClosedKey F p.b [] = none := rfl
    change closedDecCutoff F p [] ≤ _
    simp only [closedDecCutoff, he, Option.elim_none, max_eq_left (Nat.zero_le _)]
    exact Nat.add_le_add_right (le_max_left ..) _
  · let key := closedKeyFromActors F p D tape origin secret actors
    change closedDecCutoff F p (closedSecretKeyWord p.b D.pp tape secret) ≤ _
    have he := readClosedKey_delimit hD (tape ++ writeBits p.b secret)
    unfold closedDecCutoff
    rw [closedSecretKeyWord, List.append_assoc, he]
    simp only [Option.elim_some, F.pointWidth p.b D.pp D hD]
    exact le_rfl

theorem readFrame_none_or_canonical (word : List Bool) :
    P2.readFrame word =
      if delimit (undelimit word) ++ dropDelimited word = word then
        some (undelimit word, dropDelimited word) else none := by
  induction word using P2.readFrame.induct with
  | case1 rest => simp [P2.readFrame, delimit, undelimit, dropDelimited]
  | case2 bit rest ih =>
    simp [P2.readFrame, ih, delimit, undelimit, dropDelimited]
  | case3 word hfalse htrue =>
    cases word with
    | nil => simp [P2.readFrame, delimit, undelimit, dropDelimited]
    | cons tag tail =>
      cases tag
      · exact False.elim (hfalse tail rfl)
      · cases tail with
        | nil => simp [P2.readFrame, delimit, undelimit, dropDelimited]
        | cons bit tail => exact False.elim (htrue bit tail rfl)

theorem readFrame_polyTime :
    ComputableInPolyTime P2.readFrame encBits (encSilentOption (encProd encBits encBits)) := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
  let enc := encProd encBits encBits
  have hA := ComputableInPolyTime.undelimit
  have hB := ComputableInPolyTime.dropDelimited
  have hcanonical := ((ComputableInPolyTime.delimit.comp hA).bitsAppend hB).decide_eq' id'
  have hsome : ComputableInPolyTime (some : List Bool × List Bool → Option (List Bool × List Bool))
      enc (encSilentOption enc) := optionSome enc
  refine (ite' hcanonical (hsome.comp (hA.prod hB)) (const none)).of_enc_eq fun x => ?_
  apply congrArg (encSilentOption enc)
  rw [readFrame_none_or_canonical]
  simp only [Function.comp_apply, decide_eq_true_eq]

end LevelledHE.Lib.GClosed
end
