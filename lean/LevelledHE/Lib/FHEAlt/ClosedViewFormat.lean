module

public import LevelledHE.Lib.FHE.ClosedKeyShape
public import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Sanity.Levelled
import LevelledHE.Lib.Lanes.KeyEncryption

/-! Recover the public word and challenge from the fixed-width closed game view. -/

@[expose] public section

namespace LevelledHE.Lib.FHEAlt

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime

private def closedPublicLength (t : ℕ) (word : List Bool) : ℕ :=
  if natOfBits (word.take (4 * t)) = 0 then 4 * t + 1 else word.length - 4 * t

/-- Reframe the game view as the pair expected by the fixed-bit IND-CPA reduction.
The zero modulus identifies the dummy view, where padding follows the challenge. -/
@[no_expose] def closedViewToFixedPair (t : ℕ) (word : List Bool) : List Bool :=
  if t = 0 then encProd encBits encBits ([], word.take 1)
  else
    let n := closedPublicLength t word
    encProd encBits encBits (word.take n, (word.drop n).take (4 * t))

theorem closedViewToFixedPair_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => closedViewToFixedPair a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have ht := fst encUnary encBits
  have hw := snd encUnary encBits
  have hwidth := unary_mul' (const 4) ht
  have hmodulus := Main.natOfBits_polyTime.comp (bitsTakeWithInput hw hwidth)
  have hlen : ComputableInPolyTime (fun a : ℕ × List Bool => closedPublicLength a.1 a.2)
      (encProd encUnary encBits) encUnary := by
    exact (ite' (decide_eq' hmodulus (const 0)) (unary_add' hwidth (const 1))
      (unary_sub' (length_bits.comp hw) hwidth)).of_enc_eq fun a => by
        simp [closedPublicLength]
  have hclear := encoding_comp ((const (encOut := encBits) ([] : List Bool)).prod (bitsTakeWithInput hw (const 1)))
  have hordinary := encoding_comp ((bitsTakeWithInput hw hlen).prod
    (bitsTakeWithInput (bitsDropWithInput hw hlen) hwidth))
  exact (ite' (unary_beq ht (const 0)) hclear hordinary).of_enc_eq fun a => by
    simp [closedViewToFixedPair]

private theorem closedView_prefix_modulus (t N : ℕ) (suffix : List Bool) (hN : N < 2 ^ (4 * t)) :
    natOfBits ((writeBits (4 * t) N ++ suffix).take (4 * t)) = N := by
  rw [List.take_left' (Sanity.Levelled.length_writeBits _ _)]
  exact Sanity.Levelled.natOfBits_writeBits hN

/-- The reframing preserves every supported key shape, including the padded dummy view. -/
theorem closedViewToFixedPair_enc (S : LevelledSetup) (n : ℕ) {keys : ClosedKeys}
    (hkeys : FHE.ClosedKeyShape S n keys) (challenge : List Bool)
    (hchallenge : challenge.length = Main.freshWidth S n) :
    closedViewToFixedPair (Main.factorWidth S n)
      (encClosedView (S.tp n) ⟨keys.pk, keys.evk, challenge⟩) =
      encProd encBits encBits (encClosedPublicPart (S.tp n) (keys.pk, keys.evk), challenge) := by
  classical
  cases hkeys with
  | clear ht =>
    have hchallenge' : challenge.length = 1 := by
      simpa only [Main.freshWidth, ite_eq_right ht] using hchallenge
    simp only [Main.factorWidth, ite_eq_right ht, closedViewToFixedPair, ↓reduceIte,
      encClosedView, encClosedPublicPart, encClosedEvaluationKey, List.nil_append,
      List.take_of_length_le hchallenge'.le]
  | dummy ht =>
    let t := (S.prm n).t
    let width := 4 * t
    let pk := writeBits width 0 ++ [false]
    let padding := List.replicate (closedViewWidth (S.tp n) - (pk ++ challenge).length) false
    have htpos : t ≠ 0 := by
      have h := ht.t_ge
      change 64 ≤ t at h
      omega
    have hchallenge' : challenge.length = width := by
      simpa only [Main.freshWidth, ite_eq_left ht] using hchallenge
    have hpk : pk.length = width + 1 := by
      simp only [pk, List.length_append, Sanity.Levelled.length_writeBits, List.length_singleton]
    have hprefix : natOfBits (((pk ++ challenge) ++ padding).take width) = 0 := by
      simpa only [pk, List.append_assoc] using
        closedView_prefix_modulus t 0 ([false] ++ challenge ++ padding) (by positivity)
    simp only [Main.factorWidth, ite_eq_left ht]
    change closedViewToFixedPair t ((pk ++ challenge) ++ padding) =
      encProd encBits encBits (pk, challenge)
    unfold closedViewToFixedPair closedPublicLength
    rw [ite_eq_right htpos, ite_eq_left hprefix]
    dsimp only
    rw [List.append_assoc, List.take_left' hpk, List.drop_left' hpk, List.take_left' hchallenge']
  | @ordinary p q d ht _ _ hN _ _ _ =>
    let t := (S.prm n).t
    let width := 4 * t
    let pk := writeBits width (p * q) ++ encClosedTransitionData (S.tp n) d
    have htpos : t ≠ 0 := by
      have h := ht.t_ge
      change 64 ≤ t at h
      omega
    have hchallenge' : challenge.length = width := by
      simpa only [Main.freshWidth, ite_eq_left ht] using hchallenge
    have hprefix : natOfBits ((pk ++ challenge).take width) = p * q := by
      simpa only [pk, List.append_assoc] using
        closedView_prefix_modulus t (p * q) (encClosedTransitionData (S.tp n) d ++ challenge)
          (FHE.modulus_lt_four_width hN)
    have hNpos := Lib.Lanes.modulus_pos hN
    have hpk : (pk ++ challenge).length - width = pk.length := by
      rw [List.length_append, hchallenge', Nat.add_sub_cancel]
    simp only [Main.factorWidth, ite_eq_left ht]
    change closedViewToFixedPair t (pk ++ challenge) = encProd encBits encBits (pk, challenge)
    unfold closedViewToFixedPair closedPublicLength
    rw [ite_eq_right htpos, hprefix, ite_eq_right hNpos.ne', hpk]
    dsimp only
    rw [List.take_left, List.drop_left, List.take_of_length_le hchallenge'.le]

end LevelledHE.Lib.FHEAlt

end
