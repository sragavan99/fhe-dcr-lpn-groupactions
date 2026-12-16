module

public import LevelledHE.Lib.Security.PaillierStepTestInsert
public import LevelledHE.Defs.Hybrids
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! Compose typed Paillier ciphertext insertion with the original advised view test. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepTest.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.Lib.Secure Turing.MultiTapeTM
open ComputableInPolyTime

/-- The challenge width, selected ciphertext slot, and original advised test's advice. -/
abbrev encPaillierTestAdvice : ℕ × PaillierSlot × List Bool ↪ List Bool :=
  encProd encUnary (encProd encPaillierTestSlot encBits)

theorem length_encPaillierTestAdvice (t : ℕ) (s : PaillierSlot) (adv : List Bool) :
    (encPaillierTestAdvice (t, s, adv)).length =
      2 * t + 2 * (encPaillierTestSlot s).length + adv.length + 2 := by
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
  omega

private theorem length_encPaillierTestSlot_le (s : PaillierSlot) (bound : ℕ)
    (h : match s with
      | .challenge => True
      | .keyBit i j => i ≤ bound ∧ j ≤ bound
      | .monomial i k j => i ≤ bound ∧ k ≤ bound ∧ j ≤ bound) :
    (encPaillierTestSlot s).length ≤ 6 * bound + 5 := by
  have hsize (i : ℕ) (hi : i ≤ bound) : (encNat i).length ≤ bound :=
    (length_encNat_eq_size i).trans_le ((Nat.size_le_self i).trans hi)
  cases s with
  | challenge =>
    change 1 ≤ _
    omega
  | keyBit i j =>
    have hi := hsize i h.1
    have hj := hsize j h.2
    simp only [encPaillierTestSlot_apply, encPaillierTestSlot_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd]
    omega
  | monomial i k j =>
    have hi := hsize i h.1
    have hk := hsize k h.2.1
    have hj := hsize j h.2.2
    simp only [encPaillierTestSlot_apply, encPaillierTestSlot_toSum, encSum_inr,
      List.length_cons, length_encProd]
    omega

/-- A numeric bound on the selected slot's indices also bounds the packed advice length. -/
theorem length_encPaillierTestAdvice_le (t : ℕ) (s : PaillierSlot) (adv : List Bool) (bound : ℕ)
    (h : match s with
      | .challenge => True
      | .keyBit i j => i ≤ bound ∧ j ≤ bound
      | .monomial i k j => i ≤ bound ∧ k ≤ bound ∧ j ≤ bound) :
    (encPaillierTestAdvice (t, s, adv)).length ≤ 2 * t + 12 * bound + adv.length + 12 := by
  rw [length_encPaillierTestAdvice]
  have hlen := length_encPaillierTestSlot_le s bound h
  omega

private theorem encodeView_polyTime : ComputableInPolyTime encodeView encPaillierAux encBits := by
  have hv : ComputableInPolyTime (id : View → View) encPaillierAux encPaillierAux := id'
  have hkey := (encPaillierAux_pk_polyTime hv).prod (encPaillierAux_evk_polyTime hv)
  exact encoding_comp ((encoding_comp hkey).prod (encPaillierAux_challenge_polyTime hv))

private abbrev PaillierTestInput := (ℕ × ℕ × PaillierSlot × List Bool) × (ℕ × View × ℕ)

private abbrev encTypedPaillierChallenge : ℕ × View × ℕ ↪ List Bool :=
  encProd encNat (encProd encPaillierAux encNat)

private abbrev encPaillierTestIn : PaillierTestInput ↪ List Bool :=
  encProd (encProd encUnary encPaillierTestAdvice) encTypedPaillierChallenge

private def paillierStepTest (A : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (a : PaillierTestInput) : ProbComp Bool :=
  A ((a.1.1, a.1.2.2.2),
    encodeView (insertPaillierCiphertext a.1.2.2.1 a.1.2.1 a.2.2.2 a.2.2.1))

private theorem paillierStepTest_ppt {A : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hA : IsPPTOn encAdvisedInput encBool A) :
    IsPPTOn encPaillierTestIn encBool (paillierStepTest A) := by
  let encHeader := encProd encUnary encPaillierTestAdvice
  have hheader := fst encHeader encTypedPaillierChallenge
  have hc := (snd encHeader encTypedPaillierChallenge).snd'
  have hview := insertPaillierCiphertext_polyTime.comp
    (((hheader.snd'.fst'.prod hc.snd').prod hc.fst').prod hheader.snd'.snd'.fst')
  exact hA.preprocess ((hheader.fst'.prod hheader.snd'.snd'.snd').prod
    (encodeView_polyTime.comp hview))

/-- A strict PPT test on the hybrid's words agrees on every typed challenge with inserting the
challenge into its saved view and calling the original adversary. -/
theorem exists_paillierStep_test {A : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hA : IsPPTOn encAdvisedInput encBool A) :
    ∃ B : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool B ∧
      ∀ (n t : ℕ) (s : PaillierSlot) (adv : List Bool) (N : ℕ) (tmpl : View) (c : ℕ),
        B ((n, encPaillierTestAdvice (t, s, adv)), encPaillierInput (N, encPaillierAux tmpl, c)) =
          A ((n, adv), encodeView (insertPaillierCiphertext s t c tmpl)) := by
  obtain ⟨B, hB, heq⟩ := (paillierStepTest_ppt hA).exists_bool_factor (words := encAdvisedInput)
    (toWords := fun a => ((a.1.1, encPaillierTestAdvice a.1.2),
      encPaillierInput (a.2.1, encPaillierAux a.2.2.1, a.2.2.2))) fun _ => rfl
  refine ⟨B, hB, fun n t s adv N tmpl c => ?_⟩
  exact (heq ((n, t, s, adv), N, tmpl, c)).symm

end LevelledHE.Lib.Security

end
