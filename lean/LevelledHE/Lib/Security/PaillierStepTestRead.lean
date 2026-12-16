module

public import LevelledHE.Lib.Security.PaillierStepTestInsert
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! The simulator reads a plaintext in the same slot and view encodings used for insertion. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepTestRead.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Secure
open ComputableInPolyTime

/-- Binary indices with the same tags as the Paillier test advice. -/
abbrev encPaillierSlot : PaillierSlot ↪ List Bool := encPaillierTestSlot

private abbrev KeyReadInput := (ℕ × Bool) × EvalKey
private abbrev encKeyReadInput : KeyReadInput ↪ List Bool :=
  encProd (encProd encNat encBool) encEvalKey

private theorem readPaillierPlaintext_key_polyTime :
    ComputableInPolyTime (fun a : KeyReadInput × PaillierSlot =>
      readPaillierPlaintext a.2 a.1.1.1 a.1.1.2 ⟨.empty, .key a.1.2, []⟩)
      (encProd encKeyReadInput encPaillierSlot) encNat := by
  let encHeader := encProd encNat encBool
  have hHeader := fst encHeader encEvalKey
  have hKey := snd encHeader encEvalKey
  have hunit := fst encKeyReadInput encUnit
  have hN := hHeader.fst'.comp hunit
  have hb := hHeader.snd'.comp hunit
  have hChallenge := ite' hb (binary_div' hN (const 2)) (const 0)
  let encPair := encProd encNat encNat
  have hpair := snd encKeyReadInput encPair
  have hBits := encEvalKey_keyBits_polyTime (hKey.comp (fst encKeyReadInput encPair))
  have hLayerBits := listGetD_binary (encA := encList encNat) [] hBits hpair.fst'
  have hBit := listGetD_binary (encA := encNat) 0 hLayerBits hpair.snd'
  let encTriple := encProd encNat encPair
  have htriple := snd encKeyReadInput encTriple
  have hTransitions := encEvalKey_transitions_polyTime (hKey.comp (fst encKeyReadInput encTriple))
  have hLayer := listGetD_binary (encA := encList encTransitionData) [] hTransitions htriple.fst'
  have hData := listGetD_binary (encA := encTransitionData) default hLayer htriple.snd'.fst'
  have hMono := listGetD_binary (encA := encNat) 0 (encTransitionData_monomials_polyTime hData) htriple.snd'.snd'
  refine (encPaillierTestSlot_elim_polyTime hChallenge hBit hMono).of_enc_eq fun a => ?_
  cases a.2 <;> rfl

/-- The selected plaintext is a polynomial-time function of the typed simulator output, modulus,
bit and slot, including the zero fallback for a view with no evaluation data. -/
theorem readPaillierPlaintext_polyTime :
    ComputableInPolyTime (fun a : ((ℕ × Bool) × View) × PaillierSlot =>
      readPaillierPlaintext a.2 a.1.1.1 a.1.1.2 a.1.2)
      (encProd (encProd (encProd encNat encBool) encPaillierAux) encPaillierSlot) encNat := by
  let encHeader := encProd encNat encBool
  let encRead := encProd (encProd encHeader encPaillierAux) encPaillierSlot
  have hv := (fst (encProd encHeader encPaillierAux) encPaillierSlot).snd'
  have hk := encPaillierAux_evk_polyTime hv
  have hnone : ComputableInPolyTime (fun _ : (((ℕ × Bool) × View) × PaillierSlot) × Unit => 0)
      (encProd encRead encUnit) encNat := const 0
  have hContext := fst encRead encEvalKey
  have hHeader := (fst (encProd encHeader encPaillierAux) encPaillierSlot).fst'.comp hContext
  have hSlot := (snd (encProd encHeader encPaillierAux) encPaillierSlot).comp hContext
  have hKey := readPaillierPlaintext_key_polyTime.comp
    ((hHeader.prod (snd encRead encEvalKey)).prod hSlot)
  refine ((encEvaluationKey_elim_polyTime hnone hnone hKey).comp (id'.prod hk)).of_enc_eq fun a => ?_
  cases h : a.1.2.evk <;> simp [Function.comp_apply, readPaillierPlaintext,
    encEvaluationKey_elim, encEvaluationKey_toSum, h]

end LevelledHE.Lib.Security

end
