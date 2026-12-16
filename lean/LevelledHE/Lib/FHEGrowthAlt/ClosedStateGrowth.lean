module

public import LevelledHE.Lib.FHE.ClosedOuterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen

/-! Encoded lengths of the closed evaluator's pending gates and bundle store. -/

@[expose] public section

namespace LevelledHE.Lib.FHEGrowthAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM
open LevelledHE.Lib.FHE

/-- Removing pending gates and replacing a bundle charges at most the new framed bundle. -/
theorem closedGateState_update_length (s : ClosedGateState) (is : List ℕ)
    (his : is.Sublist s.indices) (w : ℕ) (B : List ℕ) :
    (encClosedGateState {s with indices := is, bundles := s.bundles.set w B}).length ≤
      (encClosedGateState s).length + 2 * (encList encNat B).length + 1 := by
  have hi := length_encList_sublist encUnary his
  have hB := length_encList_set_le (encList encNat) s.bundles w B
  enc_len [encClosedGateState_apply]

/-- The pending-gate count, lane count, and modulus encoding each fit inside the state word. -/
theorem closedGateState_fields_le (s : ClosedGateState) :
    s.indices.length ≤ (encClosedGateState s).length ∧
    s.laneCount ≤ (encClosedGateState s).length ∧
    (encNat s.key.N).length ≤ (encClosedGateState s).length := by
  have hi := length_le_length_encList encUnary s.indices
  have hN : (encNat s.key.N).length ≤ (encTransitionData s.key).length := by
    enc_len [encTransitionData_apply]
  exact ⟨by enc_len [encClosedGateState_apply], by enc_len [encClosedGateState_apply],
    by enc_len [encClosedGateState_apply]⟩

/-- Residues modulo the square need at most twice the bit length of the modulus. -/
theorem closedGateResidue_length_le {N c : ℕ} (hc : c < N ^ 2) :
    (encNat c).length ≤ 2 * (encNat N).length := by
  have hmul := length_encNat_mul_le N N
  rw [← pow_two] at hmul
  exact (length_encNat_mono hc.le).trans (hmul.trans (by omega))

/-- The encoded length of a bundle of square-modulus residues. -/
theorem closedGateBundle_length_le {N : ℕ} (B : List ℕ)
    (hrange : ∀ c ∈ B, c < N ^ 2) :
    (encList encNat B).length ≤ (4 * (encNat N).length + 1) * B.length := by
  have h := length_encList_le encNat B (fun c hc => closedGateResidue_length_le (hrange c hc))
  rw [Nat.mul_comm]
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-- The update bound with a gate's known output count and residue range. -/
theorem closedGateState_update_length_of_residues (s : ClosedGateState) (is : List ℕ)
    (his : is.Sublist s.indices) (w : ℕ) (B : List ℕ)
    (hlen : B.length = s.laneCount) (hrange : ∀ c ∈ B, c < s.key.N ^ 2) :
    (encClosedGateState {s with indices := is, bundles := s.bundles.set w B}).length ≤
      (encClosedGateState s).length +
        (2 * ((4 * (encNat s.key.N).length + 1) * s.laneCount) + 1) := by
  have h := closedGateBundle_length_le B hrange
  rw [hlen] at h
  have hstep := closedGateState_update_length s is his w B
  omega

end LevelledHE.Lib.FHEGrowthAlt

end
