module

public import LevelledHE.Lib.GClosed.Keys
public import LevelledHE.Lib.GSetupAlt.DecMachine
public import LevelledHE.Lib.GCycleAlt.ClosedEncMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GCycleAlt Cslib Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encNat encBool)

abbrev ClosedFreshDecInput := ℕ × ℕ × ℕ × ReversibleCircuit × ℕ × List Bool

abbrev encClosedFreshDecInput : ClosedFreshDecInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat
    (encProd ReversibleCircuit.enc (encProd encNat encBits))))

/-- The fresh decryption branch computes on raw words, checking the two point lengths
before interpreting the first point with the saved reversible circuit. -/
def closedFreshDecWord (x : ClosedFreshDecInput) : Bool :=
  let (b, width, order, circuit, secret, word) := x
  if word.length = 2 * width then
    closedTapeAction b width circuit ((secret + 1) % order) (word.take width) == word.drop width
  else false

theorem closedFreshDecWord_polyTime :
    ComputableInPolyTime closedFreshDecWord encClosedFreshDecInput encBool := by
  let enc := encClosedFreshDecInput
  have hIn : ComputableInPolyTime (id : ClosedFreshDecInput → ClosedFreshDecInput) enc enc := id'
  have hb := hIn.fst'
  have hwidth := hIn.snd'.fst'
  have horder := hIn.snd'.snd'.fst'
  have hc := hIn.snd'.snd'.snd'.fst'
  have hsecret := hIn.snd'.snd'.snd'.snd'.fst'
  have hword := hIn.snd'.snd'.snd'.snd'.snd'
  have hleft := bitsTakeWithInput hword hwidth
  have hright := bitsDropWithInput hword hwidth
  have hactor := binary_mod' (binary_add' hsecret (const 1)) horder
  have haction := closedTapeAction_polyTime.comp (hb.prod (hwidth.prod (hc.prod (hactor.prod hleft))))
  have hvalid := (length_bits.comp hword).decide_eq' (unary_mul' (const 2) hwidth)
  refine (ite' hvalid (haction.decide_eq' hright) (const false)).of_enc_eq fun x => congrArg encBool ?_
  rcases x with ⟨b, width, order, circuit, secret, word⟩
  simp only [closedFreshDecWord, Function.comp_apply, id_eq, decide_eq_true_eq,
    beq_eq_decide]

private theorem take_as_points (word : List Bool) {width : ℕ} (h : width ≤ word.length) :
    List.ofFn (fun i : Fin width => word[i.val]?.getD false) = word.take width := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left h]
  · intro i h₁ h₂
    have hi : i < word.length := by
      simpa only [List.length_take, Nat.min_eq_left h, List.length_ofFn] using
        (show i < width from by simpa only [List.length_ofFn] using h₁).trans_le h
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem drop_as_points (word : List Bool) {width : ℕ} (h : word.length = 2 * width) :
    List.ofFn (fun i : Fin width => word[width + i.val]?.getD false) = word.drop width := by
  have hlen : (word.drop width).length = width := by
    rw [List.length_drop, h]
    omega
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro i h₁ h₂
    have hi : width + i < word.length := by
      rw [h]
      simp only [List.length_ofFn] at h₁
      omega
    simp only [List.getElem_ofFn, List.getElem_drop, List.getElem?_eq_getElem hi, Option.getD_some]

theorem closedFreshDecWord_eq (b : ℕ) (desc : DescriptionHeader) (circuit : ReversibleCircuit)
    (secret : ℕ) (word : List Bool) :
    closedFreshDecWord (b, desc.pointBits, desc.order, circuit, secret, word) =
      (P2.decodePointPair desc.pointBits word).elim false (closedDecFresh b desc circuit secret) := by
  by_cases h : word.length = 2 * desc.pointBits
  · have hsize : desc.pointBits ≤ word.length := by omega
    simp only [closedFreshDecWord, P2.decodePointPair, ite_eq_left h, Option.elim_some,
      closedDecFresh, take_as_points word hsize, drop_as_points word h]
  · simp only [closedFreshDecWord, P2.decodePointPair, ite_eq_right h, Option.elim_none]

theorem evaluatedDec_eq_levelledDec (p : Params) (secretWord word : List Bool)
    (hsecret : secretWord.length = p.b) :
    (decodeBundle p.grid p.nu word).elim false (readLaneMajority (natOfBits secretWord)) =
      levelledDec p.grid p.nu secretWord word := by
  unfold levelledDec
  change secretWord.length = p.grid.b at hsecret
  rw [ite_eq_left hsecret]
  cases decodeBundle p.grid p.nu word <;> rfl

end LevelledHE.Lib.GClosed
end
