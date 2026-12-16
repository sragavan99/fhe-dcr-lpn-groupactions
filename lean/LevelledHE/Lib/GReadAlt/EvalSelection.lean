module

public import LevelledHE.Lib.GReadAlt.FormLaneWord
public import LevelledHE.Lib.GReadAlt.CoinTrace
public import LevelledHE.Defs.G.EvalLane
public import LevelledHE.Defs.G.GateInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import LevelledHE.Sanity.Samplers

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G P2
set_option maxHeartbeats 1000000

abbrev LaneWords := List (List Bool)
abbrev encLaneWords : LaneWords ↪ List Bool := encList encBits

/-- How many fair bits select a full set of votes from this bundle. -/
def selectionCount (words : LaneWords) : ℕ := (Grid.mk 0).c * Nat.log2 words.length

theorem selectionCount_unary : ComputableInPolyTime selectionCount encLaneWords encUnary := by
  have h := unary_mul' (const 201) (unary_log_two.comp (length_list encBits))
  exact h.of_enc_eq fun words => by
    simp only [Function.comp_apply, Nat.log2_eq_log_two, selectionCount, Grid.c]

/-- Bundle selection reads its consecutive index words starting at the supplied offset. -/
abbrev SelectionFields := ℕ × ℕ × LaneWords × List Bool
abbrev encSelectionFields : SelectionFields ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encLaneWords encBits))

def selectionIndex (x : SelectionFields) (vote : ℕ) : ℕ :=
  let stride := Nat.log2 x.2.2.1.length
  natOfBits (observedWord stride (x.2.2.2.drop (x.2.1 + vote * stride)))

def selectionWord (x : SelectionFields) (vote : ℕ) : List Bool :=
  x.2.2.1.getD (selectionIndex x vote) (zeroLane ⟨x.1⟩).word

def selectedBundleWord (x : SelectionFields) : List Bool :=
  ((List.range (Grid.mk x.1).c).map (selectionWord x)).flatten

private theorem selectionIndex_polyTime :
    ComputableInPolyTime (fun x : SelectionFields × ℕ => selectionIndex x.1 x.2)
      (encProd encSelectionFields encUnary) encNat := by
  have hx := fst encSelectionFields encUnary
  have hi := snd encSelectionFields encUnary
  have hw := hx.snd'.snd'.fst'
  have hc := hx.snd'.snd'.snd'
  have hs' := unary_log_two.comp ((length_list encBits).comp hw)
  have hs : ComputableInPolyTime (fun x : SelectionFields × ℕ => Nat.log2 x.1.2.2.1.length)
      (encProd encSelectionFields encUnary) encUnary :=
    hs'.of_enc_eq fun _ => by simp only [Function.comp_apply, Nat.log2_eq_log_two]
  have hoff := unary_add' hx.snd'.fst' (unary_mul' hi hs)
  exact Lib.Main.natOfBits_polyTime.comp (observedWord_polyTime.comp
    (hs.prod (bitsDropWithInput hc hoff)))

private theorem selectionWord_polyTime :
    ComputableInPolyTime (fun x : SelectionFields × ℕ => selectionWord x.1 x.2)
      (encProd encSelectionFields encUnary) encBits := by
  let ei := encProd encSelectionFields encUnary
  have hx := fst encSelectionFields encUnary
  have hget := listGetElem?_binary_with hx.snd'.snd'.fst' selectionIndex_polyTime
  have h := optionElimWithInput (body := fun (_ : SelectionFields × ℕ) word => word)
    hget (zeroLaneWord_polyTime.comp hx.fst') (snd ei encBits)
  refine h.of_enc_eq fun x => ?_
  unfold selectionWord List.getD
  cases x.1.2.2.1[selectionIndex x.1 x.2]? <;> rfl

theorem selectedBundleWord_polyTime :
    ComputableInPolyTime selectedBundleWord encSelectionFields encBits :=
  bitsFlatten (mapWith selectionWord_polyTime id' (const (List.range 201)))

private theorem selectionIndex_eq (p : Grid) (offset : ℕ) (bundle : List (G.Lane p))
    (word : List Bool) (coins : QWord (p.c * Nat.log2 bundle.length)) (i : Fin p.c)
    (hcoins : ∀ k : Fin (p.c * Nat.log2 bundle.length),
      word[offset + k.val]?.getD false = coins k) :
    selectionIndex (p.b, offset, bundle.map G.Lane.word, word) i.val =
      wordNat (fun j : Fin (Nat.log2 bundle.length) => coins (finProdFinEquiv (i, j))) := by
  rw [selectionIndex, List.length_map, wordNat, ← Sanity.Samplers.natOfBits_ofFn]
  apply congrArg natOfBits
  apply List.ext_getElem (by simp [observedWord])
  intro j hj hk
  have hj' : j < Nat.log2 bundle.length := by simpa [observedWord] using hj
  simp only [observedWord, List.getElem_map, List.getElem_range, List.getElem?_drop,
    List.getElem_ofFn]
  let k : Fin (p.c * Nat.log2 bundle.length) := finProdFinEquiv (i, ⟨j, hj'⟩)
  have he : offset + i.val * Nat.log2 bundle.length + j = offset + k.val := by
    simp only [k, finProdFinEquiv_apply_val]
    ring
  rw [he, hcoins k]

theorem selectedBundleWord_eq (p : Grid) (offset : ℕ) (bundle : List (G.Lane p))
    (word : List Bool) (coins : QWord (p.c * Nat.log2 bundle.length))
    (hcoins : ∀ k : Fin (p.c * Nat.log2 bundle.length),
      word[offset + k.val]?.getD false = coins k) :
    selectedBundleWord (p.b, offset, bundle.map G.Lane.word, word) =
      G.bundleWord (List.ofFn (evalSelectVotes p bundle coins)) := by
  unfold selectedBundleWord G.bundleWord
  rw [List.flatMap_def, List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn, Grid.c])
  intro i hi hj
  have hi' : i < p.c := by simpa only [List.length_map, List.length_range, Grid.c] using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  unfold selectionWord evalSelectVotes evalSelectLane
  dsimp only
  rw [selectionIndex_eq p offset bundle word coins ⟨i, hi'⟩ hcoins]
  simp only [List.getD, List.getElem?_map, Function.comp_apply]
  change (bundle[wordNat (fun j => coins (finProdFinEquiv ((⟨i, hi'⟩ : Fin p.c), j)))]?.map G.Lane.word).getD
      (zeroLane p).word = (bundle[wordNat (fun j => coins (finProdFinEquiv ((⟨i, hi'⟩ : Fin p.c), j)))]?.getD
      (zeroLane p)).word
  cases bundle[wordNat (fun j => coins (finProdFinEquiv ((⟨i, hi'⟩ : Fin p.c), j)))]? <;> rfl

/-- Raw operand words supplied to a gate lane, preserving the identity or NAND arity. -/
abbrev EvalLaneOperands := LaneWords ⊕ (LaneWords × LaneWords)
abbrev encEvalLaneOperands : EvalLaneOperands ↪ List Bool :=
  encSum encLaneWords (encProd encLaneWords encLaneWords)

def encodeEvalLaneOperands {p : Grid} : EvalLaneInput p → EvalLaneOperands
  | .identity bundle => .inl (bundle.map G.Lane.word)
  | .nand left right => .inr (left.map G.Lane.word, right.map G.Lane.word)

def evalLaneSelectionCount : EvalLaneOperands → ℕ
  | .inl bundle => selectionCount bundle
  | .inr (left, right) => selectionCount left + selectionCount right

theorem evalLaneSelectionCount_unary :
    ComputableInPolyTime evalLaneSelectionCount encEvalLaneOperands encUnary := by
  have h := sumElim selectionCount_unary
    (unary_add' (selectionCount_unary.comp (fst encLaneWords encLaneWords))
      (selectionCount_unary.comp (snd encLaneWords encLaneWords)))
  exact h.of_enc_eq fun x => by cases x <;> rfl

theorem evalLaneSelectionCount_eq {p : Grid} (input : EvalLaneInput p) :
    evalLaneSelectionCount (encodeEvalLaneOperands input) = input.selectionBits := by
  cases input <;> simp [evalLaneSelectionCount, encodeEvalLaneOperands, EvalLaneInput.selectionBits,
    selectionCount, Grid.c]

abbrev GateSelectionFields := ℕ × List Bool × EvalLaneOperands
abbrev encGateSelectionFields : GateSelectionFields ↪ List Bool :=
  encProd encUnary (encProd encBits encEvalLaneOperands)

def gateSelection (b : ℕ) (coins : List Bool) : EvalLaneOperands → GateInput
  | .inl bundle =>
    let votes := selectedBundleWord (b, 0, bundle, coins)
    (b, gateTruthTable (fun x _ => x), votes, votes)
  | .inr (left, right) =>
    (b, gateTruthTable (fun x y => !(x && y)), selectedBundleWord (b, 0, left, coins),
      selectedBundleWord (b, selectionCount left, right, coins))

theorem gateSelection_polyTime :
    ComputableInPolyTime (fun x : GateSelectionFields => gateSelection x.1 x.2.1 x.2.2)
      encGateSelectionFields encGateInput := by
  let ep := encProd encUnary encBits
  let ei := encProd ep encEvalLaneOperands
  let eboth := encProd encLaneWords encLaneWords
  have hl := fst ep encLaneWords
  have hr := fst ep eboth
  have hbL := hl.fst'
  have hbR := hr.fst'
  have hbundleL := snd ep encLaneWords
  have hleftR := (snd ep eboth).fst'
  have hrightR := (snd ep eboth).snd'
  have hlvotes := selectedBundleWord_polyTime.comp (hbL.prod ((const 0).prod (hbundleL.prod hl.snd')))
  have hrvotes1 := selectedBundleWord_polyTime.comp (hbR.prod ((const 0).prod (hleftR.prod hr.snd')))
  have hrvotes2 := selectedBundleWord_polyTime.comp
    (hbR.prod ((selectionCount_unary.comp hleftR).prod (hrightR.prod hr.snd')))
  have hL := (unary_to_binary.comp hbL).prod ((const (encOut := encBits) (gateTruthTable (fun x _ => x))).prod (hlvotes.prod hlvotes))
  have hR := (unary_to_binary.comp hbR).prod ((const (encOut := encBits) (gateTruthTable (fun x y => !(x && y)))).prod
    (hrvotes1.prod hrvotes2))
  have hcase : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × EvalLaneOperands => gateSelection x.1.1 x.1.2 x.2)
      ei encGateInput := by
    exact (sumElimSnd
      (left := fun (a : ℕ × List Bool) (words : LaneWords) => gateSelection a.1 a.2 (.inl words))
      (right := fun (a : ℕ × List Bool) (words : LaneWords × LaneWords) => gateSelection a.1 a.2 (.inr words))
      (ed := encGateInput) hL hR).of_enc_eq fun x => by cases x.2 <;> rfl
  have hx := id' (encIn := encGateSelectionFields)
  exact hcase.comp ((hx.fst'.prod hx.snd'.fst').prod hx.snd'.snd')

end LevelledHE.Lib.GReadAlt

end
