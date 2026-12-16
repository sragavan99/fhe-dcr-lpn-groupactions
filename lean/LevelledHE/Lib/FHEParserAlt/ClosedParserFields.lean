module

public import LevelledHE.Lib.FHE.ClosedKeyFormat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-! Polynomial-time reading of fixed chunks and the serialized transition fields. -/

@[expose] public section

namespace LevelledHE.Lib.FHEParserAlt

open Turing.MultiTapeTM ComputableInPolyTime
open FHE (readChunks readFixedWords readField readFields)

abbrev ChunkInput := ℕ × ℕ × List Bool
abbrev encChunkInput : ChunkInput ↪ List Bool := encProd encUnary (encProd encUnary encBits)

private theorem readChunks_polyTime {α : Type} {enc : α ↪ List Bool} {read : List Bool → α}
    (hread : ComputableInPolyTime read encBits enc) :
    ComputableInPolyTime (fun a : ChunkInput => readChunks read a.1 a.2.1 a.2.2) encChunkInput
      (encList enc) := by
  let tail := encProd encUnary encBits
  let hp := fst encChunkInput encUnary
  let hi := snd encChunkInput encUnary
  let hw := (fst encUnary tail).comp hp
  let hb := (snd encUnary tail).snd'.comp hp
  have hblock := bitsTakeWithInput (bitsDropWithInput hb (unary_mul' hw hi)) hw
  have hf : ComputableInPolyTime
      (fun p : ChunkInput × ℕ => read ((p.1.2.2.drop (p.1.1 * p.2)).take p.1.1))
      (encProd encChunkInput encUnary) enc :=
    hread.comp hblock
  exact mapWithInput (f := fun a i => read ((a.2.2.drop (a.1 * i)).take a.1))
    (range.comp (snd encUnary tail).fst') hf

/-- Decode a counted list of fixed-size little-endian integers. -/
theorem readFixedWords_polyTime :
    ComputableInPolyTime (fun a : ChunkInput => readFixedWords a.1 a.2.1 a.2.2) encChunkInput
      (encList encNat) :=
  readChunks_polyTime Main.natOfBits_polyTime

abbrev FieldSize := ℕ × ℕ
abbrev encFieldSize : FieldSize ↪ List Bool := encProd encNat encUnary

abbrev FieldResult := List (List ℕ) × List ℕ
abbrev encFieldResult : FieldResult ↪ List Bool := encProd (encList (encList encNat)) (encList encNat)

private abbrev FieldInput := ℕ × FieldSize × List Bool
private abbrev encFieldInput : FieldInput ↪ List Bool :=
  encProd encUnary (encProd encFieldSize encBits)

private theorem readField_polyTime :
    ComputableInPolyTime (fun a : FieldInput => readField a.1 a.2.1.2 a.2.1.1 a.2.2)
      encFieldInput encFieldResult := by
  let tail := encProd encFieldSize encBits
  have hrows := fst encUnary tail
  have ha := snd encUnary tail
  have hwidth := binary_clog_two.comp ha.fst'.fst'
  have hcols := ha.fst'.snd'
  have hbits := ha.snd'
  have hrowWidth := unary_mul' hwidth hcols
  have hf : ComputableInPolyTime
      (fun p : FieldInput × ℕ => readFixedWords (Nat.clog 2 p.1.2.1.1) p.1.2.1.2
        ((p.1.2.2.drop ((Nat.clog 2 p.1.2.1.1 * p.1.2.1.2) * p.2)).take
          (Nat.clog 2 p.1.2.1.1 * p.1.2.1.2)))
      (encProd encFieldInput encUnary) (encList encNat) := by
    let hin := fst encFieldInput encUnary
    let hi := snd encFieldInput encUnary
    let hw := hrowWidth.comp hin
    let hblock := bitsTakeWithInput (bitsDropWithInput (hbits.comp hin) (unary_mul' hw hi)) hw
    exact readFixedWords_polyTime.comp ((hwidth.comp hin).prod ((hcols.comp hin).prod hblock))
  have hA := mapWithInput (range.comp hrows)
    (f := fun a i => readFixedWords (Nat.clog 2 a.2.1.1) a.2.1.2
      ((a.2.2.drop ((Nat.clog 2 a.2.1.1 * a.2.1.2) * i)).take (Nat.clog 2 a.2.1.1 * a.2.1.2))) hf
  have hy : ComputableInPolyTime (fun a : FieldInput => readFixedWords
      (Nat.clog 2 a.2.1.1) a.1 (a.2.2.drop (Nat.clog 2 a.2.1.1 * a.2.1.2 * a.1)))
      encFieldInput (encList encNat) :=
    readFixedWords_polyTime.comp (hwidth.prod (hrows.prod
      (bitsDropWithInput hbits (unary_mul' hrowWidth hrows))))
  exact hA.prod hy

def fieldWidth (rows : ℕ) (f : FieldSize) : ℕ :=
  let width := Nat.clog 2 f.1
  width * f.2 * rows + width * rows

abbrev FieldListInput := ℕ × List FieldSize × List Bool
abbrev encFieldListInput : FieldListInput ↪ List Bool :=
  encProd encUnary (encProd (encList encFieldSize) encBits)

abbrev ParsedFields := List (List (List ℕ)) × List (List ℕ) × List Bool
abbrev encParsedFields : ParsedFields ↪ List Bool :=
  encProd (encList (encList (encList encNat))) (encProd (encList (encList encNat)) encBits)

def fieldAt (rows : ℕ) (fs : List FieldSize) (word : List Bool) (b : FieldSize × ℕ) :
    FieldResult :=
  readField rows b.1.2 b.1.1 (word.drop (((fs.take b.2).map (fieldWidth rows)).sum))

/-- The field parser given the number of rows and each field's modulus and column count. -/
def readIndexedFields (a : FieldListInput) : ParsedFields :=
  let rows := a.1
  let fs := a.2.1
  let word := a.2.2
  let fields := fs.zipIdx.map (fieldAt rows fs word)
  (fields.map Prod.fst, fields.map Prod.snd, word.drop ((fs.map (fieldWidth rows)).sum))

private theorem fieldWidth_polyTime :
    ComputableInPolyTime (fun a : ℕ × FieldSize => fieldWidth a.1 a.2)
      (encProd encUnary encFieldSize) encUnary := by
  have hrows := fst encUnary encFieldSize
  have hfield := snd encUnary encFieldSize
  have hw := binary_clog_two.comp hfield.fst'
  exact unary_add' (unary_mul' (unary_mul' hw hfield.snd') hrows) (unary_mul' hw hrows)

private theorem fieldTotal_polyTime {γ : Type} {ei : γ ↪ List Bool} {rows : γ → ℕ}
    {fs : γ → List FieldSize} (hrows : ComputableInPolyTime rows ei encUnary)
    (hfs : ComputableInPolyTime fs ei (encList encFieldSize)) :
    ComputableInPolyTime (fun a => ((fs a).map (fieldWidth (rows a))).sum) ei encUnary :=
  unary_sum.comp (mapWithInput (f := fun a f => fieldWidth (rows a) f) hfs
    (fieldWidth_polyTime.comp ((hrows.comp (fst ei encFieldSize)).prod (snd ei encFieldSize))))

/-- Decode all fields by summing serialized widths of the preceding fields. -/
theorem readIndexedFields_polyTime :
    ComputableInPolyTime readIndexedFields encFieldListInput encParsedFields := by
  let tail := encProd (encList encFieldSize) encBits
  let index := encProd encFieldSize encUnary
  let hrows := fst encUnary tail
  let hfs := (snd encUnary tail).fst'
  let hw := (snd encUnary tail).snd'
  have hparser : ComputableInPolyTime
      (fun a : FieldListInput × (FieldSize × ℕ) => fieldAt a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encProd encFieldListInput index) encFieldResult := by
    let hin := fst encFieldListInput index
    let hb := snd encFieldListInput index
    have hprefix := listTakeWithInput (hfs.comp hin) hb.snd'
    have hoffset := fieldTotal_polyTime (hrows.comp hin) hprefix
    have htail := bitsDropWithInput (hw.comp hin) hoffset
    exact readField_polyTime.comp ((hrows.comp hin).prod (hb.fst'.prod htail))
  have hfields := mapWithInput
    (f := fun (a : FieldListInput) b => fieldAt a.1 a.2.1 a.2.2 b)
    ((zipIdx encFieldSize).comp hfs) hparser
  have hA := (ComputableInPolyTime.map (fst (encList (encList encNat)) (encList encNat))).comp hfields
  have hy := (ComputableInPolyTime.map (snd (encList (encList encNat)) (encList encNat))).comp hfields
  have htail := bitsDropWithInput hw (fieldTotal_polyTime hrows hfs)
  exact hA.prod (hy.prod htail)

private theorem fieldAt_cons_succ (rows : ℕ) (f : FieldSize) (fs : List FieldSize)
    (word : List Bool) (b : FieldSize × ℕ) :
    fieldAt rows (f :: fs) word (b.1, b.2 + 1) =
      fieldAt rows fs (word.drop (fieldWidth rows f)) b := by
  simp only [fieldAt, List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_drop]

/-- The prefix-sum parser agrees with the recursive wire parser on every bit word. -/
theorem readIndexedFields_eq (rows : ℕ) (cols : ℕ → ℕ) (rs : List ℕ) (word : List Bool) :
    readIndexedFields (rows, rs.map (fun r => (r, cols r)), word) = readFields rows cols rs word := by
  induction rs generalizing word with
  | nil => rfl
  | cons r rs ih =>
    let fs := rs.map (fun r => (r, cols r))
    let f := (r, cols r)
    let tail := word.drop (fieldWidth rows f)
    have hfields : ((f :: fs).zipIdx.map (fieldAt rows (f :: fs) word)) =
        readField rows (cols r) r word :: (fs.zipIdx.map (fieldAt rows fs tail)) := by
      rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro b _
      exact fieldAt_cons_succ rows f fs word b
    unfold readIndexedFields readFields
    change (((f :: fs).zipIdx.map (fieldAt rows (f :: fs) word)).map Prod.fst,
      ((f :: fs).zipIdx.map (fieldAt rows (f :: fs) word)).map Prod.snd,
      word.drop (((f :: fs).map (fieldWidth rows)).sum)) = _
    rw [hfields]
    simp only [List.map_cons, List.sum_cons]
    rw [← List.drop_drop]
    have htail := ih tail
    -- The projections of the recursive call are precisely the fields parsed from its suffix.
    exact congrArg (fun p : ParsedFields =>
      ((readField rows (cols r) r word).1 :: p.1, (readField rows (cols r) r word).2 :: p.2.1, p.2.2))
      htail

end LevelledHE.Lib.FHEParserAlt

end
