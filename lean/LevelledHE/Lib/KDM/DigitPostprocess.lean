module

public import LevelledHE.Lib.KDM.Digits
public import LevelledHE.Lib.FHEParserAlt.ClosedParserFields
public import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.EfficiencyAlt.P1ParamRounding
import LevelledHE.Sanity.Levelled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

private abbrev DigitRows := ℕ × ℕ × List ℕ

private abbrev encDigitRows : DigitRows ↪ List Bool :=
  encProd encNat (encProd encUnary (encList encNat))

private def digitTerm (rows : DigitRows) (j i : ℕ) : ℕ :=
  if i / rows.2.1 = j then powMod (rows.1 ^ 2) (rows.2.2.getD i 1) (2 ^ (i % rows.2.1)) else 1

private def digitValue (rows : DigitRows) (j : ℕ) : ℕ :=
  ((List.range rows.2.2.length).map (digitTerm rows j)).prod % (rows.1 ^ 2)

private theorem digitTerm_polyTime :
    ComputableInPolyTime (fun a : (DigitRows × ℕ) × ℕ => digitTerm a.1.1 a.1.2 a.2)
      (encProd (encProd encDigitRows encUnary) encUnary) encNat := by
  let h := id' (encIn := encProd (encProd encDigitRows encUnary) encUnary)
  have hrows := h.fst'.fst'
  have hw := hrows.snd'.fst'
  have hN := hrows.fst'
  have hm := binary_mul' hN hN
  have hx := listGetDWithInput hrows.snd'.snd' h.snd' 1
  have he := binary_pow' (const 2) (unary_mod' h.snd' hw)
  have hp := computableInPolyTime_powMod hm hx he
  have hb := unary_beq (unary_div' h.snd' hw) h.fst'.snd'
  simpa only [digitTerm, Function.comp_def, pow_two, beq_iff_eq] using hb.ite' hp (const 1)

private theorem digitValue_polyTime :
    ComputableInPolyTime (fun a : DigitRows × ℕ => digitValue a.1 a.2)
      (encProd encDigitRows encUnary) encNat := by
  let h := id' (encIn := encProd encDigitRows encUnary)
  have hN := h.fst'.fst'
  have hlen := (length encNat).comp h.fst'.snd'.snd'
  have hvals := mapWithInput (f := fun (a : DigitRows × ℕ) i => digitTerm a.1 a.2 i)
    (range.comp hlen) digitTerm_polyTime
  simpa only [digitValue, Function.comp_def, pow_two] using
    binary_mod' (binary_prod.comp hvals) (binary_mul' hN hN)

/-- The factor size and digit width are supplied in unary. -/
abbrev DigitParameters := ℕ × ℕ

abbrev encDigitParameters : DigitParameters ↪ List Bool := encProd encUnary encUnary

private abbrev DigitInput := DigitParameters × List Bool

private abbrev encDigitInput : DigitInput ↪ List Bool := encProd encDigitParameters encBits

private def readDigitRows (a : DigitInput) : DigitRows :=
  let n := 4 * a.1.1
  (natOfBits (a.2.take n), a.1.2, FHE.readFixedWords n n (a.2.drop n))

/-- Group the ciphertext blocks by digit, retaining the original modulus and challenge blocks. -/
@[no_expose] def digitPostprocess (a : DigitParameters × List Bool) : List Bool :=
  if a.1.1 = 0 then [] else
    let n := 4 * a.1.1
    let rows := readDigitRows a
    a.2.take n ++
      (List.range (n ⌈/⌉ a.1.2)).flatMap (fun j => writeBits n (digitValue rows j)) ++
      a.2.drop (n * (n + 1))

/-- A zero factor size gives the empty output used when setup tests fail. -/
theorem digitPostprocess_zero (width : ℕ) (word : List Bool) :
    digitPostprocess ((0, width), word) = [] := by
  simp [digitPostprocess]

private theorem readDigitRows_polyTime :
    ComputableInPolyTime readDigitRows encDigitInput encDigitRows := by
  let h := id' (encIn := encDigitInput)
  have hn := unary_mul' (const 4) h.fst'.fst'
  have hw := h.fst'.snd'
  have hN := Main.natOfBits_polyTime.comp (bitsTakeWithInput h.snd' hn)
  have hcs := FHEParserAlt.readFixedWords_polyTime.comp
    (hn.prod (hn.prod (bitsDropWithInput h.snd' hn)))
  exact hN.prod (hw.prod hcs)

/-- The postprocessor is polynomial time on all encoded inputs. -/
theorem digitPostprocess_polyTime :
    ComputableInPolyTime digitPostprocess (encProd encDigitParameters encBits) encBits := by
  let h := id' (encIn := encDigitInput)
  have hn := unary_mul' (const 4) h.fst'.fst'
  have hwidth := h.fst'.snd'
  have hpre := bitsTakeWithInput h.snd' hn
  have hrest := bitsDropWithInput h.snd' (unary_mul' hn (unary_add' hn (const 1)))
  have hcount := EfficiencyAlt.p1_unary_ceilDiv.comp (hn.prod hwidth)
  let hi := id' (encIn := encProd encDigitInput encUnary)
  have hj := digitValue_polyTime.comp ((readDigitRows_polyTime.comp hi.fst').prod hi.snd')
  have hout := flatMapToBitsWithInput (f := fun (a : DigitInput) j =>
    writeBits (4 * a.1.1) (digitValue (readDigitRows a) j)) (range.comp hcount)
      (Main.writeBits_polyTime (hn.comp hi.fst') hj)
  have hz := unary_beq h.fst'.fst' (const 0)
  unfold digitPostprocess
  simpa only [Function.comp_def, beq_iff_eq] using
    hz.ite' (const []) (bitsAppend (bitsAppend hpre hout) hrest)

private theorem readChunks_succ {α : Type} (read : List Bool → α)
    (width count : ℕ) (word : List Bool) :
    FHE.readChunks read width (count + 1) word =
      read (word.take width) :: FHE.readChunks read width count (word.drop width) := by
  rw [FHE.readChunks, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map, List.cons.injEq, true_and]
  unfold FHE.readChunks
  apply List.map_congr_left
  intro i _
  simp [Function.comp_apply, List.drop_drop, Nat.mul_succ, Nat.add_comm]

private theorem readFixedWords_writeBits (n : ℕ) (xs : List ℕ) (tail : List Bool)
    (h : ∀ x ∈ xs, x < 2 ^ n) :
    FHE.readFixedWords n xs.length (xs.flatMap (writeBits n) ++ tail) = xs := by
  unfold FHE.readFixedWords
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn := Sanity.Levelled.length_writeBits n x
    rw [List.length_cons, readChunks_succ, List.flatMap_cons, List.append_assoc,
      List.take_left' hn, List.drop_left' hn,
      Sanity.Levelled.natOfBits_writeBits (h x (by simp)),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem length_flatMap_writeBits (n : ℕ) (xs : List ℕ) :
    (xs.flatMap (writeBits n)).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [Sanity.Levelled.length_writeBits, ih, Nat.mul_succ, Nat.add_comm]

private theorem digitValue_ofFn {N width n : ℕ} [NeZero (N ^ 2)] (j : ℕ)
    (v : Fin n → ZMod (N ^ 2)) :
    digitValue (N, width, List.ofFn (fun i => (v i).val)) j =
      (exbDigitProduct width j v).val := by
  rw [digitValue, ← ZMod.val_natCast, Nat.cast_list_prod, List.map_map, List.length_ofFn,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range, exbDigitProduct, Finset.prod_filter]
  apply congrArg ZMod.val
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, digitTerm]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  split_ifs
  · rw [natCast_powMod (NeZero.ne _), ZMod.natCast_zmod_val]
  · simp

private theorem digitWords_eq {N width n : ℕ} [NeZero (N ^ 2)] (v : Fin n → ZMod (N ^ 2)) :
    (List.range (n ⌈/⌉ width)).flatMap
        (fun j => writeBits n (digitValue (N, width, List.ofFn (fun i => (v i).val)) j)) =
      (List.ofFn fun j : Fin (n ⌈/⌉ width) => (exbDigitProduct width j v).val).flatMap
        (writeBits n) := by
  let rows := (N, width, List.ofFn fun i => (v i).val)
  have hmap : (List.range (n ⌈/⌉ width)).map (digitValue rows) =
      List.ofFn (fun j : Fin (n ⌈/⌉ width) => (exbDigitProduct width j v).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact digitValue_ofFn i v
  rw [← hmap, List.flatMap_map]

/-- On a valid encoding the regrouping multiplies the ciphertexts in each digit and
preserves the challenge word. -/
theorem digitPostprocess_encode {t width N : ℕ} [NeZero (N ^ 2)] (ht : 0 < t)
    (hN : N < 2 ^ (4 * t)) (hN₂ : N ^ 2 < 2 ^ (4 * t))
    (v : Fin (4 * t) → ZMod (N ^ 2)) (challenge : ℕ) :
    digitPostprocess ((t, width), encExponentCiphertextView t ⟨N, fun i => (v i).val, challenge⟩) =
      encExponentCiphertextView t
        ⟨N, fun j : Fin (4 * t ⌈/⌉ width) => (exbDigitProduct width j v).val, challenge⟩ := by
  let n := 4 * t
  let xs := List.ofFn (fun i => (v i).val)
  let middle := xs.flatMap (writeBits n)
  let first := writeBits n N
  let last := writeBits n challenge
  have hfirst : first.length = n := Sanity.Levelled.length_writeBits _ _
  have hmiddle : middle.length = n * n := by
    simp only [middle, length_flatMap_writeBits, xs, List.length_ofFn, n]
  have hread : FHE.readFixedWords n n (middle ++ last) = xs := by
    have h := readFixedWords_writeBits n xs last (fun x hx => ?_)
    · have hx : xs.length = n := List.length_ofFn
      rwa [hx] at h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (ZMod.val_lt (v i)).trans hN₂
  have hpre : ((first ++ middle) ++ last).take n = first := by
    rw [List.append_assoc, List.take_left' hfirst]
  have hdrop : ((first ++ middle) ++ last).drop n = middle ++ last := by
    rw [List.append_assoc, List.drop_left' hfirst]
  have htail : ((first ++ middle) ++ last).drop (n * (n + 1)) = last := by
    apply List.drop_left'
    rw [List.length_append, hfirst, hmiddle, Nat.mul_succ, Nat.add_comm]
  have hrows : readDigitRows ((t, width), (first ++ middle) ++ last) = (N, width, xs) := by
    unfold readDigitRows
    change (natOfBits (((first ++ middle) ++ last).take n), width,
      FHE.readFixedWords n n (((first ++ middle) ++ last).drop n)) = (N, width, xs)
    rw [hpre, hdrop, hread, Sanity.Levelled.natOfBits_writeBits hN]
  unfold digitPostprocess
  rw [ite_eq_right (Nat.ne_of_gt ht)]
  change ((first ++ middle) ++ last).take n ++
      (List.range (n ⌈/⌉ width)).flatMap (fun j => writeBits n
        (digitValue (readDigitRows ((t, width), (first ++ middle) ++ last)) j)) ++
      ((first ++ middle) ++ last).drop (n * (n + 1)) = _
  rw [hpre, hrows, htail, digitWords_eq]
  rfl

end LevelledHE.Lib.KDM

end
