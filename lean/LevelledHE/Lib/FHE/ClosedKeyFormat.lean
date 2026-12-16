module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Main.Width
import LevelledHE.Lib.Decoder.Arithmetic
import LevelledHE.Sanity.Levelled

/-! A total parser for the fixed-width public projection of the closed scheme. -/

@[expose] public section

namespace LevelledHE.Lib.FHE

def readChunks {α : Type} (read : List Bool → α) (width count : ℕ) (word : List Bool) : List α :=
  (List.range count).map fun i => read ((word.drop (width * i)).take width)

def readFixedWords (width count : ℕ) (word : List Bool) : List ℕ :=
  readChunks natOfBits width count word

private theorem readChunks_succ {α : Type} (read : List Bool → α)
    (width count : ℕ) (word : List Bool) :
    readChunks read width (count + 1) word =
      read (word.take width) :: readChunks read width count (word.drop width) := by
  rw [readChunks, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map, List.cons.injEq, true_and]
  unfold readChunks
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop, Nat.mul_succ]
  congr 3
  omega

private theorem readChunks_flatMap {α : Type} (read : List Bool → α) (write : α → List Bool)
    (width : ℕ) (xs : List α) (rem : List Bool)
    (h : ∀ a ∈ xs, (write a).length = width ∧ read (write a) = a) :
    readChunks read width xs.length (xs.flatMap write ++ rem) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hwidth, hread⟩ := h a (by simp)
    rw [List.length_cons, readChunks_succ, List.flatMap_cons, List.append_assoc,
      List.take_left' hwidth, List.drop_left' hwidth, hread, ih]
    exact fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem length_flatMap_writeBits (width : ℕ) (xs : List ℕ) :
    (xs.flatMap (writeBits width)).length = width * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp [Sanity.Levelled.length_writeBits, ih, Nat.mul_succ, Nat.add_comm]

private theorem length_flatMap_of_length {α β : Type} (f : α → List β)
    (xs : List α) (width : ℕ) (h : ∀ a ∈ xs, (f a).length = width) :
    (xs.flatMap f).length = width * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, h a (by simp),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Nat.mul_succ, Nat.add_comm]

private theorem flatMap_flatten {α β : Type} (f : α → List β) (xs : List (List α)) :
    xs.flatten.flatMap f = xs.flatMap (fun ys => ys.flatMap f) := by
  induction xs with
  | nil => rfl
  | cons ys xs ih => rw [List.flatten_cons, List.flatMap_append, List.flatMap_cons, ih]

private theorem readFixedWords_writeBits (width : ℕ) (xs : List ℕ) (rem : List Bool)
    (h : ∀ a ∈ xs, a < 2 ^ width) :
    readFixedWords width xs.length (xs.flatMap (writeBits width) ++ rem) = xs :=
  readChunks_flatMap _ _ _ _ _ fun a ha =>
    ⟨Sanity.Levelled.length_writeBits _ _, Sanity.Levelled.natOfBits_writeBits (h a ha)⟩

/-- The rows and the masked exponent for one field. -/
def readField (rows cols r : ℕ) (word : List Bool) : List (List ℕ) × List ℕ :=
  let width := Nat.clog 2 r
  let rowWidth := width * cols
  (readChunks (readFixedWords width cols) rowWidth rows word,
    readFixedWords width rows (word.drop (rowWidth * rows)))

private def fieldBits (r : ℕ) (A : List (List ℕ)) (y : List ℕ) : List Bool :=
  (A.flatten ++ y).flatMap (writeBits (Nat.clog 2 r))

private def MatrixShape (rows cols r : ℕ) (A : List (List ℕ)) : Prop :=
  A.length = rows ∧ ∀ row ∈ A, row.length = cols ∧ ∀ x ∈ row, x < r

private def VectorShape (rows r : ℕ) (y : List ℕ) : Prop :=
  y.length = rows ∧ ∀ x ∈ y, x < r

private theorem readField_fieldBits {rows cols r : ℕ} {A : List (List ℕ)} {y : List ℕ}
    (hA : MatrixShape rows cols r A) (hy : VectorShape rows r y) (rem : List Bool) :
    readField rows cols r (fieldBits r A y ++ rem) = (A, y) ∧
      (fieldBits r A y).length = Nat.clog 2 r * cols * rows + Nat.clog 2 r * rows := by
  let width := Nat.clog 2 r
  let encodeRow := fun row : List ℕ => row.flatMap (writeBits width)
  have hup : r ≤ 2 ^ width := Nat.le_pow_clog (by decide) r
  have hAenc : ∀ row ∈ A, (encodeRow row).length = width * cols ∧
      readFixedWords width cols (encodeRow row) = row := by
    intro row hrow
    obtain ⟨hlen, hlt⟩ := hA.2 row hrow
    refine ⟨by simp only [encodeRow, length_flatMap_writeBits, hlen], ?_⟩
    rw [← hlen]
    simpa [encodeRow] using readFixedWords_writeBits width row [] (fun x hx => (hlt x hx).trans_le hup)
  have hAlen : (A.flatMap encodeRow).length = width * cols * rows := by
    rw [length_flatMap_of_length _ _ _ (fun row hr => (hAenc row hr).1), hA.1]
  have hbits : fieldBits r A y = A.flatMap encodeRow ++ y.flatMap (writeBits width) := by
    simp [fieldBits, encodeRow, width, flatMap_flatten]
  constructor
  · rw [hbits, List.append_assoc]
    simp only [readField]
    change (readChunks (readFixedWords width cols) (width * cols) rows _,
      readFixedWords width rows (((A.flatMap encodeRow) ++ (y.flatMap (writeBits width) ++ rem)).drop
        (width * cols * rows))) = _
    have hmatrix := readChunks_flatMap _ _ _ _ (y.flatMap (writeBits width) ++ rem) hAenc
    rw [hA.1] at hmatrix
    have hvector := readFixedWords_writeBits width y rem (fun x hx => (hy.2 x hx).trans_le hup)
    rw [hy.1] at hvector
    rw [List.drop_left' hAlen, hmatrix, hvector]
  · rw [hbits, List.length_append, hAlen, length_flatMap_writeBits, hy.1]

/-- Read each field in increasing field order, returning the unused tail for the monomials. -/
def readFields (rows : ℕ) (cols : ℕ → ℕ) :
    List ℕ → List Bool → List (List (List ℕ)) × List (List ℕ) × List Bool
  | [], word => ([], [], word)
  | r :: rs, word =>
    let field := readField rows (cols r) r word
    let width := Nat.clog 2 r
    let tail := readFields rows cols rs (word.drop (width * cols r * rows + width * rows))
    (field.1 :: tail.1, field.2 :: tail.2.1, tail.2.2)

private theorem readFields_fieldBits {rows : ℕ} {cols : ℕ → ℕ}
    {rs : List ℕ} {As : List (List (List ℕ))} {ys : List (List ℕ)}
    (hA : List.Forall₂ (fun A r => MatrixShape rows (cols r) r A) As rs)
    (hy : List.Forall₂ (fun y r => VectorShape rows r y) ys rs) (rem : List Bool) :
    readFields rows cols rs (((rs.zip (As.zip ys)).flatMap fun (r, A, y) => fieldBits r A y) ++ rem) =
      (As, ys, rem) := by
  induction hA generalizing ys with
  | nil =>
    cases hy
    rfl
  | cons hA hAs ih =>
    cases hy with
    | cons hy hys =>
      simp only [List.zip_cons_cons, List.flatMap_cons, List.append_assoc, readFields]
      rw [(readField_fieldBits hA hy _).1, List.drop_left' (readField_fieldBits hA hy []).2, ih hys]

/-- Decode the self-transition. The omitted target modulus is the source modulus. -/
noncomputable def readClosedTransition (π : TransitionParams) (word : List Bool) : TransitionData :=
  let width := 4 * π.t
  let N := natOfBits (word.take width)
  let fields := readFields width π.d (rList π) (word.drop width)
  ⟨N, N, fields.1, fields.2.1, readFixedWords width (numMonomials π) fields.2.2⟩

theorem readClosedTransition_enc {π : TransitionParams} {d : TransitionData}
    (ht : 1 ≤ π.t) (hd : d.WellFormed π) (hclosed : d.N' = d.N) :
    readClosedTransition π (encClosedTransitionData π d) = d := by
  let width := 4 * π.t
  let fields := (rList π).zip (d.A.zip d.y) |>.flatMap fun (r, A, y) => fieldBits r A y
  let mons := d.monomials.flatMap (writeBits width)
  have hsq := Lib.Decoder.modulus_sq_lt_two_pow ht hd.2.1
  have hsrc : d.N < 2 ^ width := by
    have hN := Lib.Decoder.modulus_ge_two hd.1
    have h : d.N ≤ d.N' ^ 2 := by rw [hclosed]; nlinarith
    exact h.trans_lt hsq
  have hmons : ∀ a ∈ d.monomials, a < 2 ^ width := fun a ha => (hd.2.2.2.2.2 a ha).trans hsq
  have hparse := readFields_fieldBits hd.2.2.1 hd.2.2.2.1 mons
  change readClosedTransition π (writeBits width d.N ++ fields ++ mons) = d
  rw [List.append_assoc]
  unfold readClosedTransition
  change TransitionData.mk (natOfBits ((writeBits width d.N ++ (fields ++ mons)).take width))
    (natOfBits ((writeBits width d.N ++ (fields ++ mons)).take width))
    (readFields width π.d (rList π) ((writeBits width d.N ++ (fields ++ mons)).drop width)).1
    (readFields width π.d (rList π) ((writeBits width d.N ++ (fields ++ mons)).drop width)).2.1
    (readFixedWords width (numMonomials π)
      (readFields width π.d (rList π) ((writeBits width d.N ++ (fields ++ mons)).drop width)).2.2) = d
  rw [List.take_left' (Sanity.Levelled.length_writeBits _ _),
    List.drop_left' (Sanity.Levelled.length_writeBits _ _),
    Sanity.Levelled.natOfBits_writeBits hsrc]
  rw [show readFields width π.d (rList π) (fields ++ mons) = (d.A, d.y, mons) from hparse]
  have h : readFixedWords width (numMonomials π) mons = d.monomials := by
    have hlen : d.monomials.length = numMonomials π :=
      hd.2.2.2.2.1.trans (by rw [monomialSets, dictionaryList, Finset.length_sort, numMonomials])
    rw [← hlen]
    simpa [mons] using readFixedWords_writeBits width d.monomials [] hmons
  change TransitionData.mk d.N d.N d.A d.y (readFixedWords width (numMonomials π) mons) = d
  rw [h]
  cases d
  simp only at hclosed
  cases hclosed
  rfl

end LevelledHE.Lib.FHE

end
