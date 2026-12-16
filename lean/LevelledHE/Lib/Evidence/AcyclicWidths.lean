module

public import LevelledHE.Lib.Evidence.AcyclicHybrids
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Efficiency.FieldBounds
import LevelledHE.Lib.Efficiency.CoinPreparation
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Probability Security

/-- The largest length needed for one field block at these parameters. -/
def acyclicRowWidthBound (P : SchemeParams) : ℕ :=
  4 * P.t * (4 * (P.nstar + P.Rlist.length) + 1 + 1) * P.t

/-- One width bound for the concatenation of the field blocks, also used for its substrings. -/
noncomputable def acyclicFieldsWidthBound (S : LevelledSetup) (lam : ℕ) : ℕ :=
  (rList (S.tp lam)).length * acyclicRowWidthBound (S.prm lam)

theorem acyclicFieldsWidthBound_poly (S : LevelledSetup) :
    PolynomiallyBounded (acyclicFieldsWidthBound S) := by
  let c := PolynomiallyBounded.const
  have ht := Efficiency.polynomiallyBounded_t S
  have hR := Efficiency.polynomiallyBounded_Rlist_length S
  have hd := (((c 4).mul ((Efficiency.polynomiallyBounded_nstar S).add hR)).add (c 1)).add (c 1)
  have hb := hR.mul ((((c 4).mul ht).mul hd).mul ht)
  refine hb.mono_of_le fun n => ?_
  rw [acyclicFieldsWidthBound, Efficiency.rList_tp_eq, acyclicRowWidthBound]

/-- A bit word with a fixed upper bound on its length, for the auxiliary support in hardwiring. -/
abbrev BoundedWord (bound : ℕ) := {word : List Bool // word.length ≤ bound}

noncomputable instance (bound : ℕ) : Fintype (BoundedWord bound) := by
  let encode (w : BoundedWord bound) : Fin (bound + 1) × (Fin bound → Bool) :=
    (⟨w.val.length, Nat.lt_succ_of_le w.property⟩, fun i => w.val.getD i false)
  have hf : Function.Injective encode := by
    intro u v he
    apply Subtype.ext
    apply List.ext_getElem
    · exact congrArg (fun p => p.1.val) he
    · intro i hi hu
      let j : Fin bound := ⟨i, hi.trans_le u.property⟩
      have h := congrArg (fun p => p.2 j) he
      simpa only [encode, j, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hu] using h
  letI : Finite (BoundedWord bound) := Finite.of_injective encode hf
  exact Fintype.ofFinite _

/-- Truncate to a length-bounded word; on the supported auxiliary data this retains every bit. -/
def toBoundedWord (bound : ℕ) (word : List Bool) : BoundedWord bound :=
  ⟨word.take bound, List.length_take_le _ _⟩

theorem toBoundedWord_val_of_le {bound : ℕ} {word : List Bool} (h : word.length ≤ bound) :
    (toBoundedWord bound word).val = word :=
  List.take_of_length_le h

private theorem fieldWord_length_of_field (r k d : ℕ)
    (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r) :
    (acyclicFieldWord r (maskOutputOfField r k d (A, y))).length =
      k * (d + 1) * Nat.clog 2 r := by
  have hA : (List.ofFn (fun i : Fin k => List.ofFn fun j : Fin d => (A i j).val)).flatten.length =
      k * d := by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
      List.ofFn_const, List.sum_replicate, nsmul_eq_mul]
    rfl
  simp only [acyclicFieldWord, maskOutputOfField, List.length_flatMap, List.map_append,
    List.sum_append, Sanity.Levelled.length_writeBits, List.map_const',
    List.sum_replicate, nsmul_eq_mul, List.length_ofFn, hA,
    Nat.mul_add, Nat.mul_one, Nat.add_mul]
  rfl

private theorem fieldWord_length_le_of_mem (hs : Statements.lem_samplers)
    (S : LevelledSetup) (lam r : ℕ) (ht : S.Tests lam) (hr : r ∈ rList (S.tp lam))
    (x : ℕ → Bool) (kept : Bool) {row : MaskOutput}
    (hrow : row ∈ (drawAcyclicRow (S.prm lam) r x kept).exactEval.support) :
    (acyclicFieldWord r row).length ≤ acyclicRowWidthBound (S.prm lam) := by
  let P := S.prm lam
  have hr' := (mem_parameter_Rlist_iff S lam r).mp hr
  let : NeZero r := ⟨(prime_of_mem_transition_rList S lam r hr).ne_zero⟩
  have hrle : Nat.clog 2 r ≤ P.t := Nat.clog_le_of_le_pow
    ((hs.2.2.2.1 S.alpha S.theta S.delta' lam ht.t_ge r hr').le)
  rw [drawAcyclicRow, exactEval_drawHybridMask_public hs S lam r ht hr x kept,
    maskOutputLaw, PMF.mem_support_bind_iff] at hrow
  obtain ⟨A, _, hA⟩ := hrow
  have hex : ∃ y : Fin (4 * P.t) → ZMod r, row = maskOutputOfField r (4 * P.t) (P.d r) (A, y) := by
    cases kept <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hA
    · obtain ⟨y, _, rfl⟩ := hA
      exact ⟨y, rfl⟩
    · obtain ⟨f, _, rfl⟩ := hA
      exact ⟨_, rfl⟩
  obtain ⟨y, rfl⟩ := hex
  rw [fieldWord_length_of_field, acyclicRowWidthBound]
  gcongr
  exact Efficiency.d_le P r

/-- A sublist of the field sequence uses at most one block bound per requested field. -/
theorem acyclicFieldsWord_length_le_of_mem (hs : Statements.lem_samplers)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam)
    (x : ℕ → Bool) (rs : List ℕ) (h : ℕ) (hr : ∀ r ∈ rs, r ∈ rList (S.tp lam))
    {rows : List MaskOutput} (hrows : rows ∈ (drawAcyclicRows (S.prm lam) x rs h).exactEval.support) :
    (acyclicFieldsWord rs rows).length ≤ rs.length * acyclicRowWidthBound (S.prm lam) := by
  induction rs generalizing h rows with
  | nil =>
    simp only [acyclicFieldsWord, List.zip_nil_left, List.flatMap_nil, List.length_nil, zero_mul, le_refl]
  | cons r rs ih =>
    simp only [drawAcyclicRows, exactEval_bind, exactEval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hrows
    obtain ⟨row, hrow, tail, htail, rfl⟩ := hrows
    have hl := fieldWord_length_le_of_mem hs S lam r ht (hr r List.mem_cons_self) x _ hrow
    have hr' := ih (h - 1) (fun r' hr' => hr _ (List.mem_cons_of_mem r hr')) htail
    rw [acyclicFieldsWord, List.zip_cons_cons, List.flatMap_cons, List.length_append,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (add_le_add hl hr').trans_eq (Nat.add_comm _ _)

end LevelledHE.Lib.Evidence

end
