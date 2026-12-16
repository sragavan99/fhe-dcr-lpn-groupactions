module

public import LevelledHE.Lib.GRead.MultilinearSupport
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-! # Sparse gate arithmetic on framed association lists -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A sparse square-free polynomial, stored as mask and coefficient pairs. -/
abbrev Sparse (R : Type) := List (ℕ × R)

/-- Binary masks with the given coefficient encoding. -/
abbrev encSparse {R : Type} (encode : R ↪ List Bool) : Sparse R ↪ List Bool :=
  encList (encProd encNat encode)

/-- Coefficient access in an encoded sparse polynomial. -/
def sparseGet {R : Type} [Zero R] (p : Sparse R) (mask : ℕ) : R :=
  (p.lookup mask).getD 0

private theorem lookup_eq {R : Type} (p : MultilinearPolynomial R) (mask : ℕ) :
    p.toList.lookup mask = p[mask]? := by
  cases h : p.toList.lookup mask with
  | none =>
    cases hval : p[mask]? with
    | none => rfl
    | some a =>
      have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr hval
      have hne := List.lookup_eq_none_iff.mp h (mask, a) hm
      simp at hne
  | some a =>
    obtain ⟨pre, suf, he, _⟩ := List.lookup_eq_some_iff.mp h
    symm
    apply TreeMap.mem_toList_iff_getElem?_eq_some.mp
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self

theorem sparseGet_toList {R : Type} [Zero R] (p : MultilinearPolynomial R) (mask : ℕ) :
    sparseGet p.toList mask = p.getD mask 0 := by
  rw [sparseGet, lookup_eq, TreeMap.getD_eq_getD_getElem?]

theorem polyTime_sparseGet {R : Type} [Zero R] (enc : R ↪ List Bool) :
    ComputableInPolyTime (fun x : Sparse R × ℕ => sparseGet x.1 x.2)
      (encProd (encSparse enc) encNat) enc := by
  exact optionGetDWithInput (listLookup_with (fst (encSparse enc) encNat)
    (snd (encSparse enc) encNat)) (const 0)

private theorem ordered_toList {R : Type} (p : MultilinearPolynomial R) :
    p.toList.Pairwise (fun x y => x.1 ≤ y.1) := by
  exact p.ordered_keys_toList.imp (fun h => (_root_.compare_lt_iff_lt.mp h).le)

private theorem erase_toList {R : Type} (p : MultilinearPolynomial R) (mask : ℕ) :
    (p.erase mask).toList = p.toList.filter (fun entry => !(mask == entry.1)) := by
  let q := p.filter (fun k _ => !(mask == k))
  have he : (p.erase mask).Equiv q := by
    apply TreeMap.Equiv.of_forall_constGet?_eq
    intro k
    dsimp only [q]
    simp only [TreeMap.getElem?_filter', TreeMap.getElem?_erase, _root_.compare_eq_iff_eq]
    by_cases h : mask = k
    · simp [h]
    · simp [h, Option.filter]
      cases p[k]? <;> simp
  rw [he.toList_eq, TreeMap.toList_filter]

/-- Replace or erase a coefficient and keep entries sorted by increasing mask. -/
def sparsePut {R : Type} [Zero R] [DecidableEq R]
    (p : Sparse R) (mask : ℕ) (a : R) : Sparse R :=
  let rest := p.filter (fun entry => !(mask == entry.1))
  if a = 0 then rest else rest.orderedInsert (fun x y => x.1 ≤ y.1) (mask, a)

private theorem sparsePut_toList {R : Type} [Zero R] [DecidableEq R]
    (p : MultilinearPolynomial R) (mask : ℕ) (a : R) :
    sparsePut p.toList mask a =
      (if a = 0 then p.erase mask else p.insert mask a).toList := by
  by_cases ha : a = 0
  · simp only [sparsePut, ha, ite_true, erase_toList]
  simp only [sparsePut, ha, ite_false]
  let r : (ℕ × R) → (ℕ × R) → Prop := fun x y => x.1 ≤ y.1
  let s := p.toList.filter (fun entry => !(mask == entry.1))
  let out := s.orderedInsert r (mask, a)
  have hp : out.Perm (p.insert mask a).toList :=
    (List.perm_orderedInsert r (mask, a) s).trans TreeMap.toList_insert_perm.symm
  have hs : s.Pairwise r := (ordered_toList p).filter _
  let _ : Std.Total r := ⟨fun a b => le_total a.1 b.1⟩
  let _ : IsTrans _ r := ⟨fun _ _ _ hab hbc => _root_.le_trans hab hbc⟩
  have hout : out.Pairwise r := List.Pairwise.orderedInsert (r := r) (mask, a) s hs
  have hs' : (p.insert mask a).toList.Pairwise r := ordered_toList _
  apply List.Perm.eq_of_pairwise (le := r) ?_ hout hs' hp
  intro x y hx hy hxy hyx
  have hx' := TreeMap.mem_toList_iff_getElem?_eq_some.mp (hp.mem_iff.mp hx)
  have hy' := TreeMap.mem_toList_iff_getElem?_eq_some.mp hy
  have hk : x.1 = y.1 := _root_.le_antisymm hxy hyx
  rw [hk, hy'] at hx'
  exact Prod.ext hk (Option.some.inj hx'.symm)

/-- Accumulate a term with the same coefficient reduction as the tree-map operation. -/
def sparseAddTerm {R : Type} [Zero R] [Add R] [DecidableEq R]
    (reduce : R → R) (p : Sparse R) (mask : ℕ) (a : R) : Sparse R :=
  sparsePut p mask (reduce (sparseGet p mask + a))

theorem sparseAddTerm_toList {R : Type} [Zero R] [Add R] [DecidableEq R]
    (reduce : R → R) (p : MultilinearPolynomial R) (mask : ℕ) (a : R) :
    sparseAddTerm reduce p.toList mask a = (p.addTerm reduce mask a).toList := by
  rw [sparseAddTerm, sparseGet_toList, sparsePut_toList, MultilinearPolynomial.addTerm]

theorem polyTime_sparsePut {R : Type} [Zero R] [DecidableEq R] (enc : R ↪ List Bool)
    (hzero : ComputableInPolyTime (fun a : R => decide (a = 0)) enc encBool) :
    ComputableInPolyTime (fun x : Sparse R × ℕ × R => sparsePut x.1 x.2.1 x.2.2)
      (encProd (encSparse enc) (encProd encNat enc)) (encSparse enc) := by
  let e := encProd (encSparse enc) (encProd encNat enc)
  let pair := encProd encNat enc
  have hmask := (snd (encSparse enc) pair).fst'
  have hnew := snd (encSparse enc) pair
  have hrest := filterWithInput (test := fun (x : Sparse R × ℕ × R) a => !(x.2.1 == a.1))
    (fst (encSparse enc) pair) (bool_not.comp (beq
      (hmask.comp (fst e pair)) ((snd e pair).fst')))
  have hcmp : ComputableInPolyTime
      (fun x : ((Sparse R × ℕ × R) × (ℕ × R)) × (ℕ × R) =>
        decide (x.1.2.1 ≤ x.2.1)) (encCapturedComparison e pair) encBool :=
    binary_le' ((fst (encProd e pair) pair).snd'.fst') (snd (encProd e pair) pair).fst'
  exact ((hzero.comp hnew.snd').ite' hrest (orderedInsertWithInput (r := fun _ (a b : ℕ × R) => a.1 ≤ b.1) hrest hnew hcmp)).of_enc_eq
    (fun x => by simp only [sparsePut, Function.comp_apply, decide_eq_true_eq])

theorem polyTime_sparseAddTerm {R : Type} [Zero R] [Add R] [DecidableEq R]
    {P : Type} (enc : R ↪ List Bool) (encP : P ↪ List Bool) (reduce : P → R → R)
    (hzero : ComputableInPolyTime (fun a : R => decide (a = 0)) enc encBool)
    (hadd : ComputableInPolyTime (fun a : R × R => a.1 + a.2) (encProd enc enc) enc)
    (hreduce : ComputableInPolyTime (fun a : P × R => reduce a.1 a.2) (encProd encP enc) enc) :
    ComputableInPolyTime (fun x : (P × Sparse R) × (ℕ × R) =>
      sparseAddTerm (reduce x.1.1) x.1.2 x.2.1 x.2.2)
      (encProd (encProd encP (encSparse enc)) (encProd encNat enc)) (encSparse enc) := by
  have hl := fst (encProd encP (encSparse enc)) (encProd encNat enc)
  have hr := snd (encProd encP (encSparse enc)) (encProd encNat enc)
  have hget := (polyTime_sparseGet enc).comp (hl.snd'.prod hr.fst')
  have h := hreduce.comp (hl.fst'.prod (hadd.comp (hget.prod hr.snd')))
  exact (polyTime_sparsePut enc hzero).comp (hl.snd'.prod (hr.fst'.prod h))

/-- Skip a fold update if its framed state would exceed the given storage bound. -/
def capUpdate {S : Type} (encode : S ↪ List Bool) (cap : ℕ) (previous next : S) : S :=
  if (encode next).length ≤ cap then next else previous

/-- A bounded fold uses a uniform update and a unary storage cap. -/
theorem polyTime_cappedFold {X P A S : Type} {encX : X ↪ List Bool}
    {encP : P ↪ List Bool} {encA : A ↪ List Bool} {encS : S ↪ List Bool}
    {par : X → P} {cap : X → ℕ} {items : X → List A} {init : X → S}
    {step : P → S → A → S}
    (hp : ComputableInPolyTime par encX encP)
    (hc : ComputableInPolyTime cap encX encUnary)
    (hl : ComputableInPolyTime items encX (encList encA))
    (hi : ComputableInPolyTime init encX encS)
    (hs : ComputableInPolyTime (fun p : (P × S) × A => step p.1.1 p.1.2 p.2)
      (encProd (encProd encP encS) encA) encS) :
    ComputableInPolyTime (fun x => (items x).foldl
      (fun state a => capUpdate encS (cap x) state (step (par x) state a)) (init x)) encX encS := by
  let ep := encProd encP encUnary
  let es := encProd (encProd ep encS) encA
  have hf := fst (encProd ep encS) encA
  have ht := hs.comp ((hf.fst'.fst'.prod hf.snd').prod (snd (encProd ep encS) encA))
  have hcap := hf.fst'.snd'
  have hstep : ComputableInPolyTime (fun p : ((P × ℕ) × S) × A =>
      capUpdate encS p.1.1.2 p.1.2 (step p.1.1.1 p.1.2 p.2)) es encS := by
    exact ((unary_le' ((encoding_length encS).comp ht) hcap).ite' ht hf.snd').of_enc_eq
      (fun x => by simp only [capUpdate, Function.comp_apply, decide_eq_true_eq])
  refine foldlWith_of_bounded_growth (par := fun x => (par x, cap x))
    (step := fun p state a => capUpdate encS p.2 state (step p.1 state a)) (hp.prod hc)
    hl hi hstep (growth := cap) ?_ ?_
  · simpa only [encUnary_apply, List.length_replicate] using hc.polyBounded_length
  · intro x state a _
    unfold capUpdate
    split <;> omega

/-- The cap cannot change the result when all states in the uncapped computation fit. -/
theorem cappedFold_eq {A S : Type} (encode : S ↪ List Bool)
    (cap : ℕ) (items : List A) (init : S) (step : S → A → S)
    (h : ∀ i, i ≤ items.length → (encode ((items.take i).foldl step init)).length ≤ cap) :
    items.foldl (fun state a => capUpdate encode cap state (step state a)) init =
      items.foldl step init := by
  induction items generalizing init with
  | nil => rfl
  | cons a items ih =>
    have hstep := h 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil] at hstep
    simp only [List.foldl_cons, capUpdate, ite_eq_left hstep]
    exact ih _ (fun i hi => by simpa using h (i + 1) (by simpa using hi))

end LevelledHE.Lib.GInfraAlt
end
