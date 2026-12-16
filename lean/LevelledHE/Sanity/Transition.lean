module

public import LevelledHE.Defs.Transition
public import LevelledHE.Sanity.Paillier
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.IntervalCases
public import Mathlib.FieldTheory.Finite.Basic
import LevelledHE.Lib.Paillier.Algebra
import LevelledHE.Sanity.Moduli

/-!
# Sanity checks for `Defs/Transition.lean`

Paper: section "Reading a masked exponent by a low-degree polynomial" (`sec:transition`).

Small instance `π₂`: `t = 1` (so `4t = 4` key bits), CRT primes `𝒫 = {11, 13}` (`Q = 143`), small
primes `ℛ = {3, 5}` with `d_3 = 1`, `d_5 = 2`, so `V = 1·2 + 2·4 = 10` indicator variables. The
mask is `𝐟_3 = (2)`, `𝐟_5 = (0, 4)`. These parameters are not admissible (`t ≥ 64` is far out of
reach of a computation); the definitions make sense for every choice, and the last section shows
that admissible parameters exist, among them one (`π128`) at which `E_0 ≤ 1/32` (`Sanity/Gates.lean`).

Möbius inversion (`boolEval_multilinearOf_eq`) is proved in general, and with it one decryption
polynomial's `β_P` is evaluated end to end at a small instance with CRT primes (`π₃`, `T = 14`): at
the true point it is the table entry `tab_P(S_P)` at the checksum `S_P`. At the same instance the
subtracted inverse `[Q^{-1}]_{N²}` of `decPoly` is `257` (`Q = 143`, `N = 35`), not the inverse `12`
modulo `N`; and for `c = 1` the whole decryption polynomial, with both CRT primes, is evaluated at
every Boolean point: `Φ_1 = tab_11(0) + tab_13(0) - 257 = 446 + 1037 - 257 = 1226 = 1 + 35²`, with
the CRT carry `k = 1` (`13 · 6 + 11 · 6 = 144 = 1 + 143`) and a nonzero winding.

The checksum is checked at `P = 11` and at `P = 2` (where `𝔽_P^*` is trivial), its bound `S_P ≤ T`
at the least `T` that admissibility allows; a two-round `ReadStrategy` is checked on explicit tapes
(the second query sees only the first round's coins, the second read uses the second round's).
-/

@[expose] public section

namespace LevelledHE.Sanity.Transition

open LevelledHE MvPolynomial
open scoped Matrix

/-- The small parameter set. -/
def π₂ : TransitionParams where
  t := 1
  Kstar := 13
  T := 4
  w := fun _ => 1
  P := {11, 13}
  R := {3, 5}
  d := fun r => if r = 5 then 2 else 1
  W := fun _ => 3

/-! ### Indicator variables, `V` and `J` -/

/-- `V = Σ_{r∈ℛ} d_r (r-1) = 2 + 8 = 10`. -/
theorem numVars_π₂ : numVars π₂ = 10 := by
  rw [numVars, Fintype.card_coe]; decide

set_option maxRecDepth 20000 in
/-- One choice from each field, including omitting the field. -/
theorem numMonomials_π₂ : numMonomials π₂ = 27 := by decide

set_option maxRecDepth 20000 in
/-- Raising the cap at field `5` allows terms that use both of its coordinates. -/
theorem numMonomials_π₂_all : numMonomials {π₂ with w := fun _ => 2} = 75 := by decide

/-- With four ternary coordinates and `W = 1`, each coordinate can be omitted or take either
nonzero value, giving `3^4` monomials. -/
theorem degreeBound_four_times_width :
    let π := {π₂ with R := {3}, w := fun _ => 4, d := fun _ => 4, W := fun _ => 1}
    π.g 3 = 4 ∧ numMonomials π = 81 := by
  decide

/-- With `W = 0`, only the empty monomial meets the degree bound. -/
theorem degreeBound_zero_width :
    let π := {π₂ with R := {3}, w := fun _ => 2, d := fun _ => 2, W := fun _ => 0}
    π.g 3 = 0 ∧ numMonomials π = 1 := by
  decide

/-- Mutant: `a` ranging over `0 ≤ a < r` (zero included): `V` would be `1·3 + 2·5 = 13`. -/
def varSetWithZero (π : TransitionParams) : Finset (ℕ × ℕ × ℕ) :=
  π.R.biUnion fun r => ((Finset.range (π.d r)) ×ˢ (Finset.range r)).image fun ja => (r, ja.1, ja.2)

theorem mutant_varSetWithZero : (varSetWithZero π₂).card ≠ numVars π₂ := by
  rw [numVars_π₂]; decide

/-- Mutant: `j ≤ d_r` (one-based upper end kept with a zero-based start): `V = 2·2 + 3·4 = 16`. -/
def varSetOffByOne (π : TransitionParams) : Finset (ℕ × ℕ × ℕ) :=
  π.R.biUnion fun r =>
    ((Finset.range (π.d r + 1)) ×ˢ (Finset.Ioo 0 r)).image fun ja => (r, ja.1, ja.2)

theorem mutant_varSetOffByOne : (varSetOffByOne π₂).card ≠ numVars π₂ := by
  rw [numVars_π₂]; decide

/-- Mutant: omit the largest degree in each field. -/
def numMonomialsShort (π : TransitionParams) : ℕ :=
  ((dictionary π).filter fun I => ∀ r ∈ π.R, (I.filter fun v => v.r = r).card < π.g r).card

set_option maxRecDepth 20000 in
theorem mutant_numMonomialsShort : numMonomialsShort π₂ ≠ numMonomials π₂ := by
  rw [numMonomials_π₂]; decide

/-! ### Masks and the true point -/

/-- The mask `𝐟_3 = (2)`, `𝐟_5 = (0, 4)`. -/
def f₂ : Mask π₂ := fun r j => if r = 3 then 2 else if (j : ℕ) = 1 then 4 else 0

def v31 : Var π₂ := ⟨(3, 0, 1), by decide⟩
def v32 : Var π₂ := ⟨(3, 0, 2), by decide⟩
def v501 : Var π₂ := ⟨(5, 0, 1), by decide⟩
def v504 : Var π₂ := ⟨(5, 0, 4), by decide⟩
def v511 : Var π₂ := ⟨(5, 1, 1), by decide⟩
def v514 : Var π₂ := ⟨(5, 1, 4), by decide⟩

set_option maxRecDepth 20000 in
/-- A mixed-field term can meet both caps, even with total degree two. -/
theorem dictionary_fields :
    {v31, v501} ∈ dictionary π₂ ∧ {v501, v511} ∉ dictionary π₂ := by decide

set_option maxRecDepth 20000 in
/-- The indicators for two distinct values at one coordinate cannot appear together. -/
theorem dictionary_coordinates : {v31, v32} ∉ dictionary π₂ := by decide

/-- The mask fits the individual caps, and making its zero coordinate nonzero exceeds one cap. -/
theorem maskCaps : Mask.Admissible f₂ ∧
    ¬ Mask.Admissible (π := π₂) (fun r j => if r = 5 then 1 else f₂ r j) := by
  unfold Mask.Admissible
  decide

theorem dictionary_count_projection (π : TransitionParams) :
    (dictionaryList π).length = numMonomials π ∧ (dictionaryList π).toFinset = dictionary π := by
  simp [dictionaryList, numMonomials]

/-! The dictionary sorts by cardinality before comparing coordinates. -/

private def orderParams : TransitionParams :=
  { t := 3, Kstar := 5, T := 5, w := fun _ => 2, P := {3, 5}, R := {3},
    d := fun _ => 2, W := fun _ => 1 }

private def orderVar (j a : ℕ) (hj : j < 2) (ha : 0 < a ∧ a < 3) : Var orderParams :=
  ⟨(3, j, a), TransitionParams.mem_varSet.mpr ⟨(show 3 ∈ orderParams.R by decide), hj, ha⟩⟩

private def a : Var orderParams := orderVar 0 1 (by decide) (by decide)
private def b : Var orderParams := orderVar 0 2 (by decide) (by decide)
private def c : Var orderParams := orderVar 1 1 (by decide) (by decide)
private def d : Var orderParams := orderVar 1 2 (by decide) (by decide)

private def orderedTerms : List (Finset (Var orderParams)) :=
  [∅, {a}, {b}, {c}, {d}, {a, c}, {a, d}, {b, c}, {b, d}]

private theorem dictionary_orderParams : dictionary orderParams = orderedTerms.toFinset := by decide
private theorem sortPair {α : Type} [DecidableEq α] (a b : α) (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (hab : r a b) (hne : a ≠ b) : ({a, b} : Finset α).sort r = [a, b] := by
  rw [Finset.sort_insert r (by simpa using hab) (by simpa using hne), Finset.sort_singleton]

private theorem dictionary_order : dictionaryList orderParams = orderedTerms := by
  unfold dictionaryList
  rw [dictionary_orderParams]
  refine (List.toFinset_sort _ (by decide)).2 ?_
  let varOrder : LinearOrder (Var orderParams) := LinearOrder.lift'
    (fun v => (toLex (v.r, toLex (v.j, v.a)) : ℕ ×ₗ (ℕ ×ₗ ℕ)))
    (fun _ _ h => Subtype.ext h)
  let : LE (Var orderParams) := varOrder.toLE
  change orderedTerms.Pairwise (fun I J => (toLex (I.card, I.sort) : ℕ ×ₗ List (Var orderParams)) ≤
    toLex (J.card, J.sort))
  simp (disch := decide) only [orderedTerms, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, and_true,
    Finset.sort_empty, Finset.sort_singleton, sortPair]
  decide

private def fieldOrderParams : TransitionParams :=
  { π₂ with d := fun r => if r = 3 then 2 else 1 }

private def fieldOrder311 : Var fieldOrderParams := ⟨(3, 1, 1), by decide⟩
private def fieldOrder501 : Var fieldOrderParams := ⟨(5, 0, 1), by decide⟩

/-- Between singleton terms, field precedes coordinate. Sorting by coordinate first reverses
`{z_{3,1,1}}` and `{z_{5,0,1}}`. -/
private theorem dictionary_field_order :
    (dictionaryList fieldOrderParams).filter
      (fun I => decide (I = {fieldOrder311} ∨ I = {fieldOrder501})) =
      [{fieldOrder311}, {fieldOrder501}] := by
  let keep := fun I : Finset (Var fieldOrderParams) =>
    decide (I = {fieldOrder311} ∨ I = {fieldOrder501})
  have hnodup : (dictionaryList fieldOrderParams).Nodup := by
    unfold dictionaryList
    apply Finset.sort_nodup
  have hperm : List.Perm ((dictionaryList fieldOrderParams).filter keep)
      [{fieldOrder311}, {fieldOrder501}] := by
    apply (List.perm_ext_iff_of_nodup (hnodup.filter _) (by decide)).2
    intro I
    simp only [keep, List.mem_filter, dictionaryList, Finset.mem_sort, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl <;> decide
  unfold dictionaryList at hperm ⊢
  apply hperm.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _)
  rw [List.pairwise_pair]
  apply Prod.Lex.right
  rw [Finset.sort_singleton, Finset.sort_singleton]
  decide +kernel

/-- A term with conflicting indicators vanishes on real masks, but need not vanish on the cube. -/
theorem dictionaryPoly_conflict :
    dictionaryPoly π₂ (fun z => if z v31 && z v32 then (1 : ℤ) else 0) = 0 := by
  classical
  unfold dictionaryPoly
  refine Finset.sum_eq_zero fun I hI => ?_
  have hcoeff : mobiusCoeff (fun z => if z v31 && z v32 then (1 : ℤ) else 0) I = 0 := by
    have h : mobiusCoeff (fun z => if z v31 && z v32 then (1 : ℤ) else 0) I =
        ∑ J ∈ I.powerset.filter (fun J => {v31, v32} ⊆ J), (-1 : ℤ) ^ (I \ J).card := by
      rw [Finset.sum_filter]
      simp only [mobiusCoeff, indicatorPoint, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Bool.and_eq_true, decide_eq_true_eq]
      exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> simp)
    rw [h]
    rw [Finset.sum_eq_zero]
    intro J hJ
    have hsub := (Finset.mem_filter.mp hJ).2.trans
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
    have hcap := ((Finset.mem_filter.mp hI).2).1 3 (by decide)
    have hle : ({v31, v32} : Finset (Var π₂)).card ≤ (I.filter (fun v => v.r = 3)).card :=
      Finset.card_le_card (by
        intro v hv
        have hv' : v = v31 ∨ v = v32 := by simpa using hv
        rcases hv' with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨hsub hv, rfl⟩)
    have hpair : ({v31, v32} : Finset (Var π₂)).card = 2 := by decide
    have hone : π₂.g 3 = 1 := by decide
    omega
  rw [hcoeff, map_zero, zero_mul]

/-- A product of two indicators at one field and one at another has field degrees two and one. -/
theorem fieldDegree_mixed :
    fieldDegree ((X v31 * X v32 * X v501) : MvPolynomial (Var π₂) ℤ) 3 = 2 ∧
    fieldDegree ((X v31 * X v32 * X v501) : MvPolynomial (Var π₂) ℤ) 5 = 1 := by
  simp only [X, monomial_mul_monomial, one_mul, fieldDegree, support_monomial, one_ne_zero,
    ite_false, Finset.sup_singleton]
  have splitSum (r : ℕ) (f g : Var π₂ →₀ ℕ) :
      (f + g).sum (fun v e => if v.r = r then e else 0) =
        f.sum (fun v e => if v.r = r then e else 0) +
        g.sum (fun v e => if v.r = r then e else 0) :=
    Finsupp.sum_add_index' (h := fun (v : Var π₂) (e : ℕ) => if v.r = r then e else 0)
      (fun _ => by simp) (fun v x y => by split <;> simp)
  have singleSum (r : ℕ) (v : Var π₂) :
      (Finsupp.single v (1 : ℕ)).sum (fun v e => if v.r = r then e else 0) =
        if v.r = r then 1 else 0 :=
    Finsupp.sum_single_index (h := fun (v : Var π₂) (e : ℕ) => if v.r = r then e else 0) (by simp)
  simp only [splitSum, singleSum]
  decide

/-- `z_{r,j,a}(𝐟) = [f_{r,j} = a]`. -/
theorem truePoint_f₂ : truePoint f₂ v32 = true ∧ truePoint f₂ v31 = false ∧
    truePoint f₂ v514 = true ∧ truePoint f₂ v511 = false ∧ truePoint f₂ v504 = false ∧
    truePoint f₂ v501 = false := by decide

/-- Exactly `wt(𝐟_3) + wt(𝐟_5) = 2` coordinates of the true point are `1`. -/
theorem truePoint_f₂_count : (Finset.univ.filter fun v : Var π₂ => truePoint f₂ v).card = 2 := by
  decide

theorem weight_f₂ : weight (f₂ 3) = 1 ∧ weight (f₂ 5) = 1 := by decide

/-- Mutant: the indicator of a non-zero coordinate, `[f_{r,j} ≠ 0]`, forgetting the value `a`. -/
def truePointNonzero {π : TransitionParams} (f : Mask π) (v : Var π) : Bool :=
  decide (f v.r v.jFin ≠ 0)

theorem mutant_truePointNonzero : truePointNonzero f₂ v31 ≠ truePoint f₂ v31 := by decide

/-! ### Möbius coefficients and multilinear polynomials -/

/-- OR, AND and XOR of two bits, as integer functions on `{0,1}^2`. -/
def orF : (Fin 2 → Bool) → ℤ := fun z => if z 0 || z 1 then 1 else 0
def andF : (Fin 2 → Bool) → ℤ := fun z => if z 0 && z 1 then 1 else 0
def xorF : (Fin 2 → Bool) → ℤ := fun z => if xor (z 0) (z 1) then 1 else 0

/-- `OR = z₀ + z₁ - z₀z₁`, `AND = z₀z₁`, `XOR = z₀ + z₁ - 2 z₀z₁`. -/
theorem mobiusCoeff_examples :
    (mobiusCoeff orF ∅, mobiusCoeff orF {0}, mobiusCoeff orF {1}, mobiusCoeff orF {0, 1}) =
      (0, 1, 1, -1) ∧
    (mobiusCoeff andF ∅, mobiusCoeff andF {0}, mobiusCoeff andF {1}, mobiusCoeff andF {0, 1}) =
      (0, 0, 0, 1) ∧
    (mobiusCoeff xorF ∅, mobiusCoeff xorF {0}, mobiusCoeff xorF {1}, mobiusCoeff xorF {0, 1}) =
      (0, 1, 1, -2) := by decide

/-- The value of a multilinear polynomial at a Boolean point, as a finite sum. -/
theorem boolEval_multilinearOf {σ : Type*} [Fintype σ] [DecidableEq σ] (F : (σ → Bool) → ℤ)
    (z : σ → Bool) :
    boolEval z (multilinearOf F) =
      ∑ I : Finset σ, mobiusCoeff F I * ∏ v ∈ I, (if z v then (1 : ℤ) else 0) := by
  simp [boolEval, multilinearOf, monomialOf, map_sum, map_prod]

/-- The alternating sum over the sets between `I'` and `S`: `Σ_{I' ⊆ I ⊆ S} (-1)^{|I ∖ I'|}` is `1` if
`I' = S` and `0` otherwise. -/
theorem sum_between_neg_one_pow {σ R : Type*} [DecidableEq σ] [CommRing R] (S I' : Finset σ)
    (h : I' ⊆ S) :
    ∑ I ∈ S.powerset.filter (fun I => I' ⊆ I), (-1 : R) ^ (I \ I').card =
      if I' = S then 1 else 0 := by
  have hbij : ∑ I ∈ S.powerset.filter (fun I => I' ⊆ I), (-1 : R) ^ (I \ I').card =
      ∑ J ∈ (S \ I').powerset, (-1 : R) ^ J.card := by
    refine Finset.sum_nbij' (fun I => I \ I') (fun J => J ∪ I') ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powerset] at hI
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hI.1 le_rfl
    · intro J hJ
      simp only [Finset.mem_powerset] at hJ
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hJ.trans Finset.sdiff_subset) h, Finset.subset_union_right⟩
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powerset] at hI
      exact Finset.sdiff_union_of_subset hI.2
    · intro J hJ
      simp only [Finset.mem_powerset] at hJ
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hJ Finset.sdiff_disjoint)
    · intro I _
      rfl
  rw [hbij]
  have hz := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := S \ I'))
  push_cast at hz
  rw [hz]
  have hiff : S \ I' = ∅ ↔ I' = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Finset.Subset.antisymm h h', fun h' => h' ▸ le_rfl⟩
  by_cases hI : I' = S
  · simp [hI]
  · rw [ite_eq_right (fun h' => hI (hiff.mp h')), ite_eq_right hI]

/-- **Möbius inversion, in general: `multilinearOf F` agrees with `F` at every Boolean point**, for
every function `F` on `{0,1}^σ` with values in a commutative ring. This is the paper's defining
property of "the multilinear polynomial of `F`" (`sec:transition`, "Multilinear polynomials"); the
instances below only check it for three functions of two or three bits. It would catch any wrong
coefficient formula, for instance the mutants `mobiusNoSign` and `mobiusSignOfSub` below, or a
coefficient indexed by `I ∖ I'` in place of `I'`. -/
theorem boolEval_multilinearOf_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (F : (σ → Bool) → R) (z : σ → Bool) : boolEval z (multilinearOf F) = F z := by
  set S : Finset σ := Finset.univ.filter fun v => z v = true with hS
  have h1 : boolEval z (multilinearOf F) = ∑ I ∈ S.powerset, mobiusCoeff F I := by
    simp only [boolEval, multilinearOf, monomialOf, map_sum, map_mul, eval_C, map_prod, eval_X]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I => I ⊆ S)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun I => ¬ I ⊆ S)]
    · rw [add_zero]
      have hps : Finset.univ.filter (fun I => I ⊆ S) = S.powerset := by
        ext I; simp
      rw [hps]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.prod_eq_one, mul_one]
      intro v hv
      have : v ∈ S := Finset.mem_powerset.mp hI hv
      simp [hS] at this
      simp [this]
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_subset] at hI
      obtain ⟨v, hv, hvS⟩ := hI
      rw [Finset.prod_eq_zero hv, mul_zero]
      simp [hS] at hvS
      simp [hvS]
  rw [h1]
  simp only [mobiusCoeff]
  rw [Finset.sum_comm' (t' := S.powerset) (s' := fun I' => S.powerset.filter fun I => I' ⊆ I)]
  · rw [Finset.sum_eq_single S]
    · rw [← Finset.sum_mul, sum_between_neg_one_pow S S le_rfl, ite_eq_left rfl, one_mul]
      congr 1
      funext v
      simp [indicatorPoint, hS]
    · intro I' hI' hne
      rw [← Finset.sum_mul, sum_between_neg_one_pow S I' (Finset.mem_powerset.mp hI'),
        ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_powerset_self S) h
  · intro I I'
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩

/-- **`multilinearOf F` agrees with `F` at every Boolean point** (Möbius inversion), for OR and XOR
of two bits and for the majority of three bits. -/
theorem multilinearOf_agrees :
    (∀ z, boolEval z (multilinearOf orF) = orF z) ∧
    (∀ z, boolEval z (multilinearOf xorF) = xorF z) ∧
    (∀ z, boolEval z (multilinearOf fun z : Fin 3 → Bool =>
      if (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) then (1 : ℤ) else 0) =
        if (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) then 1 else 0) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> rw [boolEval_multilinearOf] <;> revert z <;>
    decide

/-- `z_J(𝟏_I) = [J ⊆ I]`. -/
theorem boolEval_monomialOf : ∀ I J : Finset (Fin 2),
    boolEval (indicatorPoint I) (monomialOf J : MvPolynomial (Fin 2) ℤ) = if J ⊆ I then 1 else 0 := by
  intro I J
  simp only [boolEval, monomialOf, map_prod, eval_X]
  revert I J; decide

/-- Mutant: Möbius coefficients without the sign. Its "multilinear polynomial" of OR has the value
`5` at `(1, 1)`. -/
def mobiusNoSign {σ : Type*} [DecidableEq σ] (F : (σ → Bool) → ℤ) (I : Finset σ) : ℤ :=
  ∑ I' ∈ I.powerset, F (indicatorPoint I')

theorem mutant_mobiusNoSign : mobiusNoSign orF {0, 1} ≠ mobiusCoeff orF {0, 1} ∧
    (∑ I : Finset (Fin 2), mobiusNoSign orF I) = 5 := by decide

/-- Mutant: the sign `(-1)^{|I'|}` instead of `(-1)^{|I ∖ I'|}`. -/
def mobiusSignOfSub {σ : Type*} [DecidableEq σ] (F : (σ → Bool) → ℤ) (I : Finset σ) : ℤ :=
  ∑ I' ∈ I.powerset, (-1 : ℤ) ^ I'.card * F (indicatorPoint I')

theorem mutant_mobiusSignOfSub : mobiusSignOfSub orF {0} ≠ mobiusCoeff orF {0} := by decide

/-! ### The bits of `D^{(Q)}_N` -/

/-- `t = 3`, `𝒫 = {11, 13}`: twelve key bits, `Q = 143`. -/
def πE : TransitionParams := { π₂ with t := 3 }

/-- `D^{(143)}_35 = 24 · [143 · 24^{-1}]_35 = 24 · 22 = 528 = 2^4 + 2^9`. -/
theorem decExp_35_143 : decExp 35 πE.Q = 528 := by
  rw [show πE.Q = 143 from by decide, decExp, Sanity.Paillier.totient_35,
    Sanity.Paillier.inv_24_mod_35]
  decide

/-- **The bits `𝐱` of `D^{(Q)}_N`**, least significant first: bits `4` and `9` of `528`. -/
theorem exponentBits_πE : List.ofFn (exponentBits πE 35) =
    [false, false, false, false, true, false, false, false, false, true, false, false] := by
  show List.ofFn (fun i : Fin (4 * πE.t) => (decExp 35 πE.Q).testBit i) = _
  rw [decExp_35_143]; decide

/-- Mutant: the bits of `D_N = D^{(1)}_N = 456` instead of `D^{(Q)}_N` (`Q` forgotten). -/
def exponentBitsQOne (π : TransitionParams) (N : ℕ) (i : Fin (4 * π.t)) : Bool :=
  (decExp N 1).testBit i

theorem mutant_exponentBitsQOne :
    List.ofFn (exponentBitsQOne πE 35) ≠ List.ofFn (exponentBits πE 35) := by
  rw [exponentBits_πE]
  show List.ofFn (fun i : Fin (4 * πE.t) => (decExp 35 1).testBit i) ≠ _
  rw [show decExp 35 1 = 456 from Sanity.Paillier.decExpOne_35]
  decide

/-! ### A valid transition key (`def:transition-key`) -/

/-- `𝐟_3 = (2)`, `𝐟_5 = (0, 4)` for the parameters `πE` (`t = 3`). -/
def fE : Mask πE := fun r j => if r = 3 then 2 else if (j : ℕ) = 1 then 4 else 0

/-- The public part of a key from `35` to `35`: all-ones matrices, `𝐲_r = 𝐀_r 𝐟_r + 𝐱` with `𝐱` the
bits of `D^{(Q)}_35`, and `Enc_35(z_I) = 36` (plaintext `1`) when `z_I(𝐟) = 1`, else `1`
(plaintext `0`). -/
def pubE : TransitionPublic πE where
  N := 35
  N' := 35
  A := fun _ _ _ => 1
  y := fun r => (fun _ _ => (1 : ZMod r)) *ᵥ fE r + fun i => if exponentBits πE 35 i then 1 else 0
  monomials := fun I => if ∀ v ∈ I, truePoint fE v then 36 else 1

def keyE : TransitionKey πE := ⟨pubE, fE⟩

/-- `N`-th powers are `1` to the power `φ(N)`: `36 = 1 + 35` is not a `35`-th power modulo `35²`, so
the plaintext of `36` is not `0`. -/
theorem not_isPlaintext_35_36_zero : ¬ IsPlaintext 35 36 0 := by
  rintro ⟨-, ρ, hρ, h⟩
  have htot : Nat.totient (35 ^ 2) = 840 := by
    rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  have h1 : hρ.unit ^ (35 * 24) = 1 := by
    rw [show 35 * 24 = Nat.totient (35 ^ 2) by rw [htot]]
    exact ZMod.pow_totient _
  have h2 : (36 : ZMod (35 ^ 2)) ^ 24 = 1 := by
    have h' : (36 : ZMod (35 ^ 2)) = ((hρ.unit ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) := by
      rw [h, Units.val_pow_eq_pow_val, IsUnit.unit_spec]; simp
    rw [h', ← Units.val_pow_eq_pow_val, ← pow_mul, h1, Units.val_one]
  revert h2; decide

theorem plaintext_35_36 : plaintext 35 36 = 1 := by
  classical
  have h1 : IsPlaintext 35 36 1 := ⟨by norm_num, 1, isUnit_one, by decide⟩
  have hex : ∃ μ, IsPlaintext 35 36 μ := ⟨1, h1⟩
  simp only [plaintext, hex, dite_true]
  rw [Nat.find_eq_iff]
  refine ⟨h1, fun n hn => ?_⟩
  interval_cases n
  exact not_isPlaintext_35_36_zero

theorem plaintext_35_1 : plaintext 35 1 = 0 := by
  classical
  have h0 : IsPlaintext 35 1 0 := ⟨by norm_num, 1, isUnit_one, by decide⟩
  have hex : ∃ μ, IsPlaintext 35 1 μ := ⟨0, h0⟩
  simp only [plaintext, hex, dite_true]
  rw [Nat.find_eq_zero]
  exact h0

/-- **A valid transition key exists** for `t = 3` (`def:transition-key`; the parameters are not
admissible, which `TransitionKey.Valid` does not ask). -/
theorem keyE_valid : keyE.Valid where
  modulus := Sanity.Paillier.isModulus_3_35
  modulus' := Sanity.Paillier.isModulus_3_35
  weight_le := by
    intro r hr
    simp only [πE, π₂, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> decide
  masked := fun _ _ => rfl
  monomial_unit := by
    intro I _
    show IsUnit (((if ∀ v ∈ I, truePoint fE v then 36 else 1 : ℕ) : ZMod (35 ^ 2)))
    split_ifs
    · exact (ZMod.isUnit_iff_coprime 36 (35 ^ 2)).mpr (by norm_num)
    · simp
  monomial_plaintext := by
    intro I _
    show plaintext 35 (((if ∀ v ∈ I, truePoint fE v then 36 else 1 : ℕ)) : ZMod (35 ^ 2)) =
      if ∀ v ∈ I, truePoint fE v then 1 else 0
    split_ifs
    · simpa using plaintext_35_36
    · simpa using plaintext_35_1

/-- Negative control: with `𝐲_r = 𝐀_r 𝐟_r - 𝐱` the key is not valid (`𝐱 ≠ 0` in `𝔽_3^{12}`, since bit
`4` of `D^{(Q)}_35 = 528` is `1`). -/
theorem keyE_minus_not_valid :
    ¬ (⟨{ pubE with y := fun r => (fun _ _ => (1 : ZMod r)) *ᵥ fE r -
        fun i => if exponentBits πE 35 i then 1 else 0 }, fE⟩ : TransitionKey πE).Valid := by
  intro h
  have h3 := congrFun (h.masked 3 (by decide)) ⟨4, by decide⟩
  simp only [exponentBits, show pubE.N = 35 from rfl, decExp_35_143] at h3
  revert h3; decide

/-! ### Reads: `κ`, the lifted coefficients and the lifted read -/

/-- The bit vector `𝐱 = (1, 0, 0, 0)`, read in `𝔽_r`. -/
def x₂ (r : ℕ) : Fin (4 * π₂.t) → ZMod r := fun i => if (i : ℕ) = 0 then 1 else 0

/-- A public part with all-ones matrices. At the true point the lifted indicator terms cancel
the matrix contribution to the masked exponent modulo each field, leaving the checksum residue. -/
def pub₂ : TransitionPublic π₂ where
  N := 35
  N' := 35
  A := fun _ _ _ => 1
  y := fun r => (fun _ _ => (1 : ZMod r)) *ᵥ f₂ r + x₂ r
  monomials := fun _ => 1

def key₂ : TransitionKey π₂ := ⟨pub₂, f₂⟩

/-- `𝛚 = (1, 0, 0, 0)` at `r = 3` and `𝛚 = (1, 1, 0, 0)` at `r = 5`. -/
def ω3 : Fin (4 * π₂.t) → ZMod 3 := fun i => if (i : ℕ) = 0 then 1 else 0
def ω5 : Fin (4 * π₂.t) → ZMod 5 := fun i => if (i : ℕ) < 2 then 1 else 0

/-- `κ_{j,a} = [-a (𝐀_r^⊤ 𝛚)_j]_r`: at `r = 3`, `(𝐀^⊤𝛚)_0 = 1`, so `κ_{0,1} = 2`, `κ_{0,2} = 1`; at
`r = 5`, `(𝐀^⊤𝛚)_j = 2`, so `κ_{j,a} = [-2a]_5`. -/
theorem kappa_values : kappa pub₂ 3 ω3 v31 rfl = 2 ∧ kappa pub₂ 3 ω3 v32 rfl = 1 ∧
    kappa pub₂ 5 ω5 v501 rfl = 3 ∧ kappa pub₂ 5 ω5 v514 rfl = 2 := by decide

/-- Mutant: `κ` without the minus sign. -/
def kappaNoNeg {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ)
    (ω : Fin (4 * π.t) → ZMod r) (v : Var π) (h : v.r = r) : ℕ :=
  ((v.a : ZMod r) * ((pub.A r)ᵀ *ᵥ ω) (h ▸ v.jFin)).val

theorem mutant_kappaNoNeg : kappaNoNeg pub₂ 3 ω3 v31 rfl ≠ kappa pub₂ 3 ω3 v31 rfl := by decide

/-- `κ̃ = κ - r` when the coin is below `κ`, else `κ`. -/
theorem liftCoeff_values : liftCoeff 5 3 2 = -2 ∧ liftCoeff 5 3 3 = 3 ∧ liftCoeff 5 0 0 = 0 ∧
    liftCoeff 5 4 4 = 4 := by decide

/-- **Mean zero** (`lem:residue-poly`(a)): over a uniform coin in `{0, …, r-1}`, for `r = 3, 5, 7`
and every `κ < r`. (The congruence `κ̃ ≡ κ (mod r)` and the range `κ̃ ∈ {κ - r, κ}` are
`liftCoeff_congr`, at the same `r` and every `κ, u < r`.) -/
theorem liftCoeff_mean_zero : (∀ κ < 3, ∑ u ∈ Finset.range 3, liftCoeff 3 κ u = 0) ∧
    (∀ κ < 5, ∑ u ∈ Finset.range 5, liftCoeff 5 κ u = 0) ∧
    (∀ κ < 7, ∑ u ∈ Finset.range 7, liftCoeff 7 κ u = 0) := by decide

/-- `κ̃ ≡ κ (mod r)` and `κ̃ ∈ {κ - r, κ}` (`lem:residue-poly`(a)), for `r = 3, 5, 7` and every
`κ, u < r`. -/
theorem liftCoeff_congr :
    (∀ κ < 3, ∀ u < 3,
      (liftCoeff 3 κ u - κ) % 3 = 0 ∧ (liftCoeff 3 κ u = κ - 3 ∨ liftCoeff 3 κ u = κ)) ∧
    (∀ κ < 5, ∀ u < 5,
      (liftCoeff 5 κ u - κ) % 5 = 0 ∧ (liftCoeff 5 κ u = κ - 5 ∨ liftCoeff 5 κ u = κ)) ∧
    (∀ κ < 7, ∀ u < 7,
      (liftCoeff 7 κ u - κ) % 7 = 0 ∧ (liftCoeff 7 κ u = κ - 7 ∨ liftCoeff 7 κ u = κ)) := by
  decide

/-- Mutant: `κ - r` when `u ≤ κ` (probability `(κ+1)/r`): the mean is no longer `0`. -/
def liftCoeffLe (r κ u : ℕ) : ℤ := if u ≤ κ then (κ : ℤ) - r else κ

theorem mutant_liftCoeffLe : ∑ u ∈ Finset.range 5, liftCoeffLe 5 3 u ≠ 0 := by decide

/-- Mutant: `κ + r` instead of `κ - r`. -/
def liftCoeffPlus (r κ u : ℕ) : ℤ := if u < κ then (κ : ℤ) + r else κ

theorem mutant_liftCoeffPlus : ∑ u ∈ Finset.range 5, liftCoeffPlus 5 3 u ≠ 0 := by decide

/-- The value of a lifted read at a Boolean point. -/
theorem boolEval_liftedRead {π : TransitionParams} (pub : TransitionPublic π) (r : ℕ)
    (ω : Fin (4 * π.t) → ZMod r) (u : ReadCoins π r) (z : Var π → Bool) :
    boolEval z (liftedRead pub r ω u) = (ω ⬝ᵥ pub.y r).valMinAbs +
      ∑ v : Var π, if h : v.r = r then liftCoeff r (kappa pub r ω v h) (u v) *
        (if z v then 1 else 0) else 0 := by
  simp only [boolEval, liftedRead, map_add, eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

/-- **`lem:residue-poly`(a) on the small key: `Y(𝐳(𝐟)) ≡ 𝛚^⊤𝐱 (mod r)` for every choice of the
coins.** At `r = 3` only `z_{3,0,2}` is `1` at the true point, and `[𝛚^⊤𝐲_3]_3 = 0`, so
`Y(𝐳(𝐟)) = κ̃_{0,2} ∈ {-2, 1}`, always `≡ 1 = 𝛚^⊤𝐱`. -/
theorem liftedRead_congr_3 (u : ReadCoins π₂ 3) :
    boolEval (truePoint f₂) (liftedRead pub₂ 3 ω3 u) = liftCoeff 3 1 (u v32) ∧
      boolEval (truePoint f₂) (liftedRead pub₂ 3 ω3 u) % 3 = 1 := by
  have hsum : (∑ v : Var π₂, if h : v.r = 3 then liftCoeff 3 (kappa pub₂ 3 ω3 v h) (u v) *
      (if truePoint f₂ v then 1 else 0) else 0) = liftCoeff 3 1 (u v32) := by
    rw [Finset.sum_eq_single v32]
    · rw [dite_eq_left (show v32.r = 3 from rfl), show kappa pub₂ 3 ω3 v32 rfl = 1 by decide,
        show truePoint f₂ v32 = true by decide]
      simp
    · intro v _ hv
      have : v.r = 3 → truePoint f₂ v = false := by revert v; decide
      split_ifs with h1 h2 <;> simp_all
    · simp
  have hconst : (ω3 ⬝ᵥ pub₂.y 3).valMinAbs = 0 := by decide
  have hval : boolEval (truePoint f₂) (liftedRead pub₂ 3 ω3 u) = liftCoeff 3 1 (u v32) := by
    rw [boolEval_liftedRead, hconst, hsum, zero_add]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hu : ((u v32 : Fin (max 3 1)) : ℕ) < 3 := (u v32).2
  generalize ((u v32 : Fin (max 3 1)) : ℕ) = k at hu ⊢
  interval_cases k <;> decide

/-- At `r = 5`, the centred constant is `-1` and `κ_{1,4} = 2`, so
`Y(𝐳(𝐟)) = -1 + κ̃_{1,4} ∈ {-4, 1}`, always `≡ 1 = 𝛚^⊤𝐱`. -/
theorem liftedRead_value_5 (u : ReadCoins π₂ 5) :
    boolEval (truePoint f₂) (liftedRead pub₂ 5 ω5 u) = -1 + liftCoeff 5 2 (u v514) := by
  have hsum : (∑ v : Var π₂, if h : v.r = 5 then liftCoeff 5 (kappa pub₂ 5 ω5 v h) (u v) *
      (if truePoint f₂ v then 1 else 0) else 0) = liftCoeff 5 2 (u v514) := by
    rw [Finset.sum_eq_single v514]
    · rw [dite_eq_left (show v514.r = 5 from rfl), show kappa pub₂ 5 ω5 v514 rfl = 2 by decide,
        show truePoint f₂ v514 = true by decide]
      simp
    · intro v _ hv
      have : v.r = 5 → truePoint f₂ v = true → v = v514 := by revert v; decide
      split_ifs with h1 h2 <;> simp_all
    · simp
  have hconst : (ω5 ⬝ᵥ pub₂.y 5).valMinAbs = -1 := by decide
  rw [boolEval_liftedRead, hconst, hsum]

/-- At width three, the lift is in the interval exactly when its coin is at least two. -/
theorem intervalEvent_5 (u : ReadCoins π₂ 5) :
    IntervalEvent key₂ 5 (liftedRead pub₂ 5 ω5 u) ↔ 2 ≤ (u v514 : ℕ) := by
  rw [IntervalEvent, show key₂.mask = f₂ from rfl, liftedRead_value_5]
  have hu : ((u v514 : Fin (max 5 1)) : ℕ) < 5 := (u v514).2
  generalize ((u v514 : Fin (max 5 1)) : ℕ) = k at hu ⊢
  interval_cases k <;> decide

/-- The centred read uses the smaller radius in the exponent. -/
theorem readFailureBound_five : readFailureBound π₂ 5 = 2 * Real.exp (-2 / 25) := by
  norm_num [readFailureBound, π₂]

/-- The interval includes both endpoints. -/
theorem intervalEvent_const : IntervalEvent key₂ 5 (C 3) ∧ IntervalEvent key₂ 5 (C (-3)) ∧
    ¬ IntervalEvent key₂ 5 (C 4) ∧ ¬ IntervalEvent key₂ 5 (C (-4)) := by
  simp only [IntervalEvent, boolEval, MvPolynomial.eval_C, show π₂.W 5 = 3 from rfl]
  norm_num

/-- Mutant check: with `κ` unsigned (`kappaNoNeg`), the lifted read at `r = 3` would be `κ̃ ∈ {-1, 2}`
for `κ = 2`, never `≡ 𝛚^⊤𝐱 = 1`: the sign is what makes `lem:masked-read` hold. -/
theorem mutant_kappaNoNeg_read : ∀ k < 3,
    liftCoeff 3 (kappaNoNeg pub₂ 3 ω3 v32 rfl) k % 3 ≠ 1 := by decide

/-! ### Reads with fresh coins (`ReadStrategy`)

Gate 1a external audit, group 2, finding 8: a two-round strategy at `key₂` whose second query
depends on the first round's coins, checked on explicit tapes. Round `0` reads `ω5` at `5`; round `1`
reads `ω5` again if round `0`'s read satisfied its interval event (its coin of `z_{5,1,4}` at least `2`,
`intervalEvent_5`), and the zero vector otherwise. These are deterministic checks of the indexing
(the `k`-th query sees the strict prefix of the tape, the `k`-th read uses round `k`'s coins); the
probability bound itself is the statement's. -/

/-- The prime `5` of `ℛ`, as an element of `π₂.R`. -/
def r5' : π₂.R := ⟨5, by decide⟩

/-- The two-round strategy. -/
def twoRounds : ReadStrategy π₂ Unit 2 where
  next k pre := if h : (k : ℕ) = 0 then ((), ⟨r5', ω5⟩) else
    if 2 ≤ ((pre ⟨0, by omega⟩ r5' v514 : Fin (max 5 1)) : ℕ) then ((), ⟨r5', ω5⟩)
    else ((), ⟨r5', 0⟩)

/-- A round's tape: the coin `a` for `z_{5,1,4}` and `0` elsewhere. -/
def roundTape (a : ℕ) : RoundCoins π₂ := fun _ v => if v = v514 then Fin.ofNat _ a else 0

/-- The two rounds' tapes. -/
def tapes (a b : ℕ) : Fin 2 → RoundCoins π₂ := ![roundTape a, roundTape b]

/-- The event of `lem:interval-failure` for `twoRounds` at the key `key₂`: some read violates its
interval event. -/
def FailsTwoRounds (u : Fin 2 → RoundCoins π₂) : Prop :=
  ∃ k : Fin 2, ¬ IntervalEvent ((fun _ : Unit => key₂) (twoRounds.query u k).1)
    (twoRounds.query u k).2.1 (twoRounds.read (fun i => ((fun _ : Unit => key₂) i).pub) u k)

/-- **The second query depends on the first round's coins only**: after a good first round (coin
`3`) it is `ω5`, after a bad one (coin `0`) the zero vector, whatever the second round's coins. -/
theorem query_twoRounds : twoRounds.query (tapes 3 0) 0 = ((), ⟨r5', ω5⟩) ∧
    twoRounds.query (tapes 3 0) 1 = ((), ⟨r5', ω5⟩) ∧
    twoRounds.query (tapes 3 3) 1 = ((), ⟨r5', ω5⟩) ∧
    twoRounds.query (tapes 0 3) 1 = ((), ⟨r5', 0⟩) := ⟨rfl, rfl, rfl, rfl⟩

/-- **The second read uses the second round's coins**: with the first round good, the run fails
exactly when the second round's coin is bad (`0`); a bad first round already fails. -/
theorem failsTwoRounds : FailsTwoRounds (tapes 3 0) ∧ ¬ FailsTwoRounds (tapes 3 3) ∧
    FailsTwoRounds (tapes 0 3) := by
  refine ⟨⟨1, ?_⟩, ?_, ⟨0, ?_⟩⟩
  · rw [query_twoRounds.2.1]
    exact (intervalEvent_5 (roundTape 0 r5')).not.mpr (by decide)
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact hk ((intervalEvent_5 (roundTape 3 r5')).mpr (by decide))
    · exact hk ((intervalEvent_5 (roundTape 3 r5')).mpr (by decide))
  · exact (intervalEvent_5 (roundTape 0 r5')).not.mpr (by decide)

/-- Mutant: every read with the coins of round `0` (a reused tape). -/
noncomputable def readRoundZero {π : TransitionParams} {ι : Type} {q : ℕ}
    (S : ReadStrategy π ι q) (keys : ι → TransitionPublic π) (u : Fin q → RoundCoins π)
    (k : Fin q) (h0 : 0 < q) : MvPolynomial (Var π) ℤ :=
  liftedRead (keys (S.query u k).1) (S.query u k).2.1 (S.query u k).2.2
    (u ⟨0, h0⟩ (S.query u k).2.1)

/-- **The mutant is told apart**: with the reused tape, the tapes `(3, 0)` give no failing read. -/
theorem mutant_readRoundZero : ∀ k : Fin 2, IntervalEvent key₂ (twoRounds.query (tapes 3 0) k).2.1
    (readRoundZero twoRounds (fun _ => pub₂) (tapes 3 0) k (by decide)) := by
  intro k
  fin_cases k
  · exact (intervalEvent_5 (roundTape 3 r5')).mpr (by decide)
  · exact (intervalEvent_5 (roundTape 3 r5')).mpr (by decide)

/-! ### Residue polynomials (`β_{r,s}`) -/

/-- **`β_{r,s}(v) = [v ≡ s (mod r)]` for `|v| ≤ W`**, at `(r, W) = (3, 3), (3, 4), (5, 5)`. -/
theorem residueValue_window :
    (∀ s < 3, ∀ k : ℕ, k ≤ 6 → residueValue 3 s 3 ((k : ℤ) - 3) =
      if ((k : ℤ) - 3) % 3 = s then 1 else 0) ∧
    (∀ s < 3, ∀ k : ℕ, k ≤ 8 → residueValue 3 s 4 ((k : ℤ) - 4) =
      if ((k : ℤ) - 4) % 3 = s then 1 else 0) ∧
    (∀ s < 5, ∀ k : ℕ, k ≤ 10 → residueValue 5 s 5 ((k : ℤ) - 5) =
      if ((k : ℤ) - 5) % 5 = s then 1 else 0) := by decide

/-- Outside the window the polynomial no longer agrees with the indicator: `β_{3,0}(±4) = -27`, so
the interval event is needed. -/
theorem residueValue_outside : residueValue 3 0 3 4 = -27 ∧ residueValue 3 0 3 (-4) = -27 := by
  decide

/-- Mutant: Newton's coefficients with `i' + W` instead of `i' - W`. It differs when `r ∤ 2W`. -/
def newtonCoeffShift (r s W i : ℕ) : ℤ :=
  ∑ i' ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ (i - i') * (i.choose i' : ℤ) * (if (i' : ℤ) + W ≡ (s : ℤ) [ZMOD (r : ℤ)] then 1 else 0)

def residueValueShift (r s W : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2 * W + 1), newtonCoeffShift r s W i * Ring.choose (v + W) i

theorem mutant_residueValueShift : residueValueShift 3 0 4 0 ≠ residueValue 3 0 4 0 := by decide

/-- (The shift is invisible when `r ∣ 2W`, for instance at `W_r = r`, as `def:params` takes `W_r` a
multiple of `r`: there the mutant agrees with `β_{r,s}`.) -/
theorem residueValueShift_agrees_5_5 : residueValueShift 5 1 5 1 = residueValue 5 1 5 1 := by decide

/-- Mutant: degree `2W - 1` (`i < 2W`): it misses the top of the window, `β_{3,0}(3) ≠ 1`. -/
def residueValueLowDeg (r s W : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2 * W), newtonCoeff r s W i * Ring.choose (v + W) i

theorem mutant_residueValueLowDeg : residueValueLowDeg 3 0 3 3 ≠ residueValue 3 0 3 3 := by decide

/-- Mutant: the binomial `C(v - W, i)` (window shifted to `[W, 3W]`). -/
def residueValueMinus (r s W : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2 * W + 1), newtonCoeff r s W i * Ring.choose (v - W) i

theorem mutant_residueValueMinus : residueValueMinus 3 0 3 0 ≠ residueValue 3 0 3 0 := by decide

/-! ### Checksums, discrete logarithms and tables -/

/-- `c_i = [c^{2^i}]_{N²}`: for `c = 2`, `N = 35`: `2, 4, 16, 256`. -/
theorem squarings_35_2 : (List.range 4).map (squarings 35 2) = [2, 4, 16, 256] := by decide

/-- Characterising `Nat.find` for the least generator. -/
theorem leastGenerator_eq {P g : ℕ} (hg0 : 0 < g) (hgP : g < P) (hord : orderOf (g : ZMod P) = P - 1)
    (hmin : ∀ g' < g, ¬ (0 < g' ∧ g' < P ∧ orderOf (g' : ZMod P) = P - 1)) :
    leastGenerator P = g := by
  classical
  have hex : ∃ g, 0 < g ∧ g < P ∧ orderOf (g : ZMod P) = P - 1 := ⟨g, hg0, hgP, hord⟩
  simp only [leastGenerator, hex, dite_true]
  rw [Nat.find_eq_iff]
  exact ⟨⟨hg0, hgP, hord⟩, hmin⟩

/-- `3` generates `𝔽_7^*` (order `6`) and `2` does not (order `3`): the least generator is `3`. -/
theorem leastGenerator_7 : leastGenerator 7 = 3 := by
  refine leastGenerator_eq (by norm_num) (by norm_num) ?_ ?_
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · rintro g' hg' ⟨h0, -, hord⟩
    interval_cases g'
    · rw [Nat.cast_one, orderOf_one] at hord; norm_num at hord
    · have h2 : orderOf (((2 : ℕ) : ZMod 7)) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
      rw [hord] at h2; norm_num at h2

/-- `2` generates `𝔽_11^*`. -/
theorem leastGenerator_11 : leastGenerator 11 = 2 := by
  refine leastGenerator_eq (by norm_num) (by norm_num) ?_ ?_
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  · rintro g' hg' ⟨h0, -, hord⟩
    interval_cases g'
    rw [Nat.cast_one, orderOf_one] at hord; norm_num at hord

/-- Mutant: the least `g` with `g^{P-1} = 1` (true of every unit, by Fermat): it would be `1`. -/
noncomputable def leastFermat (P : ℕ) : ℕ :=
  open Classical in
  if h : ∃ g : ℕ, 0 < g ∧ g < P ∧ (g : ZMod P) ^ (P - 1) = 1 then Nat.find h else 1

theorem mutant_leastFermat : leastFermat 7 ≠ leastGenerator 7 := by
  classical
  have hex : ∃ g : ℕ, 0 < g ∧ g < 7 ∧ (g : ZMod 7) ^ (7 - 1) = 1 :=
    ⟨1, by norm_num, by norm_num, by decide⟩
  have : leastFermat 7 = 1 := by
    simp only [leastFermat, hex, dite_true]
    rw [Nat.find_eq_iff]
    exact ⟨⟨by norm_num, by norm_num, by decide⟩, fun n hn => by omega⟩
  rw [this, leastGenerator_7]; decide

/-- Characterising `Nat.find` for `dlog`. -/
theorem dlog_eq {P x e : ℕ} (he : e < P - 1) (hpow : (leastGenerator P : ZMod P) ^ e = (x : ZMod P))
    (hx : ¬ P ∣ x) (hmin : ∀ e' < e, (leastGenerator P : ZMod P) ^ e' ≠ (x : ZMod P)) :
    dlog P x = e := by
  classical
  have hex : ∃ e, e < P - 1 ∧ (leastGenerator P : ZMod P) ^ e = (x : ZMod P) ∧ ¬ P ∣ x :=
    ⟨e, he, hpow, hx⟩
  simp only [dlog, hex, dite_true]
  rw [Nat.find_eq_iff]
  exact ⟨⟨he, hpow, hx⟩, fun e' he' ⟨_, h, _⟩ => hmin e' he' h⟩

/-- `dlog_7(6) = 3` (`3^3 = 27 ≡ 6`), and `dlog_7(14) = 0` since `7 ∣ 14`. -/
theorem dlog_7 : dlog 7 6 = 3 ∧ dlog 7 14 = 0 := by
  refine ⟨dlog_eq (by norm_num) ?_ (by norm_num) ?_, ?_⟩
  · rw [leastGenerator_7]; decide
  · intro e' he'; rw [leastGenerator_7]; interval_cases e' <;> decide
  · classical
    have hne : ¬ ∃ e, e < 7 - 1 ∧ (leastGenerator 7 : ZMod 7) ^ e = ((14 : ℕ) : ZMod 7) ∧
        ¬ 7 ∣ 14 := fun ⟨_, _, _, h⟩ => h (by norm_num)
    simp only [dlog, hne, dite_false]

/-- Discrete logarithms to the base `2` in `𝔽_11`: `dlog(2) = 1`, `dlog(4) = 2`, `dlog(5) = 4`,
`dlog(3) = 8`. -/
theorem dlog_11 : dlog 11 2 = 1 ∧ dlog 11 4 = 2 ∧ dlog 11 16 = 4 ∧ dlog 11 256 = 8 := by
  refine ⟨dlog_eq (by norm_num) ?_ (by norm_num) ?_, dlog_eq (by norm_num) ?_ (by norm_num) ?_,
    dlog_eq (by norm_num) ?_ (by norm_num) ?_, dlog_eq (by norm_num) ?_ (by norm_num) ?_⟩ <;>
  (rw [leastGenerator_11]; decide)

/-- Least common admissible offset. The first candidate fails at `3`, the second at `5`. -/
theorem representative_search :
    representativeOffset {3, 5} 77 6 = 2 ∧ representative {3, 5} 77 6 = 11864 := by decide

/-- The search charges both primes for each candidate and stops upon finding a valid offset. -/
theorem representative_tests :
    representativeSearch {3, 5} 77 6 = (some 2, 6) ∧
    representativeSearch {3, 5} 77 1 = (some 0, 2) := by decide

/-- When no lift is coprime to the CRT prime, search reports exhaustion and the offset defaults to zero. -/
theorem representative_exhausted :
    representativeSearch {7} 77 7 = (none, 2) ∧
    representativeOffset {7} 77 7 = 0 := by decide

/-- The integer product uses the lifted value even when its reduction is unchanged. -/
theorem lifted_product : representativeProduct {π₂ with P := {3, 5}} 77
    (fun i => if i.val = 0 then 6 else 1) (fun i => i.val = 0) = 11864 := by decide

/-- An encrypted coefficient of minus one is reduced modulo the target modulus. -/
theorem monomial_exponent_mod_target :
    evalMonomials (π := {π₂ with R := {}}) ⟨5, 35, fun _ _ _ => 0, fun _ _ => 0, fun _ => 36⟩
      (fun _ => -1) = 1191 := by decide

/-- Every valid key has admissible masks and unit ciphertexts at the dictionary positions. -/
theorem key_valid_projection (key : TransitionKey π₂) (h : key.Valid) :
    key.mask.Admissible ∧ IsUnit (key.pub.monomials {v31, v501} : ZMod (key.pub.N' ^ 2)) :=
  ⟨h.weight_le, h.monomial_unit {v31, v501} dictionary_fields.1⟩

/-- These four squarings are already units at both CRT primes. -/
theorem checksumWeights_11 (i : Fin (4 * π₂.t)) :
    checksumWeights π₂ 35 2 11 i = [1, 2, 4, 8].getD i 0 := by
  have hrep : ∀ j : Fin 4, representative π₂.P 35 (squarings 35 2 j) =
      [2, 4, 16, 256].getD j 0 := by decide
  rw [checksumWeights, hrep i]
  obtain ⟨i, hi⟩ := i
  change i < 4 at hi
  interval_cases i <;> norm_num [dlog_11, π₂]

/-- Before lifting, `11 ∣ 22`. The representative `1247` is congruent to `4` modulo `11`. -/
theorem checksumWeights_dvd : checksumWeights π₂ 35 22 11 ⟨0, by decide⟩ = 2 := by
  have h : representative π₂.P 35 (squarings 35 22 (⟨0, by decide⟩ : Fin (4 * π₂.t))) = 1247 := by decide
  rw [checksumWeights, h]
  apply dlog_eq (by decide) ?_ (by decide) ?_
  · rw [leastGenerator_11]; decide
  · intro e he; rw [leastGenerator_11]; interval_cases e <;> decide

set_option maxRecDepth 20000 in
/-- The checksum records the sum of logarithms of the chosen representatives. -/
theorem checksum_11 : checksum π₂ 35 2 11 (fun i => (i : ℕ) ≠ 1) = 13 ∧
    ((leastGenerator 11 : ZMod 11) ^ (13 : ℕ)).val = 8 ∧
    representativeProduct π₂ 35 (fun i => squarings 35 2 i) (fun i => (i : ℕ) ≠ 1) % 11 = 8 := by
  refine ⟨?_, ?_, by decide⟩
  · simp only [checksum, checksumWeights_11]; decide
  · rw [leastGenerator_11]; decide

/-- Every checksum in this example satisfies the bound for its CRT prime. -/
theorem checksum_11_le_T (x : Fin (4 * π₂.t) → Bool) :
    checksum π₂ 35 2 11 x ≤ 4 * π₂.t * (11 - 2) := by
  revert x; simp only [checksum, checksumWeights_11]; decide

/-- `𝔽_2^* = {1}`. -/
theorem leastGenerator_2 : leastGenerator 2 = 1 :=
  leastGenerator_eq (by norm_num) (by norm_num) (by rw [Nat.cast_one, orderOf_one])
    (fun g' hg' h => by omega)

/-- At `P = 2` every discrete logarithm is zero. -/
theorem dlog_2 (x : ℕ) : dlog 2 x = 0 := by
  classical
  unfold dlog
  split_ifs with h
  · have := (Nat.find_spec h).1; omega
  · rfl

theorem checksumWeights_2 (c : ZMod (35 ^ 2)) (i : Fin (4 * π₂.t)) :
    checksumWeights {π₂ with P := {2}} 35 c 2 i = 0 := by
  simp [checksumWeights, dlog_2]

set_option maxRecDepth 20000 in
/-- At `P = 2` the initially even square is lifted and both selected products have residue one. -/
theorem checksum_2 :
    (List.range 4).map (squarings 35 36) = [36, 71, 141, 281] ∧
    (List.range 4).map (fun i => representative {2} 35 (squarings 35 36 i)) =
      [1261, 71, 141, 281] ∧
    checksum {π₂ with P := {2}} 35 36 2 (fun i => (i : ℕ) ≠ 1) = 0 ∧
    representativeProduct {π₂ with P := {2}} 35 (fun i => squarings 35 36 i) (fun i => (i : ℕ) ≠ 1) % 2 = 1 ∧
    checksum {π₂ with P := {2}} 35 36 2 (fun i => (i : ℕ) ≠ 0) = 0 ∧
    representativeProduct {π₂ with P := {2}} 35 (fun i => squarings 35 36 i) (fun i => (i : ℕ) ≠ 0) % 2 = 1 := by
  simp only [checksum, checksumWeights_2, zero_mul, Finset.sum_const_zero, true_and]
  decide

/-- For `P = 11`, `Q/P = 13` and the reconstructed residue is `2^13 = 8` modulo `11`. -/
theorem tab_11 : tab π₂ 35 11 13 = 1114 := by
  have hQ : π₂.Q / 11 = 13 := by decide
  have h13 : ((13 : ℕ) : ZMod 11)⁻¹ = 6 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h11 : ((11 : ℕ) : ZMod (35 ^ 2))⁻¹ = 891 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [tab, leastGenerator_11, hQ, h13, h11]; decide

theorem tab_11_check : (11 * 1114) % 1225 = 4 := by norm_num

/-- Mutant: omit the final factor `P⁻¹` modulo `N²`. -/
noncomputable def tabNoPinv (π : TransitionParams) (N P s : ℕ) : ℕ :=
  ((((leastGenerator P : ZMod P) ^ s) * ((π.Q / P : ℕ) : ZMod P)⁻¹).val : ZMod (N ^ 2)).val

theorem mutant_tabNoPinv : tabNoPinv π₂ 35 11 13 ≠ tab π₂ 35 11 13 := by
  have hQ : π₂.Q / 11 = 13 := by decide
  have h13 : ((13 : ℕ) : ZMod 11)⁻¹ = 6 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [tab_11, tabNoPinv, leastGenerator_11, hQ, h13]; decide

/-! ### `β_P` end to end, with CRT primes -/

/-- `π₂` with the checksum bound `T = 14 < ∏_{r∈ℛ} r = 15`. -/
def π₃ : TransitionParams := {π₂ with T := 14, W := fun r => r}

/-- The mask `𝐟_3 = (2)`, `𝐟_5 = (0, 4)` for `π₃`. -/
def f₃ : Mask π₃ := fun r j => if r = 3 then 2 else if (j : ℕ) = 1 then 4 else 0

/-- The bits `𝐱 = (1, 0, 0, 0)` read in `𝔽_r`. -/
def x₃ (r : ℕ) : Fin (4 * π₃.t) → ZMod r := fun i => if (i : ℕ) = 0 then 1 else 0

/-- The bits `𝐱 = (1, 0, 0, 0)`. -/
def xBits₃ : Fin (4 * π₃.t) → Bool := fun i => (i : ℕ) = 0

/-- A public part with zero matrices, so the read equals the centred checksum modulo each field. -/
def pub₃ : TransitionPublic π₃ where
  N := 35
  N' := 35
  A := fun _ _ _ => 0
  y := x₃
  monomials := fun _ => 1

/-- The ciphertext `c = 2` under `N = 35`. -/
def c₃ : ZMod (pub₃.N ^ 2) := 2

def P11 : π₃.P := ⟨11, by decide⟩
def r3 : π₃.R := ⟨3, by decide⟩
def r5 : π₃.R := ⟨5, by decide⟩

/-- The checksum coefficients of `c₃` at `11`: `(1, 2, 4, 8)` (`checksumWeights_11`). -/
theorem checksumWeights_c₃ (i : Fin (4 * π₃.t)) :
    checksumWeights π₃ pub₃.N c₃ 11 i = [1, 2, 4, 8].getD i 0 :=
  checksumWeights_11 i

/-- The checksum of `c = 2` at `P = 11` for `𝐱 = (1, 0, 0, 0)`: `S_11 = ω_{11,0} = 1 ≤ T`. -/
theorem checksum_c₃ : checksum π₃ pub₃.N c₃ 11 xBits₃ = 1 := by
  simp only [checksum, checksumWeights_c₃]; decide

/-- **The residue polynomial evaluates to `β_{r,s}` of the read**: `β_{r,s}(Y)(𝐳) = β_{r,s}(Y(𝐳))` at every
Boolean point (by Möbius inversion). -/
theorem boolEval_residuePoly (π : TransitionParams) (r s : ℕ) (Y : MvPolynomial (Var π) ℤ)
    (z : Var π → Bool) :
    boolEval z (residuePoly π r s Y) = residueValue r s (π.W r) (boolEval z Y) := by
  rw [residuePoly, boolEval_multilinearOf_eq]

/-- The reads at `π₃` both have centred constant one and no coin-dependent part. -/
theorem liftedRead_π₃ (r : ℕ) (hr : r = 3 ∨ r = 5) (u : ReadCoins π₃ r) :
    boolEval (truePoint f₃)
      (liftedRead pub₃ r (fun i => (([1, 2, 4, 8].getD (i : ℕ) 0 : ℕ) : ZMod r)) u) = 1 := by
  rw [boolEval_liftedRead]
  have hsum : ∀ v : Var π₃,
      (if h : v.r = r then liftCoeff r
        (kappa pub₃ r (fun i => (([1, 2, 4, 8].getD (i : ℕ) 0 : ℕ) : ZMod r)) v h) (u v) *
        (if truePoint f₃ v then 1 else 0) else 0) = 0 := by
    intro v
    by_cases h : v.r = r
    · simp [h, kappa, show pub₃.A r = 0 from rfl, liftCoeff]
    · simp [h]
  rw [Finset.sum_eq_zero fun v _ => hsum v, add_zero]
  rcases hr with rfl | rfl <;> decide

theorem decRead_π₃ (coins : DecCoins π₃) (r : π₃.R) :
    boolEval (truePoint f₃) (decRead pub₃ c₃ P11 r coins) = 1 := by
  have hr : (r : ℕ) = 3 ∨ (r : ℕ) = 5 := by
    have := r.2; simpa [π₃, π₂] using this
  unfold decRead
  simp only [show (P11 : ℕ) = 11 from rfl, checksumWeights_c₃]
  exact liftedRead_π₃ r hr (coins P11 r)

theorem decRead_π₃_3 (coins : DecCoins π₃) :
    boolEval (truePoint f₃) (decRead pub₃ c₃ P11 r3 coins) = 1 := decRead_π₃ coins r3

theorem decRead_π₃_5 (coins : DecCoins π₃) :
    boolEval (truePoint f₃) (decRead pub₃ c₃ P11 r5 coins) = 1 := decRead_π₃ coins r5

/-- `ℛ = {3, 5}` as a finite type. -/
theorem univ_R_π₃ : (Finset.univ : Finset π₃.R) = {r3, r5} := by decide

/-- With the two reads equal to one, only the table entry at the actual checksum survives. -/
theorem betaP_π₃ (coins : DecCoins π₃) :
    boolEval (truePoint f₃) (betaP pub₃ c₃ P11 coins) =
      (tab π₃ pub₃.N 11 (checksum π₃ pub₃.N c₃ 11 xBits₃) : ℤ) := by
  rw [checksum_c₃]
  unfold betaP
  simp only [boolEval, map_sum, map_mul, eval_C, map_prod]
  have h := fun (s : ℕ) (r : π₃.R) => boolEval_residuePoly π₃ r (s % r)
    (decRead pub₃ c₃ P11 r coins) (truePoint f₃)
  have h3 := decRead_π₃_3 coins
  have h5 := decRead_π₃_5 coins
  simp only [boolEval] at h h3 h5
  simp only [h, univ_R_π₃, Finset.prod_pair (show r3 ≠ r5 by decide), h3, h5,
    show (P11 : ℕ) = 11 from rfl, show (r3 : ℕ) = 3 from rfl, show (r5 : ℕ) = 5 from rfl,
    show π₃.W 3 = 3 from rfl, show π₃.W 5 = 5 from rfl, show π₃.T = 14 from rfl]
  have key : ∀ s < 15, residueValue 3 (s % 3) 3 1 * residueValue 5 (s % 5) 5 1 =
      if s = 1 then 1 else 0 := by decide
  rw [Finset.sum_eq_single 1]
  · rw [key 1 (by norm_num), ite_eq_left rfl, mul_one]
  · intro s hs hne
    rw [key s (Finset.mem_range.mp hs), ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h

/-! ### The constant `[Q^{-1}]_{N²}` of the decryption polynomial -/

/-- `Q = 11 · 13 = 143` at `π₃`. -/
theorem Q_π₃ : π₃.Q = 143 := by decide

/-- `[143^{-1}]_{35²} = 257` (`143 · 257 = 36751 = 30 · 1225 + 1`), and `[143^{-1}]_{35} = 12`
(`143 ≡ 3`, `3 · 12 = 36`). -/
theorem inv_Q_π₃ : (((π₃.Q : ℕ) : ZMod (35 ^ 2))⁻¹).val = 257 ∧
    (((π₃.Q : ℕ) : ZMod 35)⁻¹).val = 12 := by
  rw [Q_π₃]
  refine ⟨?_, ?_⟩
  · rw [ZMod.inv_eq_of_mul_eq_one _ _ 257 (by decide)]; rfl
  · rw [ZMod.inv_eq_of_mul_eq_one _ _ 12 (by decide)]; rfl

/-- The constant in the expansion is the inverse computed modulo `N²`. -/
theorem decPoly_π₃ (c : ZMod (pub₃.N ^ 2)) (coins : DecCoins π₃) :
    decPoly pub₃ c coins = (∑ P : π₃.P, betaP pub₃ c P coins) - C 257 := by
  unfold decPoly
  rw [show (((π₃.Q : ℕ) : ZMod (pub₃.N ^ 2))⁻¹).val = 257 from inv_Q_π₃.1]
  rfl

/-- Expanding a constant on a dictionary keeps only the empty term. -/
theorem dictionaryPoly_const (π : TransitionParams) (a : ℤ) :
    dictionaryPoly π (fun _ => a) = C a := by
  unfold dictionaryPoly
  rw [Finset.sum_eq_single ∅]
  · simp [mobiusCoeff, monomialOf]
  · intro I _ hI
    have hzero : mobiusCoeff (fun _ : Var π → Bool => a) I = 0 := by
      rw [mobiusCoeff, ← Finset.sum_mul]
      have key : ∀ J ∈ I.powerset, (-1 : ℤ) ^ (I \ J).card = (-1) ^ I.card * (-1) ^ J.card := by
        intro J hJ
        have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
        rw [← hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
      simp [hI]
    simp [hzero]
  · intro h
    exact (h (by simp [dictionary])).elim

/-! ### The whole decryption polynomial at `c = 1`, with both CRT primes

At `π₃` and `c = 1` (gate 1a external audit, group 2, example 4): every squaring is `1`, so both
checksum vectors vanish and every lifted read is the zero polynomial; of the `T + 1 = 15` terms of
each `β_P` only `s = 0` survives (`s ≡ 0` modulo `3` and `5`, and `s ≤ 14`), so `β_P = tab_P(0)`.
With `X̂_P(0) = 1`: `tab_11(0) = [[13^{-1}]_11 · 11^{-1}]_{35²} = [6 · 891] = 446` and
`tab_13(0) = [[11^{-1}]_13 · 13^{-1}]_{35²} = [6 · 377] = 1037`. So
`Φ_1 = 446 + 1037 - 257 = 1226 = 1 + 35²` at every point: the CRT sum `13 · 6 + 11 · 6 = 144` is
`X + kQ` with `X = 1` and the carry `k = 1`, and `Φ_1 ≡ N μ + k = 1` (`μ = 0`) with the winding
`l = 1` (`lem:bounded-lift`). This evaluates `decPoly` with two primes and a nonzero carry. -/

/-- The second CRT prime of `π₃`. -/
def P13 : π₃.P := ⟨13, by decide⟩

/-- `dlog_P(1) = 0`. -/
theorem dlog_one {P : ℕ} (hP : 1 < P) : dlog P 1 = 0 :=
  dlog_eq (by omega) (by simp) (fun h => by have := Nat.le_of_dvd one_pos h; omega)
    (fun e' he' => absurd he' (Nat.not_lt_zero _))

/-- At `c = 1` every checksum coefficient is `0`: the squarings are `1`, `P ∤ 1`, `dlog_P(1) = 0`. -/
theorem checksumWeights_c_one {P : ℕ} (hP : 1 < P) (i : Fin (4 * π₃.t)) :
    checksumWeights π₃ pub₃.N 1 P i = 0 := by
  have hsq : squarings pub₃.N 1 i = 1 := by
    have : ∀ j : Fin 4, squarings 35 1 j = 1 := by decide
    exact this i
  rw [checksumWeights, hsq]
  have hrep : representative π₃.P pub₃.N 1 = 1 := by decide
  rw [hrep, dlog_one hP]

theorem one_lt_of_mem_P (P : π₃.P) : 1 < (P : ℕ) := by
  have := P.2
  simp only [π₃, π₂, Finset.mem_insert, Finset.mem_singleton] at this
  omega

/-- At `c = 1` every read `Y_{P,r}` is `0` at every Boolean point, whatever the coins. -/
theorem boolEval_decRead_one (P : π₃.P) (r : π₃.R) (coins : DecCoins π₃) (z : Var π₃ → Bool) :
    boolEval z (decRead pub₃ 1 P r coins) = 0 := by
  have hω : (fun i => ((checksumWeights π₃ pub₃.N 1 P i : ℕ) : ZMod r)) = 0 :=
    funext fun i => by simp [checksumWeights_c_one (one_lt_of_mem_P P)]
  unfold decRead
  rw [hω, boolEval_liftedRead]
  simp [kappa, liftCoeff]

/-- At `c = 1`, `β_P = tab_P(0)` at every Boolean point. -/
theorem boolEval_betaP_one (P : π₃.P) (coins : DecCoins π₃) (z : Var π₃ → Bool) :
    boolEval z (betaP pub₃ 1 P coins) = (tab π₃ pub₃.N P 0 : ℤ) := by
  unfold betaP
  simp only [boolEval, map_sum, map_mul, eval_C, map_prod]
  have h := fun (s : ℕ) (r : π₃.R) => boolEval_residuePoly π₃ r (s % r)
    (decRead pub₃ 1 P r coins) z
  have h0 := fun r => boolEval_decRead_one P r coins z
  simp only [boolEval] at h h0
  simp only [h, h0, univ_R_π₃, Finset.prod_pair (show r3 ≠ r5 by decide),
    show (r3 : ℕ) = 3 from rfl, show (r5 : ℕ) = 5 from rfl,
    show π₃.W 3 = 3 from rfl, show π₃.W 5 = 5 from rfl, show π₃.T = 14 from rfl]
  have key : ∀ s < 15, residueValue 3 (s % 3) 3 0 * residueValue 5 (s % 5) 5 0 =
      if s = 0 then 1 else 0 := by decide
  rw [Finset.sum_eq_single 0]
  · rw [key 0 (by norm_num), ite_eq_left rfl, mul_one]
  · intro s hs hne
    rw [key s (Finset.mem_range.mp hs), ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by norm_num)) h

/-- `tab_11(0) = 446` and `tab_13(0) = 1037` under `35` (`Q = 143`). -/
theorem tab_π₃_zero : tab π₃ 35 11 0 = 446 ∧ tab π₃ 35 13 0 = 1037 := by
  have hQ11 : π₃.Q / 11 = 13 := by decide
  have hQ13 : π₃.Q / 13 = 11 := by decide
  have h13 : ((13 : ℕ) : ZMod 11)⁻¹ = 6 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h11' : ((11 : ℕ) : ZMod 13)⁻¹ = 6 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h11 : ((11 : ℕ) : ZMod (35 ^ 2))⁻¹ = 891 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h13' : ((13 : ℕ) : ZMod (35 ^ 2))⁻¹ = 377 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  refine ⟨?_, ?_⟩
  · rw [tab, pow_zero, hQ11, h13, h11]; decide
  · rw [tab, pow_zero, hQ13, h11', h13']; decide

/-- `𝒫 = {11, 13}` as a finite type. -/
theorem univ_P_π₃ : (Finset.univ : Finset π₃.P) = {P11, P13} := by decide

/-- **`Φ_1 = 1226 = 1 + 35²` at every Boolean point and for all coins** (the two-prime sum, the
subtracted inverse `257`, the carry `k = 1` and the winding `l = 1`; see above). A `decPoly` that
dropped a prime, subtracted the inverse once per prime or used the inverse modulo `N` would give
`446 - 257`, `1483 - 514` or `1483 - 12`. -/
theorem decPoly_π₃_one (coins : DecCoins π₃) (z : Var π₃ → Bool) :
    boolEval z (decPoly pub₃ 1 coins) = 1226 := by
  have h11 := boolEval_betaP_one P11 coins z
  have h13 := boolEval_betaP_one P13 coins z
  rw [show (P11 : ℕ) = 11 from rfl, show tab π₃ pub₃.N 11 0 = 446 from tab_π₃_zero.1] at h11
  rw [show (P13 : ℕ) = 13 from rfl, show tab π₃ pub₃.N 13 0 = 1037 from tab_π₃_zero.2] at h13
  rw [decPoly_π₃]
  simp only [boolEval] at h11 h13 ⊢
  rw [map_sub, map_sum, univ_P_π₃, Finset.sum_pair (show P11 ≠ P13 by decide), h11, h13, eval_C]
  norm_num

/-! ### Admissible parameters at `t = 64` and `t = 128` -/

open Finset in
/-- An interval of odd CRT primes, with each prime larger than the interval's prime count. -/
def witnessPrimes : Finset ℕ := (Ioc (2 ^ 20) (3 * 2 ^ 20)).filter Nat.Prime

def R128 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

def π128 : TransitionParams where
  t := 128
  Kstar := 3 * 2 ^ 20
  T := 4 * 128 * (3 * 2 ^ 20)
  w := fun _ => 1
  P := witnessPrimes
  R := R128
  d := fun _ => 1
  W := fun r => (r - 1) / 2

def πAdm : TransitionParams := {π128 with t := 64, T := 4 * 64 * (3 * 2 ^ 20)}

/-- The representative search uses the actual count of CRT primes. -/
theorem admissible_prime_count (π : TransitionParams) (h : π.Admissible) (P : ℕ) (hp : P ∈ π.P) :
    π.K < P := by
  with_reducible exact h.K_lt_P P hp

open Finset in
private theorem odd_primes_card (a : ℕ) (ha : 2 ≤ a) (ha0 : a % 2 = 0) :
    ((Ioc a (3 * a)).filter Nat.Prime).card ≤ a := by
  have hodd {p : ℕ} (hp : p ∈ (Ioc a (3 * a)).filter Nat.Prime) : p % 2 = 1 := by
    have hm := mem_filter.mp hp
    have hlo := (mem_Ioc.mp hm.1).1
    exact Nat.odd_iff.mp (hm.2.odd_of_ne_two (by omega))
  refine (card_le_card_of_injOn (fun p => p / 2) (s := (Ioc a (3 * a)).filter Nat.Prime)
    (t := Ico (a / 2) (3 * a / 2)) ?_ ?_).trans ?_
  · intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    have e : p % 2 = 1 := hodd hp
    apply mem_Ico.mpr
    change a / 2 ≤ p / 2 ∧ p / 2 < 3 * a / 2
    omega
  · intro p hp q hq h
    have e := hodd hp
    have e' := hodd hq
    dsimp at h
    omega
  · rw [Nat.card_Ico]; omega

theorem witnessPrimes_card : witnessPrimes.card ≤ 2 ^ 20 :=
  odd_primes_card _ (by decide) (by decide)

open Finset in
private theorem primorial_interval {a n : ℕ} (ha : a ≤ n) :
    primorial n = primorial a * ∏ p ∈ (Ioc a n).filter Nat.Prime, p := by
  unfold primorial
  rw [← prod_union]
  · apply congrArg (fun s : Finset ℕ => ∏ p ∈ s, p)
    ext p
    simp only [mem_union, mem_filter, mem_range, mem_Ioc]
    by_cases hp : p.Prime
    · simp [hp]; omega
    · simp [hp]
  · rw [disjoint_left]
    intro p hp hq
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega

open Finset in
theorem witnessPrimes_product : 2 ^ 300000 < ∏ p ∈ witnessPrimes, p := by
  let a : ℕ := 2 ^ 20
  let n : ℕ := 3 * a
  have hsplit : primorial n = primorial a * ∏ p ∈ witnessPrimes, p :=
    primorial_interval (by omega)
  have h := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  have hA : Real.log (primorial a) ≤ 2 * a * Real.log 2 := by
    have h₀ : (0 : ℝ) < primorial a := by exact_mod_cast primorial_pos _
    have h₁ : (primorial a : ℝ) ≤ (4 : ℝ) ^ a := by exact_mod_cast primorial_le_four_pow a
    calc Real.log (primorial a) ≤ Real.log ((4 : ℝ) ^ a) := Real.log_le_log h₀ h₁
      _ = 2 * a * Real.log 2 := by
        rw [Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; ring
  have hlo : (0 : ℝ) < ((∏ p ∈ witnessPrimes, p : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos (s := witnessPrimes) (f := id)
      (fun _ hp => (mem_filter.mp hp).2.pos))
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 ^ 11 := by rw [Real.sqrt_le_left (by positivity)]; norm_num [n, a]
  have hlog : Real.log (n : ℝ) ≤ 22 * Real.log 2 := by
    rw [← show Real.log ((2 : ℝ) ^ (22 : ℕ)) = 22 * Real.log 2 by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by norm_num [n, a])
  have hlog' : Real.log ((n : ℝ) + 1) ≤ 22 * Real.log 2 := by
    rw [← show Real.log ((2 : ℝ) ^ (22 : ℕ)) = 22 * Real.log 2 by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by norm_num [n, a])
  have hpos : (primorial a : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos a).ne'
  have hlogprod : Real.log ((primorial n : ℕ) : ℝ) =
      Real.log (primorial a) + Real.log ((∏ p ∈ witnessPrimes, p : ℕ) : ℝ) := by
    rw [hsplit, Nat.cast_mul]
    exact Real.log_mul hpos hlo.ne'
  rw [hlogprod] at h
  have hl2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * 2 ^ 11 * (22 * Real.log 2) := by
    have hn1 : (1 : ℝ) ≤ n := by norm_num [n, a]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlog
      (Real.log_nonneg hn1) (by positivity)
  have hh : Real.log ((2 : ℝ) ^ (300000 : ℕ)) < Real.log ((∏ p ∈ witnessPrimes, p : ℕ) : ℝ) := by
    rw [Real.log_pow]
    norm_num only [a, n, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] at hA h he hlog' ⊢
    linarith
  have hpow : (2 : ℝ) ^ (300000 : ℕ) < (∏ p ∈ witnessPrimes, p : ℕ) :=
    (Real.log_lt_log_iff (by positivity) hlo).mp hh
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
  exact hpow

private theorem admissible_witness (t : ℕ) (ht : 64 ≤ t) (ht' : t ≤ 128) :
    ({π128 with t := t, T := 4 * t * (3 * 2 ^ 20)}).Admissible where
  nonempty_P := by
    refine ⟨1048583, ?_⟩
    simp only [π128, witnessPrimes, Finset.mem_filter, Finset.mem_Ioc]
    norm_num
  prime_P := fun _ h => (Finset.mem_filter.mp h).2
  oddPrime_R := by
    intro r hr
    simp only [π128, R128, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  t_ge := ht
  K_lt_P := by
    intro P h
    exact witnessPrimes_card.trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
  le_Kstar := fun _ h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2
  Kstar_lt := by
    change 3 * 2 ^ 20 < 2 ^ (t - 1)
    exact (by decide : 3 * 2 ^ 20 < 2 ^ 22).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  Q_gt := by
    change TransitionParams.crtProductBound t (3 * 2 ^ 20) < ∏ p ∈ witnessPrimes, p
    apply lt_of_le_of_lt _ witnessPrimes_product
    apply Nat.pow_le_pow_right (by decide)
    have e : Nat.clog 2 (3 * 2 ^ 20 + 1) = 22 := by decide
    rw [e]
    calc 4 * t * (4 * t + 22) ≤ 4 * 128 * (4 * 128 + 22) := by gcongr
      _ ≤ 300000 := by decide
  T_ge := by
    intro P hp
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _ |>.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  T_lt := by
    change 4 * t * (3 * 2 ^ 20) < ∏ r ∈ R128, r
    calc 4 * t * (3 * 2 ^ 20) ≤ 4 * 128 * (3 * 2 ^ 20) := by gcongr
      _ < _ := by decide
  d_pos := fun _ _ => le_rfl
  W_ge := fun _ _ => le_rfl
  w_pos := fun _ _ => le_rfl

theorem admissible_exists : πAdm.Admissible := admissible_witness 64 (by decide) (by decide)

theorem admissible128 : π128.Admissible := admissible_witness 128 (by decide) (by decide)

/-- `π128` admits a valid key. The source and target moduli coincide. The zero mask makes only the
empty monomial true, and randomizer `1` gives the ciphertexts `1 + N` for it and `1` otherwise. -/
theorem admissible_valid_key128 : π128.Admissible ∧ ∃ key : TransitionKey π128, key.Valid := by
  classical
  let N := Sanity.Moduli.q₁ * Sanity.Moduli.q₂
  have hmod : IsModulus 128 N := Sanity.Moduli.isModulus_128
  have hN : 1 < N := (Lib.Paillier.one_lt_and_odd_of_isModulus (by decide) hmod).1
  have : NeZero N := ⟨by omega⟩
  have hcop := Lib.Paillier.coprime_totient_of_isModulus (by decide) hmod
  let mask : Mask π128 := fun _ _ => 0
  let pub : TransitionPublic π128 :=
    { N := N
      N' := N
      A := fun _ => 0
      y := fun _ i => if exponentBits π128 N i then 1 else 0
      monomials := fun I => if I = ∅ then 1 + N else 1 }
  have hunit : IsUnit ((1 + N : ℕ) : ZMod (N ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by decide), Nat.coprime_add_self_left]
    exact Nat.coprime_one_left N
  have hplaintextOne : plaintext N ((1 + N : ℕ) : ZMod (N ^ 2)) = 1 := by
    rw [← hunit.unit_spec]
    exact Lib.Paillier.plaintext_eq_of_isPlaintext hcop ⟨hN, 1, isUnit_one, by
      simp only [IsUnit.unit_spec, Nat.cast_add, Nat.cast_one, pow_one, one_pow, mul_one]⟩
  have hplaintextZero : plaintext N (1 : ZMod (N ^ 2)) = 0 := by
    change plaintext N ((1 : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) = 0
    exact Lib.Paillier.plaintext_eq_of_isPlaintext hcop ⟨by omega, 1, isUnit_one, by
      simp only [Units.val_one, pow_zero, one_pow, mul_one]⟩
  have hfalse (v : Var π128) : truePoint mask v = false := by
    have ha : 0 < v.a ∧ v.a < v.r := (TransitionParams.mem_varSet.mp v.2).2.2
    have hne : (v.a : ZMod v.r) ≠ 0 := by
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha.2, ZMod.val_zero] at hval
      exact ha.1.ne' hval
    simp [truePoint, mask, hne.symm]
  refine ⟨admissible128, ⟨⟨pub, mask⟩, ?_⟩⟩
  refine ⟨hmod, hmod, ?_, ?_, ?_, ?_⟩
  · intro r _
    simp [weight, mask]
  · intro r _
    simp [pub, mask]
  · intro I _
    change IsUnit (((if I = ∅ then 1 + N else 1 : ℕ) : ZMod (N ^ 2)))
    split_ifs
    · exact hunit
    · simp
  · intro I _
    change plaintext N (((if I = ∅ then 1 + N else 1 : ℕ) : ZMod (N ^ 2))) =
      if ∀ v ∈ I, truePoint mask v then 1 else 0
    simp only [hfalse, Bool.false_eq_true, imp_false, ← Finset.eq_empty_iff_forall_notMem]
    split_ifs
    · exact hplaintextOne
    · simpa using hplaintextZero

set_option maxRecDepth 20000 in
/-- `V = Σ_{r∈ℛ} (r - 1) = 184` at `π128`. -/
theorem numVars128 : numVars π128 = 184 := by
  rw [numVars, Fintype.card_coe]; decide

/-- Bounding by all sets of indicators is enough for the numerical recurrence check. -/
theorem numMonomials128 : numMonomials π128 ≤ 2 ^ 184 := by
  calc
    numMonomials π128 ≤ ((Finset.univ : Finset (Finset (Var π128)))).card :=
      Finset.card_le_card (Finset.subset_univ (dictionary π128))
    _ = 2 ^ 184 := by rw [Finset.card_univ, Fintype.card_finset, ← numVars, numVars128]

end LevelledHE.Sanity.Transition

end
