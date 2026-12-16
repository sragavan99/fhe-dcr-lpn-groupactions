module

public import LevelledHE.Lib.GInfraAlt.BinaryMobius

/-! # Support and parity of the computed gate expansion -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib G MvPolynomial
open scoped BigOperators

private def gateSlot (p : Grid) : GateVariable p ≃ Fin p.W :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin p.c))).prodCongr
    (Equiv.refl (Fin p.r × Fin p.uBits)) |>.trans
    ((Equiv.prodAssoc (Fin 2 × Fin p.c) (Fin p.r) (Fin p.uBits)).symm) |>.trans
    (((finProdFinEquiv (m := 2) (n := p.c)).prodCongr (Equiv.refl (Fin p.r))).prodCongr
      (Equiv.refl (Fin p.uBits))) |>.trans
    ((finProdFinEquiv (m := 2 * p.c) (n := p.r)).prodCongr (Equiv.refl (Fin p.uBits))) |>.trans
    (finProdFinEquiv (m := (2 * p.c) * p.r) (n := p.uBits))

private theorem gateSlot_val (p : Grid) (v : GateVariable p) : (gateSlot p v).val = v.index := by
  rcases v with ⟨⟨side, i⟩, j, k⟩
  have hside : (finTwoEquiv.symm side).val = P2.bitNat side := by cases side <;> rfl
  change k.val + p.uBits * (j.val + p.r * (i.val + p.c * (finTwoEquiv.symm side).val)) =
    ((P2.bitNat side * p.c + i.val) * p.r + j.val) * p.uBits + k.val
  rw [hside]
  ring

private theorem mem_gateVariables (p : Grid) (v : GateVariable p) : v ∈ gateVariables p := by
  rcases v with ⟨⟨side, i⟩, j, k⟩
  cases side <;> simp [gateVariables]

private theorem length_gateVariables (p : Grid) : (gateVariables p).length = p.W := by
  simp [gateVariables, Grid.W, Nat.mul_assoc, two_mul, Nat.add_mul]

private theorem nodup_gateVariables (p : Grid) : (gateVariables p).Nodup := by
  change ((gateVariables p : List (GateVariable p)) : Multiset (GateVariable p)).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  have hall : (gateVariables p).toFinset = Finset.univ := by ext v; simp [mem_gateVariables]
  change (gateVariables p).toFinset.card = (gateVariables p).length
  rw [hall, length_gateVariables, Finset.card_univ, Fintype.card_congr (gateSlot p), Fintype.card_fin]

private def termFor (p : Grid) (m : ℕ) : List (GateVariable p) :=
  (gateVariables p).filter (fun v => m.testBit v.index)

private theorem termFor_toFinset (p : Grid) (m : ℕ) :
    (termFor p m).toFinset = maskSupport (gateSlot p) m := by
  ext v
  simp only [termFor, List.mem_toFinset, List.mem_filter, mem_gateVariables, true_and,
    maskSupport, Finset.mem_filter, Finset.mem_univ, gateSlot_val]

private def truthAt (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) (m : ℕ) : Bool :=
  gateFormalRead F left right (fun v => m.testBit v.index)

private theorem truthAt_eq_sum (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (P : MvPolynomial (GateVariable p) (ZMod 2))
    (hP : ∀ assign, boolEval assign P = gateBitScalar (gateFormalRead F left right assign)) (m : ℕ) :
    gateBitScalar (truthAt p F left right m) =
      ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, gateBitScalar (m.testBit (gateSlot p i).val) := by
  simp only [truthAt, gateSlot_val, ← hP, boolEval_eq_sum_support_products]

private theorem termFor_injective (p : Grid) :
    Function.Injective (fun m : Fin (2 ^ p.W) => termFor p m.val) := by
  intro m n h
  exact maskSupport_injective (gateSlot p) <| by
    simpa only [termFor_toFinset] using congrArg List.toFinset h

private theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem expansion_nodup (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    (gateExpansion p F left right).Nodup := by
  unfold gateExpansion
  rw [range_eq_map_finRange, List.filterMap_map]
  apply List.Nodup.filterMap
  · intro m n term hm hn
    simp only [Function.comp_apply] at hm hn
    split at hm <;> split at hn <;> simp only [Option.mem_def, Option.some.injEq,
      reduceCtorEq] at hm hn
    exact termFor_injective p (hm.trans hn.symm)
  · exact List.nodup_finRange _

/-- Reading the Boolean product of a listed monomial is its square-free product in `ZMod 2`. -/
private theorem termFor_product (p : Grid) (m : ℕ) (assign : GateVariable p → Bool) :
    gateBitScalar ((termFor p m).all assign) =
      ∏ i ∈ maskSupport (gateSlot p) m, gateBitScalar (assign i) := by
  have hnodup : (termFor p m).Nodup := (nodup_gateVariables p).filter _
  rw [← termFor_toFinset, List.prod_toFinset (fun i => gateBitScalar (assign i)) hnodup]
  have h (l : List (GateVariable p)) :
      gateBitScalar (l.all assign) = (l.map (gateBitScalar ∘ assign)).prod := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.all_cons, List.map_cons, List.prod_cons, Function.comp_apply, ← ih]
      cases assign x <;> cases l.all assign <;> rfl
  exact h _

private theorem expansion_count (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (assign : GateVariable p → Bool) :
    ((gateExpansion p F left right).countP (fun term => term.all assign) : ZMod 2) =
      ∑ m : Fin (2 ^ p.W), gateBitScalar ((binaryMobius p.W (truthAt p F left right))[m.val]?.getD false) *
        ∏ i ∈ maskSupport (gateSlot p) m.val, gateBitScalar (assign i) := by
  let coeff (m : ℕ) := (binaryMobius p.W (truthAt p F left right))[m]?.getD false
  let select (m : ℕ) := if coeff m then some (termFor p m) else none
  let weight (m : ℕ) := gateBitScalar (coeff m) *
    ∏ i ∈ maskSupport (gateSlot p) m, gateBitScalar (assign i)
  have h (pool : List ℕ) :
      ((pool.filterMap select).countP (fun term => term.all assign) : ZMod 2) =
        (pool.map weight).sum := by
    induction pool with
    | nil => simp
    | cons m pool ih =>
      cases hc : coeff m with
      | false => simp [select, weight, hc, gateBitScalar, ih]
      | true =>
        have hselect : select m = some (termFor p m) := by simp [select, hc]
        have hweight : weight m = gateBitScalar ((termFor p m).all assign) := by
          dsimp only [weight]
          rw [hc, show gateBitScalar true = 1 from rfl, one_mul, termFor_product]
        simp only [List.filterMap_cons, hselect, List.countP_cons, List.map_cons, List.sum_cons, hweight]
        cases (termFor p m).all assign <;> simp [gateBitScalar, ih, add_comm]
  change (((List.range (2 ^ p.W)).filterMap select).countP _ : ZMod 2) = _
  rw [h]
  rw [range_eq_map_finRange, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

private theorem expansion_term_degree (p : Grid) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (term : List (GateVariable p))
    (hterm : term ∈ gateExpansion p F left right)
    (P : MvPolynomial (GateVariable p) (ZMod 2)) (hdeg : P.totalDegree ≤ p.c * p.U)
    (hP : ∀ assign, boolEval assign P = gateBitScalar (gateFormalRead F left right assign)) :
    term.Nodup ∧ term.length ≤ p.c * p.U := by
  obtain ⟨m, hm, hsome⟩ := List.mem_filterMap.mp hterm
  have hb : m < 2 ^ p.W := List.mem_range.mp hm
  have hselect : (if (binaryMobius p.W (truthAt p F left right))[m]?.getD false
      then some (termFor p m) else none) = some term := hsome
  split at hselect
  next hc =>
    obtain rfl := Option.some.inj hselect
    have hn : (termFor p m).Nodup := (nodup_gateVariables p).filter _
    refine ⟨hn, ?_⟩
    have hcoef := binaryMobius_eq_sum_support (gateSlot p) P.support (fun d => d.support)
      P.coeff (truthAt p F left right) (fun m _ => truthAt_eq_sum p F left right P hP m) hb
    have hsome : ∃ d ∈ P.support, maskSupport (gateSlot p) m = d.support := by
      by_contra! h
      have hzero : (∑ d ∈ P.support, if maskSupport (gateSlot p) m = d.support then P.coeff d else 0) = 0 :=
        Finset.sum_eq_zero (fun d hd => ite_eq_right (h d hd))
      simp only [hc, gateBitScalar, ite_true, hzero, one_ne_zero] at hcoef
    obtain ⟨d, hd, he⟩ := hsome
    rw [← List.toFinset_card_of_nodup hn, termFor_toFinset, he]
    calc
      _ = ∑ i ∈ d.support, 1 := by simp
      _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum (fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      _ ≤ P.totalDegree := le_totalDegree hd
      _ ≤ _ := hdeg
  next _ => contradiction

private theorem gateBitScalar_eq_cast (b : Bool) : gateBitScalar b = (P2.bitNat b : ZMod 2) := by
  cases b <;> rfl

private theorem winding_of_parity {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    ∃ winding : ℤ, (a : ℚ) / 2 - (b : ℚ) / 2 = winding := by
  have hmod : a % 2 = b % 2 := (ZMod.natCast_eq_natCast_iff a b 2).mp h
  let w : ℤ := ((a : ℤ) - b) / 2
  have hw : (a : ℤ) - b = 2 * w := by dsimp [w]; omega
  have hrat : (a : ℚ) - b = 2 * (w : ℚ) := by exact_mod_cast hw
  exact ⟨w, by linarith⟩

/-- The algebraic first conjunct of `lem_g_expand`, including the parity of the computed support. -/
theorem gateExpansion_algebraic :
    ∀ (p : Grid), 1 ≤ p.b →
    ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      let expansion := gateExpansion p F left right
      (gateVariables p).Nodup ∧ (gateVariables p).length = p.W ∧
      expansion.Nodup ∧ expansion.length ≤ 2 ^ p.W ∧
      (∀ term ∈ expansion, term.Nodup ∧ term.length ≤ p.c * p.U) ∧
      (∀ (actor : ℕ) (v : GateVariable p),
        gateVariableValue left right actor v =
          ((gateLaneAt left right v.1).predicate v.2.1 v.2.2).eval actor) ∧
      ∀ (actor : ℕ), actor < 2 ^ p.b →
        let terms := expansion.countP fun term => term.all (gateVariableValue left right actor)
        ∃ winding : ℤ,
          (P2.bitNat (gateRead F left right actor) : ℚ) / 2 - (terms : ℚ) / 2 = winding := by
  intro p hp F left right
  obtain ⟨P, hdeg, hP⟩ := gateFormalRead_polynomial p hp F left right
  refine ⟨nodup_gateVariables p, length_gateVariables p, expansion_nodup p F left right,
    ?_, fun term hterm => expansion_term_degree p F left right term hterm P hdeg hP,
    gateVariableValue_eq_predicate left right, ?_⟩
  · unfold gateExpansion
    exact (List.length_filterMap_le _ _).trans_eq List.length_range
  · intro actor _
    apply winding_of_parity
    symm
    rw [expansion_count, binaryMobius_sum_products (gateSlot p) P.support (fun d => d.support)
      P.coeff (truthAt p F left right) (fun m _ => truthAt_eq_sum p F left right P hP m),
      ← boolEval_eq_sum_support_products, hP, gateFormalRead_actor, gateBitScalar_eq_cast]

end LevelledHE.Lib.GInfraAlt
end
