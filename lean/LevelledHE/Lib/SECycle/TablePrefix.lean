module

public import LevelledHE.Lib.SECycle.ShiftLaw
public import LevelledHE.Lib.SECycle.Wiring
public import LevelledHE.Lib.FHE.CycleSecurity
import CslibFrontier.Foundations.Data.List.SortedCount
import Mathlib.Data.List.Sort
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter ComputableInPolyTime
open Cslib.Encoding (undelimit dropDelimited)

set_option linter.style.haveILetI false in
private theorem monomialDictionaryList_prefix (n : ℕ) {d e : ℕ} (hde : d ≤ e) :
    (P2.monomialDictionaryList n d).IsPrefix (P2.monomialDictionaryList n e) := by
  let order : LinearOrder (Finset (Fin n)) := LinearOrder.lift'
    (fun I => (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin n))) (by
      intro I K h
      simpa using congrArg (fun u : ℕ ×ₗ List (Fin n) => (ofLex u).2.toFinset) h)
  letI : LinearOrder (Finset (Fin n)) := order
  letI : LE (Finset (Fin n)) := order.toLE
  let small := (P2.monomialDictionary n d).sort order.le
  let large := (P2.monomialDictionary n e).sort order.le
  let keep := fun I : Finset (Fin n) => decide (I.card ≤ d)
  change small.IsPrefix large
  have hs : small.Pairwise order.le := Finset.pairwise_sort _ _
  have hl : large.Pairwise order.le := Finset.pairwise_sort _ _
  have hperm : small.Perm (large.filter keep) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
    intro m
    simp only [keep, List.mem_filter, Finset.mem_sort, Lib.GRead.mem_monomialDictionary,
      decide_eq_true_eq]
    exact ⟨fun h => ⟨h.trans hde, h⟩, And.right⟩
  have heq : small = large.filter keep := List.Perm.eq_of_pairwise (fun _ _ _ _ => order.le_antisymm _ _) hs (hl.filter _) hperm
  have hmon : large.Pairwise fun x y => keep y → keep x := hl.imp fun h hkeep => by
    have hc : _ ≤ _ := (Prod.Lex.le_iff.mp h).elim le_of_lt fun h => h.1.le
    exact decide_eq_true_eq.mpr (hc.trans (decide_eq_true_eq.mp hkeep))
  rw [heq, hmon.filter_eq_takeWhile]
  exact List.takeWhile_prefix keep

/-- The size-first dictionary order makes every smaller-degree dictionary a prefix. -/
theorem dictionaryList_degree_prefix (π : SE.TransitionParams) {d e : ℕ} (hde : d ≤ e) :
    (SE.dictionaryList { π with d := d }).IsPrefix (SE.dictionaryList { π with d := e }) :=
  monomialDictionaryList_prefix π.ell hde

theorem dictionaryList_take_degree (π : SE.TransitionParams) {e : ℕ} (he : π.d ≤ e) :
    (SE.dictionaryList { π with d := e }).take (SE.numMonomials π) = SE.dictionaryList π := by
  have hp : (SE.dictionaryList π).IsPrefix (SE.dictionaryList { π with d := e }) :=
    dictionaryList_degree_prefix π he
  simpa only [length_dictionaryList] using (List.prefix_iff_eq_take.mp hp).symm

private theorem pmf_mapM_take_prefix {α β : Type} (xs ys : List α) (f : α → PMF β) :
    ((xs ++ ys).mapM f).map (List.take xs.length) = xs.mapM f := by
  induction xs with
  | nil => exact PMF.map_const _ _
  | cons x xs ih =>
    simp only [List.cons_append, List.mapM_cons, List.length_cons, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, List.take_succ_cons]
    apply congrArg (PMF.bind (f x))
    funext b
    simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using congrArg (PMF.map (List.cons b)) ih

/-- Deleting the suffix of the table commutes with independent sampling of each row. -/
theorem sampleTable_map_take_degree (π : SE.TransitionParams) {e : ℕ} (he : π.d ≤ e)
    (N g h x : ℕ) (ρ : PMF ℕ) :
    (SE.sampleTable { π with d := e } N g h x ρ).map (List.take (SE.numMonomials π)) =
      SE.sampleTable π N g h x ρ := by
  have hp : (SE.dictionaryList π).IsPrefix (SE.dictionaryList { π with d := e }) :=
    dictionaryList_degree_prefix π he
  obtain ⟨tail, htail⟩ := hp
  unfold SE.sampleTable
  rw [← length_dictionaryList, ← htail]
  exact pmf_mapM_take_prefix (SE.dictionaryList π) tail _

def truncateTableWord (t J J' : ℕ) (w : List Bool) : List Bool :=
  w.take (12 * t + 8 * t * J) ++ w.drop (12 * t + 8 * t * J')

theorem fixedWiring_truncateTableWord {t J J' : ℕ} (hJ : J ≤ J') :
    SE.IsFixedWiring (SE.keyCycleViewWidth t J') (SE.keyCycleViewWidth t J) (truncateTableWord t J J') := by
  let width := SE.keyCycleViewWidth t J'
  have hb := Nat.mul_le_mul_left (8 * t) hJ
  have hk : 12 * t + 8 * t * J ≤ width := by unfold width SE.keyCycleViewWidth; omega
  have ha := fixedWiring_append (fixedWiring_take width (12 * t + 8 * t * J) hk)
    (fixedWiring_drop width (12 * t + 8 * t * J'))
  convert ha using 1
  · unfold width SE.keyCycleViewWidth
    omega
  · rfl

private theorem encKeyCycleView_truncateTableWord {t J J' : ℕ} {v : SE.KeyCycleView}
    (hJ : J ≤ J') (hv : v.table.length = J') :
    truncateTableWord t J J' (SE.encKeyCycleView t v) =
      SE.encKeyCycleView t { v with table := v.table.take J } := by
  let pub := SE.publicResiduesWord t v.publicData
  let pre := (v.table.take J).flatMap (SE.pairWord t)
  let tail := (v.table.drop J).flatMap (SE.pairWord t)
  let c := SE.pairWord t v.challenge
  have hp : (pub ++ pre).length = 12 * t + 8 * t * J := by
    simp only [pub, pre, List.length_append, length_publicResiduesWord, length_tableWord, List.length_take, hv,
      min_eq_left hJ]
  have hf : (pub ++ v.table.flatMap (SE.pairWord t)).length = 12 * t + 8 * t * J' := by
    simp only [pub, List.length_append, length_publicResiduesWord, length_tableWord, hv]
  have htab : v.table.flatMap (SE.pairWord t) = pre ++ tail := by
    rw [← List.flatMap_append, List.take_append_drop]
  change ((pub ++ v.table.flatMap (SE.pairWord t)) ++ c).take (12 * t + 8 * t * J) ++
    ((pub ++ v.table.flatMap (SE.pairWord t)) ++ c).drop (12 * t + 8 * t * J') = (pub ++ pre) ++ c
  rw [List.drop_left' hf, htab, ← List.append_assoc pub, List.append_assoc, List.take_left' hp]

private theorem keyCycleView_map_take_degree (P : SE.PrimeSampler) (π : SE.TransitionParams)
    {e : ℕ} (he : π.d ≤ e) (challenge : ℕ → ℕ → ℕ → PMF SE.Pair) :
    (SE.keyCycleView P { π with d := e } challenge).map
      (fun v => { v with table := v.table.take (SE.numMonomials π) }) = SE.keyCycleView P π challenge := by
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  apply congrArg (PMF.bind _)
  funext input
  obtain ⟨N, g, x⟩ := input
  have h := sampleTable_map_take_degree π he N g (SE.publicPower N g x) x (SE.uniformRange (N ^ 2))
  rw [← h, PMF.bind_map]
  rfl

theorem keyCycleGame_map_truncateTable (P : SE.PrimeSampler) (lam : ℕ) (hp : SE.KeyCycleDefined P lam)
    {d e : ℕ} (hde : d ≤ e) (z : Bool) :
    let π := (SE.params lam).toTransitionParams
    let low := { π with d := d }
    let high := { π with d := e }
    (SE.keyCycleGameWith P lam high (SE.keyCycleChallenge z)).map
      (truncateTableWord π.t (SE.numMonomials low) (SE.numMonomials high)) =
      SE.keyCycleGameWith P lam low (SE.keyCycleChallenge z) := by
  let π := (SE.params lam).toTransitionParams
  let low := { π with d := d }
  let high := { π with d := e }
  let challenge := SE.keyCycleChallenge z
  change (SE.keyCycleGameWith P lam high challenge).map _ = SE.keyCycleGameWith P lam low challenge
  rw [keyCycleGameWith_of_defined hp.1 (show high.t ∈ P.lengths from hp.2),
    keyCycleGameWith_of_defined hp.1 (show low.t ∈ P.lengths from hp.2), PMF.map_comp]
  have h := keyCycleView_map_take_degree P low hde challenge
  rw [← h, PMF.map_comp]
  apply PMF.map_congr_on_support
  intro v hv
  have hpref := dictionaryList_degree_prefix π hde
  have hJ : SE.numMonomials low ≤ SE.numMonomials high := by
    simpa only [length_dictionaryList] using hpref.length_le
  exact encKeyCycleView_truncateTableWord hJ (table_length_of_mem_keyCycleView hv)

private def splitCycleChallenge (n : ℕ) (w : List Bool) : List Bool :=
  encProd encBits encBits (w.take (w.length - n), w.drop (w.length - n))

private theorem splitCycleChallenge_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => splitCycleChallenge a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have hw := snd encUnary encBits
  have hk := unary_sub' (length_bits.comp hw) (fst encUnary encBits)
  exact encoding_comp ((bitsTakeWithInput hw hk).prod (bitsDropWithInput hw hk))

private def takeCyclePrefix (n : ℕ) (w : List Bool) : List Bool :=
  (undelimit w).take n ++ dropDelimited w

private theorem takeCyclePrefix_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => takeCyclePrefix a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have hw := snd encUnary encBits
  have hfirst := bitsTakeWithInput (ComputableInPolyTime.undelimit.comp hw) (fst encUnary encBits)
  exact hfirst.bitsAppend (ComputableInPolyTime.dropDelimited.comp hw)

private theorem takeCyclePrefix_splitCycleChallenge (n k : ℕ) (w : List Bool)
    (hn : n ≤ w.length - k) :
    takeCyclePrefix n (splitCycleChallenge k w) = w.take n ++ w.drop (w.length - k) := by
  simp only [takeCyclePrefix, splitCycleChallenge, undelimit_encProd, dropDelimited_encProd,
    encBits_apply, List.take_take, min_eq_left hn]

private def cyclePrefixLength (degree : ℕ → ℕ) (lam : ℕ) : ℕ :=
  let p := SE.params lam
  if SE.paramsTestsPass lam then
    12 * p.t + 8 * p.t * SE.numMonomials { p.toTransitionParams with d := degree lam }
  else 0

private theorem polynomiallyBounded_cyclePrefixLength (degree : ℕ → ℕ)
    (hdegree : ∀ lam, SE.SetupTests lam →
      SE.numMonomials { (SE.params lam).toTransitionParams with d := degree lam } ≤ (SE.params lam).J) :
    PolynomiallyBounded (cyclePrefixLength degree) := by
  have ht := polynomiallyBounded_params_t
  have hj := (PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2))
  have hb := ((PolynomiallyBounded.const 12).mul ht).add (((PolynomiallyBounded.const 8).mul ht).mul hj)
  apply hb.mono_of_le
  intro lam
  by_cases h : SE.SetupTests lam
  · have hp : SE.paramsTestsPass lam = true := decide_eq_true h
    simp only [cyclePrefixLength, hp, ite_true]
    have hJ := h.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((hdegree lam h).trans hJ)) _
  · simp only [cyclePrefixLength, show SE.paramsTestsPass lam = false from decide_eq_false h,
      Bool.false_eq_true, ite_false, Nat.zero_le]

set_option maxHeartbeats 650000 in
/-- The retained prefix length and the challenge length fit in polynomial advice. Moving
through a framed pair computes the cut from the actual input length, as in Part I's
`nonuniformlyIndistinguishable_map_with_parameter`. -/
theorem keyCycleGameWith_truncate_security (P : SE.PrimeSampler) (small large : ℕ → ℕ)
    (hle : ∀ lam, SE.KeyCycleDefined P lam → small lam ≤ large lam)
    (hJ : ∀ lam, SE.SetupTests lam →
      SE.numMonomials { (SE.params lam).toTransitionParams with d := small lam } ≤ (SE.params lam).J)
    (h : NonuniformlyIndistinguishable
      (fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := large lam }
        (SE.keyCycleChallenge false))
      (fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := large lam }
        (SE.keyCycleChallenge true))) :
    NonuniformlyIndistinguishable
      (fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := small lam }
        (SE.keyCycleChallenge false))
      (fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := small lam }
        (SE.keyCycleChallenge true)) := by
  let X (z : Bool) := fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := large lam }
    (SE.keyCycleChallenge z)
  let Y (z : Bool) := fun lam => SE.keyCycleGameWith P lam { (SE.params lam).toTransitionParams with d := small lam }
    (SE.keyCycleChallenge z)
  let ctWidth := fun lam => 8 * (SE.params lam).t
  let preWidth := cyclePrefixLength small
  let split (z : Bool) := fun lam => (X z lam).map (splitCycleChallenge (ctWidth lam))
  let cut (z : Bool) := fun lam => (split z lam).map (takeCyclePrefix (preWidth lam))
  have hWidth : PolynomiallyBounded ctWidth :=
    (PolynomiallyBounded.const 8).mul polynomiallyBounded_params_t
  have hs : NonuniformlyIndistinguishable (split false) (split true) :=
    Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter (f := splitCycleChallenge) (t := ctWidth)
      h hWidth splitCycleChallenge_polyTime
  have hc : NonuniformlyIndistinguishable (cut false) (cut true) :=
    Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter (f := takeCyclePrefix) (t := preWidth)
      hs (polynomiallyBounded_cyclePrefixLength small hJ) takeCyclePrefix_polyTime
  have he (z : Bool) : cut z = Y z := by
    funext lam
    let p := SE.params lam
    let lo := { p.toTransitionParams with d := small lam }
    let hi := { p.toTransitionParams with d := large lam }
    change ((X z lam).map _).map _ = Y z lam
    rw [PMF.map_comp]
    by_cases hp : SE.KeyCycleDefined P lam
    · have htest : SE.paramsTestsPass lam = true := decide_eq_true hp.1
      have hproj := keyCycleGame_map_truncateTable P lam hp (hle lam hp) z
      change (X z lam).map (truncateTableWord p.t (SE.numMonomials lo) (SE.numMonomials hi)) = Y z lam at hproj
      rw [← hproj]
      apply PMF.map_congr_on_support
      intro w hw
      have hlen : w.length = SE.keyCycleViewWidth p.t (SE.numMonomials hi) :=
        length_of_mem_keyCycleGameWith hp.1 hp.2 hw
      have hcut : w.length - 8 * p.t = 12 * p.t + 8 * p.t * SE.numMonomials hi := by
        rw [hlen, SE.keyCycleViewWidth]
        omega
      have htab := (dictionaryList_degree_prefix p.toTransitionParams (hle lam hp)).length_le
      simp only [length_dictionaryList] at htab
      change SE.numMonomials lo ≤ SE.numMonomials hi at htab
      have hn : 12 * p.t + 8 * p.t * SE.numMonomials lo ≤ w.length - 8 * p.t := by
        rw [hcut]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ htab) _
      change takeCyclePrefix (preWidth lam) (splitCycleChallenge (ctWidth lam) w) = _
      simp only [preWidth, cyclePrefixLength, htest, ite_true, ctWidth]
      rw [takeCyclePrefix_splitCycleChallenge _ _ _ hn, hcut]
      rfl
    · have hoff := keyCycleGameWith_off_domain (P := P) (lam := lam) (π := hi) hp (SE.keyCycleChallenge z)
      have hlo := keyCycleGameWith_off_domain (P := P) (lam := lam) (π := lo) hp (SE.keyCycleChallenge z)
      change X z lam = _ at hoff
      change Y z lam = _ at hlo
      rw [hoff, hlo, PMF.pure_map]
      simp only [Function.comp_apply, takeCyclePrefix, splitCycleChallenge, List.take_nil, List.drop_nil,
        undelimit_encProd, dropDelimited_encProd, encBits_apply, List.nil_append]
  rw [he false, he true] at hc
  exact hc

end LevelledHE.Lib.SECycle

end
