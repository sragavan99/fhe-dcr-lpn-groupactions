module

public import LevelledHE.Lib.TransitionAlt.DerivedBitArithmetic
public import LevelledHE.Lib.Efficiency.CoinPreparation
public import LevelledHE.Lib.Efficiency.DrawnComposition
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import LevelledHE.Sanity.Hybrids
import LevelledHE.Sanity.SlotCost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-! The field-three read and its capped coin machine. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency LevelledHE.Lib.EfficiencyAlt

abbrev ReadThreeInput := ℕ × TransitionData × List ℕ
abbrev encReadThreeInput : ReadThreeInput ↪ List Bool :=
  encProd encUnary (encProd encTransitionData (encList encNat))

/-- Add the public field-three modulus to a read input. -/
def readThreeArgs (a : ReadThreeInput) : ℕ × TransitionData × ℕ × List ℕ :=
  (a.1, a.2.1, 3, a.2.2)

/-- The ordinary read support, specialized to field three. -/
def readThreeSupported (S : LevelledSetup) : Unit → Set ReadThreeInput :=
  fun _ => {a | readThreeArgs a ∈ S.ReadDrawnSupported ()}

/-- The standard basis vector of length `width` at the supplied index. -/
def derivedBasis (width i : ℕ) : List ℕ :=
  (List.range width).map fun j => if j = i then 1 else 0

theorem polytime_derivedBasis :
    ComputableInPolyTime (fun a : ℕ × ℕ => derivedBasis a.1 a.2)
      (encProd encUnary encNat) (encList encNat) := by
  let e := encProd encUnary encNat
  have hr := ComputableInPolyTime.range_binary.comp (ComputableInPolyTime.fst encUnary encNat)
  let h := ComputableInPolyTime.id' (encIn := encProd e encNat)
  have ht := ComputableInPolyTime.decide_eq' h.snd' h.fst'.snd'
  have hval : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => if q.2 = q.1.2 then 1 else 0)
      (encProd e encNat) encNat := by
    simpa only [decide_eq_true_eq] using ht.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.mapWithInput hr hval

theorem length_derivedBasis (width i : ℕ) : (derivedBasis width i).length = width := by
  simp [derivedBasis]

theorem mem_derivedBasis_lt_three (width i x : ℕ) (h : x ∈ derivedBasis width i) : x < 3 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  split <;> decide

private theorem derivedBasis_getD {width : ℕ} (i j : Fin width) :
    ((derivedBasis width i).getD j 0 : ZMod 3) = if j = i then 1 else 0 := by
  rw [derivedBasis, List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using j.isLt),
    List.getElem_map, List.getElem_range]
  by_cases h : j = i
  · subst j
    simp
  · have hv : j.val ≠ i.val := fun h' => h (Fin.ext h')
    simp [h, hv]

/-- The row at residue one of the standard-basis read gives the derived bit's coefficients. -/
theorem readThreeRow_eq (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (i : Fin (4 * (S.tp lam).t)) (coins : List ℕ) :
    (S.readComputation (lam, d, 3, derivedBasis (4 * (S.tp lam).t) i, coins)).getD 1 [] =
      coeffsOn (S.tp lam) (residuePoly (S.tp lam) 3 1
        (derivedBitRead (d.toPublic (S.tp lam)) i (readCoinsOf (S.tp lam) 3 coins))) := by
  let π := S.tp lam
  have hω : (fun j : Fin (4 * π.t) => ((derivedBasis (4 * π.t) i).getD j 0 : ZMod 3)) =
      fun j => if j = i then 1 else 0 := funext (derivedBasis_getD i)
  let row := fun s => coeffsOn π (residuePoly π 3 s
    (liftedRead (d.toPublic π) 3
      (fun j => ((derivedBasis (4 * π.t) i).getD j 0 : ZMod 3)) (readCoinsOf π 3 coins)))
  have hidx : 1 < ((List.range 3).map row).length := by simp
  change ((List.range 3).map row).getD 1 [] = _
  rw [List.getD_eq_getElem _ _ hidx, List.getElem_map, List.getElem_range]
  dsimp only [row, derivedBitRead]
  rw [hω]

private theorem three_mem_fields (S : LevelledSetup) (lam : ℕ) : 3 ∈ (S.tp lam).R := by
  change 3 ∈ (S.prm lam).Rlist.toFinset
  exact List.mem_toFinset.mpr (Sanity.Hybrids.three_mem_Rlist S.alpha S.theta S.delta' lam)

/-- Every standard basis vector is a supported field-three read at a well-formed transition. -/
theorem derivedBasis_readThreeSupported (S : LevelledSetup) {lam : ℕ} {d : TransitionData}
    (ht : S.Tests lam) (hk : d.WellFormed (S.tp lam)) (i : ℕ) :
    (lam, d, derivedBasis (4 * (S.tp lam).t) i) ∈ readThreeSupported S () :=
  ⟨ht, hk, three_mem_fields S _, length_derivedBasis _ _, mem_derivedBasis_lt_three _ _⟩

private theorem polytime_threeCoinCount (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.tp lam).d 3 * (3 - 1)) encUnary encUnary := by
  let addThree : ℕ → ℕ × ℕ := fun n => (n, 3)
  have ha : ComputableInPolyTime addThree encUnary (encProd encUnary encNat) :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 3)
  have hc := (polyTime_readCoinCount S htable).comp ha
  have hCount : ComputableInPolyTime (fun lam => (S.tp lam).d 3 * (3 - 1)) encUnary encNat := by
    simpa only [Function.comp_def, addThree, Prod.fst, Prod.snd] using hc
  have hle (lam : ℕ) : (S.tp lam).d 3 * (3 - 1) ≤ readCoinCap S lam :=
    readCoinCount_le_cap S (Sanity.Hybrids.three_mem_Rlist S.alpha S.theta S.delta' lam)
  have hcap : PolynomiallyBounded (fun lam => (S.tp lam).d 3 * (3 - 1)) :=
    (polynomiallyBounded_readCoinCap S hθ).mono_of_le hle
  exact unary_of_polyBounded hCount ComputableInPolyTime.id' (PolyBounded.of_polynomiallyBounded _ hcap)

private theorem isPPTOn_readThreeCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encUnary (encList encNat) (fun lam => (drawReadCoins (S.tp lam) 3).run) := by
  let prepare (lam : ℕ) : ℕ × List ℕ :=
    ((S.tp lam).t, List.replicate ((S.tp lam).d 3 * (3 - 1)) 3)
  have hprep : ComputableInPolyTime prepare encUnary (encProd encUnary (encList encNat)) :=
    (unary_t_at_lambda S htable).prod
      (ComputableInPolyTime.replicate (polytime_threeCoinCount S hθ htable)
        (ComputableInPolyTime.const (encOut := encNat) 3))
  refine (isPPTOn_drawFieldList.preprocess (prepare := prepare) hprep).congr fun lam => ?_
  let π := S.tp lam
  have hdraw := List.mapM_map (m := DrawComp) (l := varTriplesOf π 3)
    (f := fun _ => (3 : ℕ)) (g := drawField π.t)
  rw [List.map_const', length_varTriplesOf] at hdraw
  change ProbComp.eval (((List.replicate (π.d 3 * (3 - 1)) 3).mapM (drawField π.t)).run) =
    ProbComp.eval (drawReadCoins π 3).run
  have he : (List.replicate (π.d 3 * (3 - 1)) 3).mapM (drawField π.t) = drawReadCoins π 3 :=
    hdraw
  exact congrArg (fun p : DrawComp (List ℕ) => ProbComp.eval p.run) he

private theorem isPPTOn_readThreeWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encReadThreeInput encReadInput (fun a => readWithCoins S (readThreeArgs a)) := by
  let e := encReadThreeInput
  let ep := encProd e (encList encNat)
  let hp := ComputableInPolyTime.id' (encIn := ep)
  have hpack : ComputableInPolyTime (fun q : ReadThreeInput × List ℕ =>
      (q.1.1, q.1.2.1, 3, q.1.2.2, q.2)) ep encReadInput :=
    hp.fst'.fst'.prod (hp.fst'.snd'.fst'.prod
      ((ComputableInPolyTime.const 3).prod (hp.fst'.snd'.snd'.prod hp.snd')))
  exact (isPPTOn_readThreeCoins S hθ htable).preprocess
    (ComputableInPolyTime.fst encUnary (encProd encTransitionData (encList encNat))) |>.map_with hpack


private theorem tidy_readThreeCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ r : Polynomial ℕ, TidyTimedOn encReadThreeInput encReadInput
      (fun a => readWithCoins S (readThreeArgs a)) (readThreeSupported S)
      (fun _ a => r.eval (encReadThreeInput a).length) := by
  have hcoins := isPPTOn_readThreeWithCoins S hθ htable
  exact TidyTimedOn.of_isPPTOn (U := readThreeSupported S)
    (size := fun _ a => (encReadThreeInput a).length) hcoins
    ⟨Polynomial.X, fun _ _ _ => by rw [Polynomial.eval_X]⟩

private theorem tidy_givenRead (S : LevelledSetup) {p : Polynomial ℕ}
    (hgiven : DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
      (fun _ a => p.eval a.1)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encReadInput encIntLists (fun a => pure (S.readComputation a))
      S.ReadSupported (fun _ a => q.eval (encReadInput a).length) := by
  obtain ⟨c, htime⟩ := TidyTimedOn.of_det hgiven
  obtain ⟨t, ht, hBound⟩ := htime
  refine ⟨Polynomial.C c * (p + 1), t, ht, fun i a ha => (hBound i a ha).trans ?_⟩
  have hl : a.1 ≤ (encReadInput a).length := by
    simp only [encReadInput, length_encProd, encUnary_apply, List.length_replicate]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Polynomial.eval_mono p hl) _)

private theorem readThreeWithCoins_supported (S : LevelledSetup) (a : ReadThreeInput)
    (ha : a ∈ readThreeSupported S ()) (b : ℕ × TransitionData × ℕ × List ℕ × List ℕ)
    (hb : b ∈ (readWithCoins S (readThreeArgs a)).eval.support) : b ∈ S.ReadSupported () := by
  obtain ⟨lam, d, ω⟩ := a
  change (lam, d, 3, ω) ∈ S.ReadDrawnSupported () at ha
  simp only [readThreeArgs, readWithCoins, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
  obtain ⟨coins, hc, hEq⟩ := hb
  rw [← hEq]
  exact Sanity.SlotCost.readDrawn_outcome S lam d 3 ω ha coins hc

private theorem readThreeDrawn_bind (S : LevelledSetup) (a : ReadThreeInput) :
    (readWithCoins S (readThreeArgs a) >>= fun b => pure (S.readComputation b)) =
      S.readDrawn (readThreeArgs a) := by
  obtain ⟨lam, d, ω⟩ := a
  rw [readThreeArgs, LevelledSetup.readDrawn, drawRun_bind, readWithCoins, bind_map_left]
  simp only [drawRun_pure]

/-- The draw and the deterministic read combine into an exact reusable tidy read at field three. -/
theorem tidy_readThreeDrawn (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p : Polynomial ℕ}
    (hgiven : DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
      (fun _ a => p.eval a.1)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encReadThreeInput encIntLists (fun a => S.readDrawn (readThreeArgs a))
      (readThreeSupported S) (fun _ a => q.eval (encReadThreeInput a).length) := by
  obtain ⟨_, hdraw⟩ := tidy_readThreeCoins S hθ htable
  obtain ⟨_, hdet⟩ := tidy_givenRead S hgiven
  obtain ⟨q, h⟩ := hdraw.bind_polynomial hdet (fun ⟨⟩ => readThreeWithCoins_supported S)
  exact ⟨q, h.congr fun a => congrArg ProbComp.eval (readThreeDrawn_bind S a)⟩

end LevelledHE.Lib.TransitionAlt

end
