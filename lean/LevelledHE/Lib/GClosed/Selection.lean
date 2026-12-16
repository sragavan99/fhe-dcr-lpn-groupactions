module

public import LevelledHE.Lib.GClosed.Keys
public import LevelledHE.Defs.G.TransitionLaws
public import LevelledHE.Lib.GLevelled.VoteBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
public import Mathlib.Data.Nat.BitIndices

/-! The selection distribution and the dictionary value used by a gate lane. -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Probability
open P2 (QWord)
open scoped ENNReal

theorem testBit_monomialMask {b : ℕ} (I : Finset (Fin b)) (k : ℕ) :
    (monomialMask I).testBit k = true ↔ ∃ i ∈ I, (i : ℕ) = k := by
  have hs : (I.sort.map Fin.val).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact I.sortedLT_sort.pairwise
  rw [← Nat.mem_bitIndices]
  unfold monomialMask
  have hbits := Nat.bitIndices_sum_map_two_pow hs
  simp only [List.map_map, Function.comp_def] at hbits
  rw [hbits]
  simp [List.mem_map, and_comm]

theorem and_monomialMask {b : ℕ} (I : Finset (Fin b)) (a : ℕ) :
    monomialMask I &&& a = monomialMask I ↔ monomialBit a I = true := by
  unfold monomialBit
  rw [decide_eq_true_eq]
  constructor
  · intro h i hi
    have hb := congrArg (fun n : ℕ => n.testBit i.val) h
    rw [Nat.testBit_and, (testBit_monomialMask I i.val).2 ⟨i, hi, rfl⟩] at hb
    simpa using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Bool.and_eq_left_iff_imp]
    rintro hk
    obtain ⟨i, hi, rfl⟩ := (testBit_monomialMask I k).1 hk
    exact h i hi

/-- The gate's rational evaluation is the phase target with the monomial bits in
the corresponding action pairs. -/
theorem dictionaryValue_eq_phaseTarget (p : Grid) (coefficients : Fin p.dictionaryList.length → ℚ)
    (a : ℕ) :
    (dictionaryValue p coefficients a : ℝ) =
      phaseTarget coefficients (fun i => monomialBit a (p.dictionaryList.get i)) := by
  simp only [dictionaryValue, List.sum_ofFn, Rat.cast_sum, phaseTarget]
  apply Finset.sum_congr rfl
  intro i _
  simp only [and_monomialMask]
  cases monomialBit a (p.dictionaryList.get i) <;> simp [P2.bitNat]

/-- The natural counting predicate for good closed bundles is the vote lemma's real threshold. -/
theorem closedGoodBundle_iff (p : Grid) (a : ℕ) (bit : Bool) (lanes : List (Lane p)) :
    closedGoodBundle a bit lanes ↔
      LaneVotes.IsGood (7 / 10) (fun lane b => Lane.read lane a = b) bit lanes := by
  classical
  let count := (lanes.filter fun lane => lane.read a == bit).length
  have heq : LaneVotes.correctCount (fun lane b => Lane.read lane a = b) bit lanes = count := by
    unfold LaneVotes.correctCount count
    congr 1
    apply congrArg (fun f => lanes.filter f)
    funext lane
    apply Bool.eq_iff_iff.mpr
    simp
  rw [LaneVotes.IsGood, heq]
  change 7 * lanes.length ≤ 10 * count ↔ (7 / 10 : ℝ) * lanes.length ≤ count
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm (count : ℝ) 10]
  exact_mod_cast Iff.rfl

/-- The index chunks of a uniform word are independent uniform indices in a
power-of-two bundle. -/
theorem evalSelectVotes_law (p : Grid) (bundle : List (Lane p))
    (hpow : ∃ k : ℕ, bundle.length = 2 ^ k) :
    ∃ _ : NeZero bundle.length,
      (PMF.uniformOfFintype (QWord (p.c * Nat.log2 bundle.length))).map (evalSelectVotes p bundle) =
        (PMF.iid (PMF.uniformOfFintype (Fin bundle.length)) p.c).map
          (fun indices i => bundle.get (indices i)) := by
  obtain ⟨k, hk⟩ := hpow
  let _ : NeZero bundle.length := ⟨by rw [hk]; exact (Nat.two_pow_pos _).ne'⟩
  use inferInstance
  have hlen : 2 ^ Nat.log2 bundle.length = bundle.length := by
    rw [hk, Nat.log2_two_pow]
  let idx : QWord (Nat.log2 bundle.length) ≃ Fin bundle.length :=
    (BitString.equivFin _).trans (finCongr hlen)
  let chunks : QWord (p.c * Nat.log2 bundle.length) ≃ (Fin p.c → QWord (Nat.log2 bundle.length)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  let e : QWord (p.c * Nat.log2 bundle.length) ≃ (Fin p.c → Fin bundle.length) :=
    chunks.trans (Equiv.piCongrRight fun _ : Fin p.c => idx)
  have hread : evalSelectVotes p bundle = (fun indices i => bundle.get (indices i)) ∘ e := by
    funext coins i
    let word := fun j : Fin (Nat.log2 bundle.length) => coins (finProdFinEquiv (i, j))
    have hind : (e coins i).val = P2.wordNat word := BitString.val_equivFin_eq_ofBits word
    unfold evalSelectVotes evalSelectLane
    have hi := (e coins i).isLt
    rw [hind] at hi
    change bundle[P2.wordNat word]?.getD (zeroLane p) = bundle[(e coins i).val]
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    apply congrArg bundle.get
    exact Fin.ext hind.symm
  rw [hread, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv,
    PMF.iid_eq_pi, PMF.pi_uniformOfFintype]

/-- For every fixed bundle scoring correctly at rate seven tenths, its sampled majority
is wrong with probability at most `10⁻⁷`. -/
theorem evalSelectVotes_error (p : Grid) (bundle : List (Lane p)) (a : ℕ) (bit : Bool)
    (hpow : ∃ k : ℕ, bundle.length = 2 ^ k) (hgood : closedGoodBundle a bit bundle) :
    Pr[PMF.uniformOfFintype (QWord (p.c * Nat.log2 bundle.length)),
      {coins | readLaneMajority a (List.ofFn (evalSelectVotes p bundle coins)) ≠ bit}] ≤
      (1 : ℝ) / 10 ^ 7 := by
  obtain ⟨inst, hvotes⟩ := evalSelectVotes_law p bundle hpow
  let _ := inst
  have h := Lib.GLevelled.uniform_majority_error bundle (·.read a) bit (7 / 10) p.c
    (by norm_num) (by norm_num) (by change 1 ≤ 201; decide) ((closedGoodBundle_iff p a bit bundle).1 hgood)
  have hm := congrArg (fun μ : PMF (Fin p.c → Lane p) =>
    (μ.toOuterMeasure {lanes | readLaneMajority a (List.ofFn lanes) ≠ bit}).toReal) hvotes
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, readLaneMajority,
    List.map_ofFn, Function.comp_def] at hm
  change Pr[_, _] = Pr[_, _] at hm
  simp only [readLaneMajority, List.map_ofFn, Function.comp_def]
  have hr : Real.exp (-(2 * ((7 / 10 : ℝ) * (p.c : ℝ) - ((p.c / 2 : ℕ) : ℝ)) ^ 2) /
      (p.c : ℝ)) ≤ (1 : ℝ) / 10 ^ 7 := Lib.GLevelled.vote_201_error.le
  rw [← hm] at h
  exact le_trans h hr

/-- The bit whose circular phase is requested after the gate's selections. -/
def selectedGateRead {p : Grid} (input : EvalLaneInput p) (coins : QWord input.selectionBits)
    (a : ℕ) : Bool :=
  match input, coins with
  | .identity bundle, coins =>
    let votes := evalSelectVotes p bundle coins
    gateRead (fun x _ => x) votes votes a
  | .nand left right, coins =>
    let (leftCoins, rightCoins) := P2.splitWord (p.c * Nat.log2 left.length)
      (p.c * Nat.log2 right.length) coins
    gateRead (fun x y => !(x && y)) (evalSelectVotes p left leftCoins)
      (evalSelectVotes p right rightCoins) a

private theorem union_probability_le {α : Type} (law : PMF α) (a b : Set α) :
    Pr[law, a ∪ b] ≤ Pr[law, a] + Pr[law, b] := by
  have ha := PMF.toOuterMeasure_ne_top law a
  have hb := PMF.toOuterMeasure_ne_top law b
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) (MeasureTheory.measure_union_le a b)

/-- The event that at least one of the two independently drawn operand majorities is
wrong has probability at most `2 · 10⁻⁷`. -/
theorem selectedGateRead_nand_error {p : Grid} (left right : List (Lane p)) (a : ℕ) (bit bit' : Bool)
    (hleft : ∃ k : ℕ, left.length = 2 ^ k) (hright : ∃ k : ℕ, right.length = 2 ^ k)
    (hgleft : closedGoodBundle a bit left) (hgright : closedGoodBundle a bit' right) :
    Pr[PMF.uniformOfFintype (QWord ((EvalLaneInput.nand left right).selectionBits)),
      {coins | selectedGateRead (.nand left right) coins a ≠ !(bit && bit')}] ≤ (2 : ℝ) / 10 ^ 7 := by
  let L := QWord (p.c * Nat.log2 left.length)
  let R := QWord (p.c * Nat.log2 right.length)
  let e := P2.splitWord (p.c * Nat.log2 left.length) (p.c * Nat.log2 right.length)
  let leftBad : Set L := {coins | readLaneMajority a (List.ofFn (evalSelectVotes p left coins)) ≠ bit}
  let rightBad : Set R := {coins | readLaneMajority a (List.ofFn (evalSelectVotes p right coins)) ≠ bit'}
  let joint := PMF.uniformOfFintype (L × R)
  have hv1 : Pr[joint, Prod.fst ⁻¹' leftBad] ≤ (1 : ℝ) / 10 ^ 7 := by
    rw [← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_prod_map_fst]
    exact evalSelectVotes_error p left a bit hleft hgleft
  have hv2 : Pr[joint, Prod.snd ⁻¹' rightBad] ≤ (1 : ℝ) / 10 ^ 7 := by
    rw [← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_prod_map_snd]
    exact evalSelectVotes_error p right a bit' hright hgright
  have hm := PMF.toOuterMeasure_toReal_mono joint
    (show {coins | (!(readLaneMajority a (List.ofFn (evalSelectVotes p left coins.1)) &&
      readLaneMajority a (List.ofFn (evalSelectVotes p right coins.2)))) ≠ (!(bit && bit'))} ⊆
        (Prod.fst ⁻¹' leftBad) ∪ (Prod.snd ⁻¹' rightBad) from by
      intro coins hcoins
      by_contra hn
      have hh1 : readLaneMajority a (List.ofFn (evalSelectVotes p left coins.1)) = bit :=
        not_not.mp fun hb => hn (Or.inl hb)
      have hh2 : readLaneMajority a (List.ofFn (evalSelectVotes p right coins.2)) = bit' :=
        not_not.mp fun hb => hn (Or.inr hb)
      exact hcoins (by rw [hh1, hh2]))
  change Pr[PMF.uniformOfFintype (QWord (p.c * Nat.log2 left.length + p.c * Nat.log2 right.length)),
    e ⁻¹' {coins |
    (!(readLaneMajority a (List.ofFn (evalSelectVotes p left coins.1)) &&
      readLaneMajority a (List.ofFn (evalSelectVotes p right coins.2)))) ≠ (!(bit && bit'))}] ≤ _
  rw [← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_map_equiv]
  exact hm.trans ((union_probability_le joint _ _).trans (by linarith only [hv1, hv2]))

theorem selectedGateRead_identity_error {p : Grid} (bundle : List (Lane p)) (a : ℕ) (bit : Bool)
    (hpow : ∃ k : ℕ, bundle.length = 2 ^ k) (hgood : closedGoodBundle a bit bundle) :
    Pr[PMF.uniformOfFintype (QWord ((EvalLaneInput.identity bundle).selectionBits)),
      {coins | selectedGateRead (.identity bundle) coins a ≠ bit}] ≤ (2 : ℝ) / 10 ^ 7 :=
  (evalSelectVotes_error p bundle a bit hpow hgood).trans (by norm_num)

end LevelledHE.Lib.GClosed
end
