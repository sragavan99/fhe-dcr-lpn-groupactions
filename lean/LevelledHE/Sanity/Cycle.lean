module

public import LevelledHE.Defs.Cycle
public import LevelledHE.Statements.lem_cycle_game

/-! Checks of the exact game, the guard, and the fixed-width public view. -/

@[expose] public section

namespace LevelledHE.Sanity.Cycle

open Cslib Cslib.Crypto Cslib.Probability

theorem failed_setup_same_view (α θ δ' : ℚ) (lam : ℕ) (h : ¬ SetupTests α θ δ' lam) :
    keyCycleGame α θ δ' lam true = PMF.pure [] ∧
    keyCycleGame α θ δ' lam false = PMF.pure [] := by
  simp [keyCycleGame, h]

theorem failed_setup_advantage (α θ δ' : ℚ) (lam : ℕ) (A : List Bool → ProbComp Bool)
    (h : ¬ SetupTests α θ δ' lam) : keyCycleAdvantage α θ δ' lam A = 0 := by
  simp [keyCycleAdvantage, keyCycleGame, h]

theorem passing_game (α θ δ' : ℚ) (lam : ℕ) (b : Bool) (h : SetupTests α θ δ' lam) :
    keyCycleGame α θ δ' lam b = (keyCycleView (params α θ δ' lam) b).map
      (encKeyCycleView (params α θ δ' lam).toTransitionParams) := by
  simp [keyCycleGame, h]

/-- The exact game reads the adjusted exponent and uses an independent challenge draw. -/
theorem exact_law (P : SchemeParams) (b : Bool) :
    keyCycleView P b = (do
      let m ← dcrModulusLaw P.t
      let N := m.modulus
      let π := P.toTransitionParams
      let (A, f, y) ← (drawMasked P (fun i => (decExp N π.Q).testBit i)).exactEval
      let monomials ← (drawMonomials π N f).exactEval
      let challenge ← (drawCleanBit P.t N b).exactEval
      pure ⟨N, A, y, monomials, challenge⟩) := rfl

def testParams : SchemeParams where
  t := 1
  Kstar := 0
  y := 0
  Plist := []
  T := 0
  y' := 0
  Rlist := [3, 5]
  nstar := 0
  tau := fun _ => 0
  w := fun _ => 0
  Gamma := 0
  H := 0
  Xi := 0
  W := fun _ => 0
  nu := 0

def encodingParams : TransitionParams where
  t := 1
  Kstar := 0
  T := 0
  w := fun _ => 0
  P := {}
  R := {3, 5}
  d := fun r => if r = 3 then 1 else 2
  W := fun _ => 0

private theorem encoding_fields : rList encodingParams = [3, 5] := by
  simp only [rList, encodingParams]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

private def dictionaryParams : TransitionParams :=
  { encodingParams with w := fun _ => 2, d := fun _ => 2, W := fun _ => 2 }

private def z301 : Var dictionaryParams := ⟨(3, 0, 1), by decide⟩
private def z302 : Var dictionaryParams := ⟨(3, 0, 2), by decide⟩
private def z311 : Var dictionaryParams := ⟨(3, 1, 1), by decide⟩
private def z501 : Var dictionaryParams := ⟨(5, 0, 1), by decide⟩

private def mixedFields : Finset (Var dictionaryParams) := {z301, z501}
private def sameField : Finset (Var dictionaryParams) := {z302, z311}

/-- The dictionary contains both two-element terms. Comparing their increasing variable lists
puts `{z₃₀₁, z₅₀₁}` first. Comparing from their greatest variables reverses this pair. -/
private theorem dictionary_pair_order :
    (monomialSets dictionaryParams).filter
      (fun I => decide (I = mixedFields ∨ I = sameField)) = [mixedFields, sameField] := by
  have hmixed : mixedFields ∈ dictionary dictionaryParams := by decide
  have hsame : sameField ∈ dictionary dictionaryParams := by decide
  let keep := fun I : Finset (Var dictionaryParams) => decide (I = mixedFields ∨ I = sameField)
  have hnodup : (monomialSets dictionaryParams).Nodup := by
    unfold monomialSets dictionaryList
    apply Finset.sort_nodup
  have hperm : List.Perm ((monomialSets dictionaryParams).filter keep) [mixedFields, sameField] := by
    apply (List.perm_ext_iff_of_nodup (hnodup.filter _) (by decide)).2
    intro I
    simp only [keep, List.mem_filter, monomialSets, dictionaryList, Finset.mem_sort,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl
    · exact hmixed
    · exact hsame
  unfold monomialSets dictionaryList at hperm ⊢
  apply hperm.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _)
  rw [List.pairwise_pair]
  let varOrder : LinearOrder (Var dictionaryParams) := LinearOrder.lift'
    (fun v => (toLex (v.r, toLex (v.j, v.a)) : ℕ ×ₗ (ℕ ×ₗ ℕ)))
    (fun _ _ h => Subtype.ext h)
  let : LE (Var dictionaryParams) := varOrder.toLE
  let : LT (Var dictionaryParams) := varOrder.toLT
  change (toLex (mixedFields.card, mixedFields.sort) : ℕ ×ₗ List (Var dictionaryParams)) ≤
    toLex (sameField.card, sameField.sort)
  have hm : mixedFields.sort = [z301, z501] := by
    rw [mixedFields, Finset.sort_insert _ (by simp; decide) (by decide), Finset.sort_singleton]
  have hs : sameField.sort = [z302, z311] := by
    rw [sameField, Finset.sort_insert _ (by simp; decide) (by decide), Finset.sort_singleton]
  rw [hm, hs, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨by decide, le_of_lt (List.Lex.rel (by decide))⟩

def testView : KeyCycleView where
  modulus := 3
  matrices := [[[0], [1], [2], [0]], [[4, 3], [2, 1], [0, 4], [3, 2]]]
  maskedExponents := [[2, 0, 1, 2], [4, 3, 2, 1]]
  monomials := [1]
  challenge := 6

/-- A complete expected word lists each field's matrix followed by its masked exponent. No mask
entries or other secret data appear between these blocks. -/
theorem format : encKeyCycleView encodingParams testView =
    writeBits 4 3 ++ ([0, 1, 2, 0, 2, 0, 1, 2] : List ℕ).flatMap (writeBits 2) ++
    ([4, 3, 2, 1, 0, 4, 3, 2, 4, 3, 2, 1] : List ℕ).flatMap (writeBits 3) ++
    writeBits 4 1 ++ writeBits 4 6 := by
  simp only [encKeyCycleView, encClosedTransitionData, encoding_fields]
  rfl

theorem reformat : keyCycleReformat 1 (encKeyCycleView encodingParams testView) =
    encClosedView encodingParams ⟨.modulus 3, .key ⟨3, 3, testView.matrices, testView.maskedExponents,
      testView.monomials⟩, writeBits 4 6⟩ := by
  rw [format]
  simp only [keyCycleReformat, encClosedView, encClosedPublicPart, encClosedEvaluationKey,
    encClosedTransitionData, encoding_fields]
  rfl

private theorem encoding_monomials : numMonomials encodingParams = 1 := by
  classical
  have h : dictionary encodingParams = {∅} := by
    ext I
    simp only [dictionary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      have hcap := h.1 v.r (TransitionParams.mem_varSet.mp v.2).1
      have hpos : 0 < (I.filter (fun v' => v'.r = v.r)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have hg : encodingParams.g v.r = 0 := by simp [TransitionParams.g, encodingParams]
      exact (Nat.not_lt_of_ge (hg ▸ hcap)) hpos
    · rintro rfl
      simp
  simp [numMonomials, h]

/-- The reformatted game word has 68 bits, including 16 for field 3 and 36 for field 5.
Dropping the field summand would give a width of 16. -/
theorem field_view_width :
    closedViewWidth encodingParams = (keyCycleReformat 1 (encKeyCycleView encodingParams testView)).length ∧
    (keyCycleReformat 1 (encKeyCycleView encodingParams testView)).length = 68 := by
  rw [closedViewWidth, encoding_monomials, encoding_fields, format]
  decide

/-- The ordinary view and a dummy view padded from nine bits both use the field-inclusive width.
Omitting the dummy padding would leave only nine bits. -/
theorem field_view_lengths :
    (encClosedView encodingParams ⟨.modulus 3, .key ⟨3, 3, testView.matrices,
      testView.maskedExponents, testView.monomials⟩, writeBits 4 6⟩).length = 68 ∧
    (encClosedView encodingParams ⟨.modulus 0, .zero, writeBits 4 0⟩).length = 68 := by
  have hwidth := field_view_width.1.trans field_view_width.2
  constructor
  · simp only [encClosedView, encClosedPublicPart, encClosedEvaluationKey,
      encClosedTransitionData, encoding_fields]
    decide
  · rw [encClosedView, hwidth]
    decide

/-- The reverse map keeps the public key and the remainder after the duplicated modulus. -/
theorem unformat :
    keyCycleUnformat 1 (writeBits 4 3 ++ writeBits 4 5 ++ [true, false, true]) =
      writeBits 4 3 ++ [true, false, true] := by decide

theorem unformat_reformat :
    keyCycleUnformat 1 (keyCycleReformat 1 (encKeyCycleView encodingParams testView)) =
      encKeyCycleView encodingParams testView := by
  rw [format]
  decide

/-- At `λ = 0` the three coefficients are `2`, `5 · 22` and `2`. -/
theorem sampling_error :
    keyCycleSamplingError testParams 0 = 2 * Real.exp (-8) + 55 + 2 * Real.exp (-2) := by
  have hV : numVars testParams.toTransitionParams = 22 := by
    rw [numVars, Fintype.card_coe]; decide
  have hJ : numMonomials testParams.toTransitionParams = 1 := by
    classical
    have h : dictionary testParams.toTransitionParams = {∅} := by
      ext I
      simp only [dictionary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        have hcap := h.1 v.r (TransitionParams.mem_varSet.mp v.2).1
        have hpos : 0 < (I.filter (fun v' => v'.r = v.r)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        have hg : testParams.toTransitionParams.g v.r = 0 := by
          simp [testParams, SchemeParams.toTransitionParams, TransitionParams.g]
        exact (Nat.not_lt_of_ge (hg ▸ hcap)) hpos
      · rintro rfl
        simp
    rw [numMonomials, h]
    rfl
  unfold keyCycleSamplingError
  dsimp only
  rw [hV, hJ, show logLam 0 = 1 by decide]
  norm_num [testParams, Real.rpow_neg_one]

theorem advantage_projection (α θ δ' : ℚ) (lam : ℕ) (A : List Bool → ProbComp Bool) :
    keyCycleAdvantage α θ δ' lam A =
      Game.advantage (distinguishingGame (keyCycleGame α θ δ' lam false) A)
        (distinguishingGame (keyCycleGame α θ δ' lam true) A) := rfl

theorem assumption_projection (α θ δ' : ℚ) :
    KeyCycleAssumption α θ δ' ↔
      NonuniformlyIndistinguishable (fun lam => keyCycleGame α θ δ' lam false)
        (fun lam => keyCycleGame α θ δ' lam true) := Iff.rfl

theorem sampling_decay (h : Statements.lem_cycle_game) (S : LevelledSetup) (εD δ εL : ℝ)
    (hD : 0 < εD) (hL : 0 < εL) (hδ : 0 < δ) (hδ' : δ < 1)
    (ht : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      keyCycleSamplingError (S.prm lam) lam ≤ (2 : ℝ) ^ (-((Real.logb 2 lam) ^ 2) / 2) :=
  (h S εD δ εL hD hL hδ hδ' ht).2.1

end LevelledHE.Sanity.Cycle

end
