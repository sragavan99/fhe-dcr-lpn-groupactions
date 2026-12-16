module

public import LevelledHE.Lib.DecPolyMachineAlt.Bounds
public import LevelledHE.Lib.DecPolyMachineAlt.Evaluation
public import LevelledHE.Lib.Efficiency.DictionaryOrder
import LevelledHE.Lib.TransitionAlt.SlotCoefficients
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! Möbius inversion of the budgeted Boolean evaluations in dictionary order. -/

@[expose] public section

namespace LevelledHE.Lib.DecPolyMachineAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime MvPolynomial
open LevelledHE.Lib.Efficiency LevelledHE.Lib.TransitionAlt LevelledHE.Lib.Security

set_option maxHeartbeats 400000
set_option maxRecDepth 2500

private abbrev DecPolyInput := ℕ × TransitionData × ℕ × List ℕ
abbrev DictionaryInput := List (List TransitionVariable)
private abbrev encDictionaryInput : DictionaryInput ↪ List Bool := encList (encList encTransitionVariable)
private abbrev encCoefficientData : DecPolyData × DictionaryInput ↪ List Bool :=
  encProd encDecPolyData encDictionaryInput

private def decPolyCoefficientTerm (a : DecPolyData) (I J : List TransitionVariable) : ℤ :=
  if slotSubset J I then
    if (I.length - J.length) % 2 = 0 then decPolyEval a J else -decPolyEval a J
  else 0

@[no_expose] def decPolyCoefficient (a : DecPolyData) (rows : DictionaryInput) (I : List TransitionVariable) : ℤ :=
  (rows.map (decPolyCoefficientTerm a I)).sum

@[no_expose] def decPolyKernel (a : DecPolyData × DictionaryInput) : List ℤ :=
  a.2.map (decPolyCoefficient a.1 a.2)

private theorem decPolyCoefficient_polytime :
    ComputableInPolyTime (fun q : (DecPolyData × DictionaryInput) × List TransitionVariable =>
      decPolyCoefficient q.1.1 q.1.2 q.2) (encProd encCoefficientData (encList encTransitionVariable)) encIntBin := by
  let ei := encProd encCoefficientData (encList encTransitionVariable)
  let h := id' (encIn := encProd ei (encList encTransitionVariable))
  have hsub := slotSubset_polytime.comp (h.snd'.prod h.fst'.snd')
  have hval := decPolyEval_polytime.comp (h.fst'.fst'.fst'.prod h.snd')
  have hd := binary_sub' (length_list_binary' h.fst'.snd') (length_list_binary' h.snd')
  have heven := decide_eq' (binary_mod' hd (const 2)) (const 0)
  have hterm : ComputableInPolyTime
      (fun q : ((DecPolyData × DictionaryInput) × List TransitionVariable) × List TransitionVariable =>
        decPolyCoefficientTerm q.1.1.1 q.1.2 q.2) (encProd ei (encList encTransitionVariable)) encIntBin := by
    simpa only [decPolyCoefficientTerm, Function.comp_apply, decide_eq_true_eq] using
      hsub.ite (heven.ite hval (intBin_neg.comp hval)) (const 0)
  exact intBin_sum.comp (mapWithInput (f := fun q J => decPolyCoefficientTerm q.1.1 q.2 J)
    (fst encCoefficientData (encList encTransitionVariable)).snd' hterm)

private theorem decPolyKernel_polytime :
    ComputableInPolyTime decPolyKernel encCoefficientData (encList encIntBin) := by
  have h := @mapWithInput (List TransitionVariable) ℤ (DecPolyData × DictionaryInput)
    (encList encTransitionVariable) encIntBin encCoefficientData
    (fun a I => decPolyCoefficient a.1 a.2 I) Prod.snd
    (snd encDecPolyData encDictionaryInput) decPolyCoefficient_polytime
  exact h.of_enc_eq (fun a => by rw [decPolyKernel])

private theorem slotSubset_dictionaryRow {π : TransitionParams} (I J : Finset (Var π)) :
    slotSubset (dictionaryRow J) (dictionaryRow I) = true ↔ J ⊆ I := by
  simp only [slotSubset, List.all_eq_true, List.any_eq_true, beq_iff_eq, mem_dictionaryRow]
  constructor
  · intro h v hv
    obtain ⟨_, ⟨w, hw, rfl⟩, heq⟩ := h v ⟨v, hv, rfl⟩
    rwa [Subtype.ext heq]
  · rintro h _ ⟨v, hv, rfl⟩
    exact ⟨v, ⟨v, h hv, rfl⟩, rfl⟩

private theorem decPolyEval_dictionaryRow (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (c : ℕ) (coins : List ℕ) (I : Finset (Var (S.tp lam))) :
    decPolyEval (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))) (dictionaryRow I) =
      boolEval (indicatorPoint I)
        (decPoly (d.toPublic (S.tp lam)) (c : ZMod (d.N ^ 2)) (decCoinsOf (S.tp lam) coins)) := by
  let sorted := I.sort (tripleVarOrder (S.tp lam)).le
  change decPolyEval _ (sorted.map Subtype.val) = _
  have h := decPolyEval_at S lam d c coins sorted (Finset.sort_nodup _ _)
  have hs : sorted.toFinset = I := Finset.sort_toFinset _ _
  rwa [hs] at h

private theorem decPolyCoefficient_eq_mobiusCoeff {π : TransitionParams} (a : DecPolyData)
    (f : (Var π → Bool) → ℤ)
    (hEval : ∀ J : Finset (Var π), decPolyEval a (dictionaryRow J) = f (indicatorPoint J))
    (I : Finset (Var π)) (hI : I ∈ dictionary π) :
    decPolyCoefficient a (dictionaryRows π) (dictionaryRow I) = mobiusCoeff f I := by
  classical
  change (((monomialSets π).map dictionaryRow).map (decPolyCoefficientTerm a (dictionaryRow I))).sum = _
  rw [List.map_map, mobiusCoeff, powerset_eq_dictionary_filter hI, Finset.sum_filter,
    ← toFinset_monomialSets, List.sum_toFinset _ (nodup_monomialSets π)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro J _
  simp only [Function.comp_apply, decPolyCoefficientTerm, slotSubset_dictionaryRow,
    length_dictionaryRow, hEval]
  by_cases h : J ⊆ I
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_sdiff_of_subset h]
    simp only [neg_one_pow_eq_ite, Nat.even_iff]
    split <;> simp only [one_mul, neg_mul]
  · simp only [ite_eq_right h]

private theorem decPolyKernel_eq_coeffsOn {π : TransitionParams} (a : DecPolyData)
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (u : DecCoins π)
    (heval : ∀ I : Finset (Var π), decPolyEval a (dictionaryRow I) =
      boolEval (indicatorPoint I) (decPoly pub c u)) :
    decPolyKernel (a, dictionaryRows π) = coeffsOn π (decPoly pub c u) := by
  rw [decPolyKernel, coeffsOn]
  change ((monomialSets π).map dictionaryRow |>.map (decPolyCoefficient a (dictionaryRows π))) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro I hI
  exact (decPolyCoefficient_eq_mobiusCoeff a (fun z => boolEval z (decPoly pub c u)) heval I
    (mem_monomialSets.mp hI)).trans (coeff_decPoly_eq_mobiusCoeff pub c u I).symm

/-- Compute the coefficient list with the supplied unary budget and ordered enumerator. -/
@[no_expose] noncomputable def decPolyBudgeted (S : LevelledSetup)
    (rows : ℕ × ℕ → List (List TransitionVariable))
    (q : (ℕ × TransitionData × ℕ × List ℕ) × ℕ) : List ℤ :=
  decPolyKernel (decPolyDataAt S q.1 q.2, rows (q.1.1, q.2))

/-- The coefficient kernel is polynomial in the encoded data and supplied unary budget. -/
theorem polytime_decPolyBudgeted (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (rows : ℕ × ℕ → List (List TransitionVariable))
    (hrows : ComputableInPolyTime rows (encProd encUnary encUnary)
      (encList (encList encTransitionVariable))) :
    ComputableInPolyTime (decPolyBudgeted S rows)
      (encProd encDecPolyInput encUnary) (encList encIntBin) := by
  let hpair := id' (encIn := encProd encDecPolyInput encUnary)
  have hd : ComputableInPolyTime (fun q : DecPolyInput × ℕ => decPolyDataAt S q.1 q.2)
      (encProd encDecPolyInput encUnary) encDecPolyData :=
    encDecPolyData_mk_polyTime (htable.comp hpair.fst'.fst') hpair.fst'.snd'.fst'
      hpair.fst'.snd'.snd'.fst' hpair.fst'.snd'.snd'.snd' hpair.snd'
  unfold decPolyBudgeted
  exact decPolyKernel_polytime.comp (hd.prod (hrows.comp (hpair.fst'.fst'.prod hpair.snd')))

/-- With the table budget, the coefficient kernel is exact on every typed input. -/
theorem decPolyBudgeted_eq (S : LevelledSetup) (rows : ℕ × ℕ → List (List TransitionVariable))
    (horder : ∀ lam cap, numMonomials (S.tp lam) ≤ cap → rows (lam, cap) = dictionaryRows (S.tp lam))
    (a : ℕ × TransitionData × ℕ × List ℕ) :
    decPolyBudgeted S rows (a, decPolyBudget (S.paramTable a.1)) = S.decPolyComputation a := by
  have hJ : (S.paramTable a.1).J = numMonomials (S.tp a.1) := by
    unfold LevelledSetup.paramTable
    dsimp only
  have hcap := hJ.ge.trans (paramTable_sufficient_budget (S.paramTable a.1)).2.2.1
  unfold decPolyBudgeted
  rw [horder _ _ hcap]
  obtain ⟨lam, d, c, coins⟩ := a
  unfold LevelledSetup.decPolyComputation
  dsimp only
  exact @decPolyKernel_eq_coeffsOn (S.tp lam)
    (decPolyDataAt S (lam, d, c, coins) (decPolyBudget (S.paramTable lam))) (d.toPublic (S.tp lam))
    (c : ZMod ((d.toPublic (S.tp lam)).N ^ 2)) (decCoinsOf (S.tp lam) coins)
    (decPolyEval_dictionaryRow S lam d c coins)

/-- The given-coins decryption polynomial has one polynomial schedule on the frozen support.
The enumerator supplies all dictionary rows in their public order whenever its unary cap covers
their count. -/
theorem detTimedOn_decPolyComputation (ha : Statements.lem_admissible) (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta')
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (rows : ℕ × ℕ → List (List TransitionVariable))
    (hrows : ComputableInPolyTime rows (encProd encUnary encUnary)
      (encList (encList encTransitionVariable)))
    (horder : ∀ lam cap, numMonomials (S.tp lam) ≤ cap → rows (lam, cap) = dictionaryRows (S.tp lam)) :
    ∃ p : Polynomial ℕ, DetTimedOn encDecPolyInput (encList encIntBin)
      S.decPolyComputation S.DecPolySupported (fun _ a => p.eval a.1) := by
  let hraw := id' (encIn := encDecPolyInput)
  have hb := decPolyBudget_polytime.comp (htable.comp hraw.fst')
  obtain ⟨p, hlen⟩ := exists_decPolyBudget_input_length_bound ha S hθ hα hδ
  exact EfficiencyAlt.detTimedOn_with_unary_budget (encIn := encDecPolyInput) (encOut := encList encIntBin)
    (size := Prod.fst) hb (polytime_decPolyBudgeted S htable rows hrows)
    [] (decPolyBudgeted_eq S rows horder) p hlen

end LevelledHE.Lib.DecPolyMachineAlt

end
