module

public import LevelledHE.Lib.Efficiency.DictionaryEligible
public import LevelledHE.Lib.Efficiency.DictionarySort
public import LevelledHE.Lib.Efficiency.TransitionRows
public import LevelledHE.Statements.lem_admissible
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! The bounded enumeration machine for the size-then-lex dictionary. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Security
open ComputableInPolyTime LevelledHE.Lib.TransitionParamsAlt

private abbrev encCaps := encList (encProd encNat encNat)
private abbrev encVars := encList encTransitionVariable
private abbrev encRows := encList encVars
private abbrev ExtendInput := List (ℕ × ℕ) × TransitionVariable × List TransitionVariable
private abbrev encExtendInput := encProd encCaps (encProd encTransitionVariable encVars)

def capOfList (caps : List (ℕ × ℕ)) (r : ℕ) : ℕ := (caps.lookup r).getD 0

private theorem polyTime_dictionaryExtend :
    ComputableInPolyTime (fun p : ExtendInput => dictionaryExtend (capOfList p.1) p.2.1 p.2.2)
      encExtendInput encBool := by
  let ei := encProd encExtendInput encTransitionVariable
  have hcaps := fst encCaps (encProd encTransitionVariable encVars)
  have hrow := (snd encCaps (encProd encTransitionVariable encVars)).snd'
  have hr : ComputableInPolyTime (fun p : ExtendInput => p.2.1.1) encExtendInput encNat := by
    polytime [encExtendInput, encTransitionVariable]
  have hcap := optionGetDWithInput (listLookup_with hcaps hr) (const 0)
  have hsameField : ComputableInPolyTime (fun p : ExtendInput × TransitionVariable =>
      p.2.1 == p.1.2.1.1) ei encBool := by
    polytime [ei, encExtendInput, encTransitionVariable]
  have hcount := unary_to_binary.comp
    (countPWithInput (test := fun p b => b.1 == p.2.1.1) hrow hsameField)
  have hsameCoordinate : ComputableInPolyTime (fun p : ExtendInput × TransitionVariable =>
      indicatorCoordinate p.2 == indicatorCoordinate p.1.2.1) ei encBool := by
    unfold indicatorCoordinate
    polytime [ei, encExtendInput, encTransitionVariable]
  have hany := anyWithInput (test := fun p b => indicatorCoordinate b == indicatorCoordinate p.2.1)
    hrow hsameCoordinate
  exact bool_and' (binary_lt' hcount hcap) (bool_not.comp hany)

def boundedRows (caps : List (ℕ × ℕ)) (cap : ℕ) (vars : List TransitionVariable) :
    List (List TransitionVariable) :=
  sortDictionaryRows (boundedEligibleSublists (fun caps => dictionaryExtend (capOfList caps))
    caps cap vars)

private theorem polyTime_boundedRows :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × List TransitionVariable =>
      boundedRows p.1.1 p.1.2 p.2)
      (encProd (encProd encCaps encUnary) encVars) encRows :=
  polyTime_sortDictionaryRows.comp (polyTime_boundedEligibleSublists encCaps encTransitionVariable
    (fun caps => dictionaryExtend (capOfList caps)) polyTime_dictionaryExtend)

private theorem lookup_zip_map_self {l : List ℕ} {g : ℕ → ℕ} {r : ℕ} (hr : r ∈ l) :
    (l.zip (l.map g)).lookup r = some (g r) := by
  induction l with
  | nil => cases hr
  | cons a l ih =>
    by_cases h : r = a
    · subst a
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true]
    · have hr' := (List.mem_cons.mp hr).resolve_left h
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr h]
      exact ih hr'

private theorem eligibleSublists_congr {vars : List TransitionVariable}
    {f g : TransitionVariable → List TransitionVariable → Bool}
    (h : ∀ a ∈ vars, ∀ s, f a s = g a s) :
    eligibleSublists f vars = eligibleSublists g vars := by
  induction vars with
  | nil => rfl
  | cons a l ih =>
    rw [eligibleSublists, eligibleSublists, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp only [h a List.mem_cons_self]

private theorem boundedRows_eq (π : TransitionParams) (cap : ℕ) (hcap : numMonomials π ≤ cap) :
    boundedRows ((rList π).zip ((rList π).map π.g)) cap (varTriples π) = dictionaryRows π := by
  let caps := (rList π).zip ((rList π).map π.g)
  have h : eligibleSublists (dictionaryExtend (capOfList caps)) (varTriples π) =
      eligibleSublists (dictionaryExtend π.g) (varTriples π) := by
    apply eligibleSublists_congr
    intro a ha s
    have ha' : a ∈ π.varSet := by
      rw [← toFinset_varTriples]
      exact List.mem_toFinset.mpr ha
    have hr : a.1 ∈ rList π := by
      simpa only [rList, Finset.mem_sort] using (TransitionParams.mem_varSet.mp ha').1
    have hlookup : capOfList caps a.1 = π.g a.1 := by
      rw [capOfList, lookup_zip_map_self hr, Option.getD_some]
    simp only [dictionaryExtend, hlookup]
  unfold boundedRows
  rw [boundedEligibleSublists_eq _ caps, h]
  · exact sortDictionaryRows_eq_of_perm π (eligibleDictionary_perm_rows π)
  · rw [h, length_eligibleDictionary]
    exact hcap

/-- Enumerate the ordered dictionary using the supplied unary capacity. Its intermediate
collections of eligible rows contain at most that many entries. -/
noncomputable def enumerateDictionary (S : LevelledSetup) (a : ℕ × ℕ) : List (List TransitionVariable) :=
  let p := S.paramTable a.1
  boundedRows (p.Rlist.zip p.g) a.2 (transitionVariables (transitionPrimes p))

theorem polyTime_enumerateDictionary (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (enumerateDictionary S) (encProd encUnary encUnary)
      (encList (encList encTransitionVariable)) := by
  have hlam := fst encUnary encUnary
  have ht := htable.comp hlam
  have hcaps := (zip encNat encNat).comp
    ((encParamTable_Rlist_polyTime ht).prod (encParamTable_g_polyTime ht))
  have hvars := polyTime_transitionVariables.comp ((polyTime_transitionPrimes S hθ htable).comp hlam)
  refine (polyTime_boundedRows.comp ((hcaps.prod (snd encUnary encUnary)).prod hvars)).of_enc_eq ?_
  intro a
  simp only [enumerateDictionary, Function.comp_def]

/-- A capacity at least J suffices on every parameter input. -/
theorem enumerateDictionary_eq (S : LevelledSetup) (lam cap : ℕ)
    (hcap : numMonomials (S.tp lam) ≤ cap) :
    enumerateDictionary S (lam, cap) = dictionaryRows (S.tp lam) := by
  unfold enumerateDictionary
  dsimp only
  rw [transitionVariables_eq]
  have hR : (S.paramTable lam).Rlist = rList (S.tp lam) :=
    (transitionTable_Rlist S lam).trans (rList_prm_eq S lam).symm
  have hg : (S.paramTable lam).g = (rList (S.tp lam)).map (S.tp lam).g := by
    rw [rList_prm_eq]
    unfold LevelledSetup.paramTable LevelledSetup.tp
    dsimp only
  rw [hg, hR]
  exact boundedRows_eq _ _ hcap

/-- Materializing J in unary gives a total machine whose time is polynomial on passing inputs. -/
theorem detTimedOn_dictionaryRows (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ,
      DetTimedOn encUnary (encList (encList encTransitionVariable))
        (fun lam => dictionaryRows (S.tp lam)) (fun _ : Unit => {lam | S.Tests lam})
        (fun _ lam => p.eval lam) := by
  have hJ (lam : ℕ) : (S.paramTable lam).J = numMonomials (S.tp lam) := by
    unfold LevelledSetup.paramTable
    dsimp only
  refine Lib.EfficiencyAlt.detTimedOn_with_unary_budget id (encParamTable_J_polyTime htable)
    (polyTime_enumerateDictionary S hθ htable) []
    (fun lam => enumerateDictionary_eq S lam _ (hJ lam).ge) (3 * Polynomial.X + 4) ?_
  intro _ lam ht
  have h := (had S.alpha S.theta S.delta' lam).2 ht
  have hj : (S.paramTable lam).J ≤ 2 * (lam + 2) :=
    (hJ lam).le.trans (h.2.2.1.trans h.2.2.2.le)
  simp only [encUnary_apply, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, id_eq]
  omega

end LevelledHE.Lib.Efficiency

end
