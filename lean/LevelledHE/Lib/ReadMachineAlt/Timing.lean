module

public import LevelledHE.Lib.ReadMachineAlt.Bounds
public import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import LevelledHE.Lib.Efficiency.DictionaryMachine
import LevelledHE.Lib.EfficiencyAlt.P1ParamFields
import LevelledHE.Sanity.LevelledMachines

/-! Deterministic time certificate for the given-coins lifted read. -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Efficiency

private theorem polytime_readBudget (S : LevelledSetup)
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (readBudget S) encReadInput encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encReadInput)
  have hArgs : ComputableInPolyTime (fun a : ReadArgs => (S.paramTable a.1, a.2.2.1))
      encReadInput (encProd encParamTable encNat) :=
    (hTable.comp hp.fst').prod hp.snd'.snd'.fst'
  exact (polytime_tableReadBudget.comp hArgs).of_enc_eq (fun _ => rfl)

private theorem unary_readHalfWidth (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (fun a : ℕ × ℕ => (S.tp a.1).W a.2)
      (encProd encUnary encUnary) encUnary := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encUnary encUnary)
  have h := (EfficiencyAlt.unary_param_W S hθ hα hδ).comp ((unary_logLam.comp hp.fst').prod hp.snd')
  refine h.of_enc_eq fun a => congrArg encUnary ?_
  have hl := (EfficiencyAlt.logLam_paramSize (logLam a.1)).trans
    (max_eq_right (logLam_pos a.1))
  have he := Sanity.LevelledMachines.params_eq_of_logLam S.alpha S.theta S.delta' hl
  exact (congrArg (fun P : SchemeParams => P.W a.2) he).symm

private noncomputable def readBudgetKernel (S : LevelledSetup)
    (rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))) (p : ReadArgs × ℕ) : List (List ℤ) :=
  boundedReadRows <| prepareRead rows (fun a => (S.tp a.1).W a.2)
    ((p.1.1, S.paramTable p.1.1, p.2), p.1.2)

private theorem polytime_readBudgetKernel (S : LevelledSetup)
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ))}
    (hRows : ComputableInPolyTime rows (encProd encUnary encUnary) (encList (encList encReadTriple)))
    (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) (hδ : 0 ≤ S.delta') :
    ComputableInPolyTime (readBudgetKernel S rows) (encProd encReadInput encUnary) encIntLists := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encReadInput encUnary)
  have hlam := hp.fst'.fst'
  exact polytime_boundedReadRows.comp ((polytime_prepareRead hRows (unary_readHalfWidth S hθ hα hδ)).comp
    ((hlam.prod ((hTable.comp hlam).prod hp.snd')).prod hp.fst'.snd'))

private theorem readBudgetKernel_eq (S : LevelledSetup)
    (rows : ℕ × ℕ → List (List (ℕ × ℕ × ℕ)))
    (hRows : ∀ lam cap, numMonomials (S.tp lam) ≤ cap → rows (lam, cap) = dictionaryRows (S.tp lam))
    (a : ReadArgs) :
    readBudgetKernel S rows (a, readBudget S a) = S.readComputation a := by
  obtain ⟨lam, d, r, omega, coins⟩ := a
  let T := S.paramTable lam
  let cap := tableReadBudget T r
  have ⟨hwidth, _, hmono, hr⟩ := tableReadBudget_bounds T r
  have hwidth' : 4 * (S.tp lam).t ≤ cap := by
    simpa only [T, cap, LevelledSetup.paramTable, LevelledSetup.tp, SchemeParams.toTransitionParams]
      using hwidth
  have hmono' : numMonomials (S.tp lam) ≤ cap := by
    simpa only [T, cap, LevelledSetup.paramTable] using hmono
  let W := (S.tp lam).W r
  have hcap : cap ≤ cap + (2 * W + 1) := Nat.le_add_right _ _
  have hW : 2 * W + 1 ≤ cap + (2 * W + 1) := Nat.le_add_left _ _
  unfold readBudgetKernel readBudget
  dsimp only
  refine (congrArg boundedReadRows
    (prepareRead_at_table S lam d r omega coins (cap := cap) (by exact le_rfl) rows
      (hRows lam cap hmono'))).trans ?_
  simpa only [LevelledSetup.readComputation] using
    boundedReadRows_eq (S.tp lam) d r omega coins (hwidth'.trans hcap) hW
      (hmono'.trans hcap) (hr.trans hcap)

/-- On passing setup tests, the binary key and coins and the unary loop budget are
polynomial in the security parameter. The scheduled kernel computes the frozen read on
every typed input and uses the supplied enumeration in the dictionary's public order. -/
theorem slot_cost_read_timed (ha : Statements.lem_admissible) (S : LevelledSetup)
    {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hTable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ p : Polynomial ℕ, DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
      (fun _ a => p.eval a.1) := by
  have hθ : 0 ≤ S.theta := zero_le_one.trans ht.one_le_theta
  have hα : 0 ≤ S.alpha := hθ.trans ht.theta_le_alpha
  obtain ⟨p, hp⟩ := exists_polynomial_readBudget_le ha S hθ
  exact EfficiencyAlt.detTimedOn_with_unary_budget Prod.fst (polytime_readBudget S hTable)
    (polytime_readBudgetKernel S hTable (polyTime_enumerateDictionary S hθ hTable) hθ hα ht.delta'_pos.le) []
    (readBudgetKernel_eq S (enumerateDictionary S) (enumerateDictionary_eq S))
    p (fun i => by cases i; exact hp)

end LevelledHE.Lib.ReadMachineAlt

end
