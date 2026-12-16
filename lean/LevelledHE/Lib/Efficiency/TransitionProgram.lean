module

public import LevelledHE.Lib.Efficiency.DictionaryMachine
public import LevelledHE.Lib.EfficiencyAlt.P1KeyGenMachineAgreement
public import LevelledHE.Lib.EfficiencyAlt.KeyGenTransitionExponent
public import LevelledHE.Lib.TransitionParamsAlt.KeyGenTransitionEncrypt
public import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime

/-! The strict fair-coin machine for one KeyGen transition draw. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt LevelledHE.Lib.TransitionParamsAlt LevelledHE.Lib.Security

set_option maxRecDepth 3000

/-- Input to the prime-block draws at a given transition. -/
noncomputable def transitionRowsInput (S : LevelledSetup) (p : KeyGenTransitionInput) : TransitionRowsInput :=
  let T := S.paramTable p.1
  (T.t, T.w, transitionExponent p.2.1 T.Q p.2.2.2, transitionPrimes T)

/-- Input to the monomial encryptions once the masks have been drawn. -/
noncomputable def transitionMonomialsInput (S : LevelledSetup) (p : KeyGenTransitionInput)
    (rows : List TransitionRow) : TransitionMonomialInput :=
  let T := S.paramTable p.1
  (T.t, p.2.2.1, T.Rlist, rows.map (·.2.1),
    enumerateDictionary S (p.1, 2 * (p.1 + 2)))

/-- Package the sampled rows and ciphertexts in the frozen public and private representations. -/
def transitionOutput (p : KeyGenTransitionInput) (rows : List TransitionRow) (mons : List ℕ) :
    TransitionData × List (List ℕ) :=
  (⟨p.2.1, p.2.2.1, rows.map (·.1), rows.map (·.2.2), mons⟩, rows.map (·.2.1))

/-- The capped transition program on the ordinary setup branch, with the source totient supplied. -/
noncomputable def transitionProgram (S : LevelledSetup) (p : KeyGenTransitionInput) :
    ProbComp (TransitionData × List (List ℕ)) :=
  if (S.paramTable p.1).testsPass then
    (do
      let rows ← drawTransitionRows (transitionRowsInput S p)
      let mons ← drawTransitionMonomials (transitionMonomialsInput S p rows)
      pure (transitionOutput p rows mons)).run
  else pure (⟨0, 0, [], [], []⟩, [])

private theorem transitionTable_t (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).t = (S.prm lam).t := by
  unfold LevelledSetup.paramTable
  dsimp only

private theorem polyTime_transitionT (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.paramTable lam).t) encUnary encUnary :=
  (unary_t_at_lambda S h).of_enc_eq fun lam => congrArg encUnary (transitionTable_t S lam)

private theorem polyTime_transitionRowsInput (table : ℕ → ParamTable)
    (h : ComputableInPolyTime table encUnary encParamTable)
    (ht : ComputableInPolyTime (fun lam => (table lam).t) encUnary encUnary)
    (hr : ComputableInPolyTime (fun lam => transitionPrimes (table lam)) encUnary (encList encTransitionPrime)) :
    ComputableInPolyTime (fun p : KeyGenTransitionInput =>
      let T := table p.1
      (T.t, T.w, transitionExponent p.2.1 T.Q p.2.2.2, transitionPrimes T))
      encKeyGenTransitionInput encTransitionRowsInput := by
  have hlam : ComputableInPolyTime (fun p : KeyGenTransitionInput => p.1) encKeyGenTransitionInput encUnary :=
    by polytime [encKeyGenTransitionInput]
  have hT := h.comp hlam
  have hN : ComputableInPolyTime (fun p : KeyGenTransitionInput => p.2.1) encKeyGenTransitionInput encNat :=
    by polytime [encKeyGenTransitionInput]
  have hphi : ComputableInPolyTime (fun p : KeyGenTransitionInput => p.2.2.2) encKeyGenTransitionInput encNat :=
    by polytime [encKeyGenTransitionInput]
  have he := polyTime_transitionExponent.comp (hN.prod ((encParamTable_Q_polyTime hT).prod hphi))
  exact (ht.comp hlam).prod ((encParamTable_w_polyTime hT).prod (he.prod (hr.comp hlam)))

private theorem polyTime_transitionMonomialsInput (table : ℕ → ParamTable)
    (h : ComputableInPolyTime table encUnary encParamTable)
    (ht : ComputableInPolyTime (fun lam => (table lam).t) encUnary encUnary)
    (enum : ℕ × ℕ → List (List TransitionVariable))
    (henum : ComputableInPolyTime enum (encProd encUnary encUnary)
      (encList (encList encTransitionVariable))) :
    ComputableInPolyTime (fun p : KeyGenTransitionInput × List TransitionRow =>
      let T := table p.1.1
      (T.t, p.1.2.2.1, T.Rlist, p.2.map (·.2.1),
        enum (p.1.1, 2 * (p.1.1 + 2))))
      (encProd encKeyGenTransitionInput (encList encTransitionRow)) encTransitionMonomialInput := by
  let ei := encProd encKeyGenTransitionInput (encList encTransitionRow)
  have hlam : ComputableInPolyTime (fun p : KeyGenTransitionInput × List TransitionRow => p.1.1) ei encUnary :=
    by polytime [ei, encKeyGenTransitionInput]
  have hT := h.comp hlam
  have hN' : ComputableInPolyTime (fun p : KeyGenTransitionInput × List TransitionRow => p.1.2.2.1)
      ei encNat := by polytime [ei, encKeyGenTransitionInput]
  have hproj : ComputableInPolyTime (fun r : TransitionRow => r.2.1) encTransitionRow (encList encNat) :=
    by polytime [encTransitionRow]
  have hmask := (ComputableInPolyTime.map hproj).comp
    (ComputableInPolyTime.snd encKeyGenTransitionInput (encList encTransitionRow))
  have hnum := ComputableInPolyTime.unary_mul' (.const 2)
    (ComputableInPolyTime.unary_add' hlam (.const 2))
  have hmons := henum.comp (hlam.prod hnum)
  exact (ht.comp hlam).prod (hN'.prod ((encParamTable_Rlist_polyTime hT).prod (hmask.prod hmons)))

private theorem polyTime_transitionOutput :
    ComputableInPolyTime (fun p : (KeyGenTransitionInput × List TransitionRow) × List ℕ =>
      transitionOutput p.1.1 p.1.2 p.2)
      (encProd (encProd encKeyGenTransitionInput (encList encTransitionRow)) (encList encNat))
      encKeyGenTransition := by
  let ei := encProd (encProd encKeyGenTransitionInput (encList encTransitionRow)) (encList encNat)
  have hN : ComputableInPolyTime (fun p : (KeyGenTransitionInput × List TransitionRow) × List ℕ => p.1.1.2.1)
      ei encNat := by polytime [ei, encKeyGenTransitionInput]
  have hN' : ComputableInPolyTime (fun p : (KeyGenTransitionInput × List TransitionRow) × List ℕ => p.1.1.2.2.1)
      ei encNat := by polytime [ei, encKeyGenTransitionInput]
  have hrows : ComputableInPolyTime (fun p : (KeyGenTransitionInput × List TransitionRow) × List ℕ => p.1.2)
      ei (encList encTransitionRow) := by polytime [ei]
  have hA : ComputableInPolyTime (fun r : TransitionRow => r.1)
      encTransitionRow (encList (encList encNat)) := by polytime [encTransitionRow]
  have hf : ComputableInPolyTime (fun r : TransitionRow => r.2.1)
      encTransitionRow (encList encNat) := by polytime [encTransitionRow]
  have hy : ComputableInPolyTime (fun r : TransitionRow => r.2.2)
      encTransitionRow (encList encNat) := by polytime [encTransitionRow]
  have hmons := ComputableInPolyTime.snd (encProd encKeyGenTransitionInput (encList encTransitionRow))
    (encList encNat)
  exact (encTransitionData_mk_polyTime hN hN'
    ((ComputableInPolyTime.map hA).comp hrows) ((ComputableInPolyTime.map hy).comp hrows) hmons).prod
    ((ComputableInPolyTime.map hf).comp hrows)

theorem isPPTOn_transitionProgram (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (hT : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encKeyGenTransitionInput encKeyGenTransition (transitionProgram S) := by
  have htu := polyTime_transitionT S hT
  have hPrimes := polyTime_transitionPrimes S hθ hT
  have henum := polyTime_enumerateDictionary S hθ hT
  have hrows := isPPTOn_drawTransitionRows.preprocess
    (polyTime_transitionRowsInput S.paramTable hT htu hPrimes)
  have hmons := isPPTOn_drawTransitionMonomials.preprocess
    (polyTime_transitionMonomialsInput S.paramTable hT htu _ henum)
  have hmap := hmons.map_with (f := fun p mons => transitionOutput p.1 p.2 mons)
    polyTime_transitionOutput
  have hbind := hrows.bind_with (second := fun p rows =>
    transitionOutput p rows <$> (drawTransitionMonomials (transitionMonomialsInput S p rows)).run) hmap
  have hbody : IsPPTOn encKeyGenTransitionInput encKeyGenTransition (fun p => (do
      let rows ← drawTransitionRows (transitionRowsInput S p)
      let mons ← drawTransitionMonomials (transitionMonomialsInput S p rows)
      pure (transitionOutput p rows mons)).run) := by
    refine hbind.congr fun p => ?_
    simp only [Efficiency.drawRun_bind, Efficiency.drawRun_pure, map_eq_bind_pure_comp,
      Function.comp_def, transitionRowsInput]
  have hlam : ComputableInPolyTime (fun p : KeyGenTransitionInput => p.1) encKeyGenTransitionInput encUnary :=
    by polytime [encKeyGenTransitionInput]
  have htests := (encParamTable_testsPass_polyTime hT).comp hlam
  have hclear := (ComputableInPolyTime.const (encIn := encKeyGenTransitionInput) (encOut := encKeyGenTransition)
    (⟨0, 0, [], [], []⟩, [])).isPPTOn
  have hcond := IsPPTOn.cond htests hbody hclear
  refine hcond.congr fun p => ?_
  simp only [transitionProgram, Function.comp_def]

private theorem zip_aligned {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map (fun x => (f x, g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem transitionRowsInput_eq (S : LevelledSetup) (lam N N' : ℕ) :
    transitionRowsInput S (lam, N, N', N.totient) =
      ((S.prm lam).t, (rList (S.tp lam)).map (S.tp lam).w, decExp N (S.tp lam).Q,
        (rList (S.tp lam)).map fun r => (r, (S.prm lam).d r, tauExp (S.prm lam) r)) := by
  unfold transitionRowsInput
  dsimp only
  rw [transitionPrimes_eq, rList_prm_eq]
  unfold LevelledSetup.paramTable
  dsimp only
  rw [transitionExponent_eq]
  rfl

private theorem drawMasked_as_rows (P : SchemeParams) (e : ℕ) :
    drawMasked P e.testBit =
      (drawTransitionRows (P.t, (rList P.toTransitionParams).map P.w, e,
        (rList P.toTransitionParams).map fun r => (r, P.d r, tauExp P r)) >>= fun rows =>
          pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))) := by
  simp only [drawMasked, drawTransitionRows, zip_aligned, List.mapM_map, Function.comp_def,
    drawTransitionRow]
  rfl

/-- On the ordinary branch, supplying the source totient reproduces exactly the frozen
transition distribution. -/
theorem transitionProgram_law (S : LevelledSetup) (had : Statements.lem_admissible) :
    KeyGenTransitionLaw S (transitionProgram S) := by
  classical
  intro lam N N' hs
  have ht : (S.paramTable lam).testsPass = true := by
    unfold LevelledSetup.paramTable
    dsimp only
    exact decide_eq_true hs
  have hJ : numMonomials (S.tp lam) ≤ 2 * (lam + 2) := by
    have hh := (had S.alpha S.theta S.delta' lam).2 hs
    exact hh.2.2.1.trans hh.2.2.2.le
  have hmasked :
      drawMasked (S.prm lam) (decExp N (S.tp lam).Q).testBit =
      (drawTransitionRows (transitionRowsInput S (lam, N, N', N.totient)) >>= fun rows =>
        pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))) := by
    rw [transitionRowsInput_eq]
    exact drawMasked_as_rows _ _
  apply congrArg ProbComp.eval
  rw [transitionProgram, ite_eq_left ht, drawTransition]
  change (drawTransitionRows (transitionRowsInput S (lam, N, N', N.totient)) >>= _).run =
    (drawMasked (S.prm lam) (decExp N (S.tp lam).Q).testBit >>= _).run
  rw [hmasked]
  simp only [bind_assoc, pure_bind]
  apply congrArg DrawComp.run
  apply congrArg (fun k => drawTransitionRows (transitionRowsInput S (lam, N, N', N.totient)) >>= k)
  funext rows
  have hR : (S.paramTable lam).Rlist = rList (S.tp lam) :=
    (transitionTable_Rlist S lam).trans (rList_prm_eq S lam).symm
  have hT : (S.paramTable lam).t = (S.tp lam).t := rfl
  simp only [transitionMonomialsInput, hR, hT, enumerateDictionary_eq S lam _ hJ,
    drawTransitionMonomials_eq, transitionOutput]
  rfl

end LevelledHE.Lib.Efficiency

end
