module

public import LevelledHE.Lib.Efficiency.CoinPreparation
public import LevelledHE.Lib.Efficiency.DrawnComposition
public import LevelledHE.Statements.lem_admissible
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import LevelledHE.Lib.Efficiency.SlotDrawBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Time

/-! Machines that retain their inputs and attach the coins used by the deterministic procedures.
Adapted from the first version's `Lib/Efficiency/CoinMachines.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt

private abbrev DecInput := ℕ × TransitionData × ℕ
private abbrev SlotInput := ℕ × TransitionData × SlotGate
private abbrev CoinLists := List ℕ × List ℕ
private abbrev encCoinList := encList encNat
private abbrev encCoinLists : CoinLists ↪ List Bool := encProd encCoinList encCoinList

theorem isPPTOn_decPolyWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encDecPolyDrawnInput encDecPolyInput (decPolyWithCoins S) := by
  let ei := encDecPolyDrawnInput
  have hdraw := (isPPTOn_drawDecCoinList S hθ htable).preprocess
    (ComputableInPolyTime.fst encUnary (encProd encTransitionData encNat))
  have hjoin : ComputableInPolyTime
      (fun p : DecInput × List ℕ => (p.1.1, p.1.2.1, p.1.2.2, p.2))
      (encProd ei encCoinList) encDecPolyInput := by
    have hp := ComputableInPolyTime.id' (encIn := encProd ei encCoinList)
    exact hp.fst'.fst'.prod
      (hp.fst'.snd'.fst'.prod (hp.fst'.snd'.snd'.prod hp.snd'))
  exact hdraw.map_with
    (f := fun (a : DecInput) c => (a.1, a.2.1, a.2.2, c)) hjoin

private def isNand : SlotGate → Bool
  | .nand _ _ => true
  | _ => false

private def isIdentity : SlotGate → Bool
  | .id _ => true
  | _ => false

private theorem polyTime_isNand : ComputableInPolyTime isNand encSlotGate encBool := by
  have h := encSlotGate_elim_polyTime (encP := encUnit) (encE := encBool)
    (ComputableInPolyTime.const true) (.const false) (.const false)
  exact (h.comp ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq
    (fun g => by cases g <;> rfl)

private theorem polyTime_isIdentity : ComputableInPolyTime isIdentity encSlotGate encBool := by
  have h := encSlotGate_elim_polyTime (encP := encUnit) (encE := encBool)
    (ComputableInPolyTime.const false) (.const true) (.const false)
  exact (h.comp ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq
    (fun g => by cases g <;> rfl)

/-- The NAND branch draws the two lists independently. Identity and constant gates fill the
unused positions with the full zero list. -/
theorem isPPTOn_slotWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    IsPPTOn encSlotDrawnInput encSlotInput (slotWithCoins S) := by
  let ei := encSlotDrawnInput
  let et := encProd encTransitionData encSlotGate
  have hlam := ComputableInPolyTime.fst encUnary et
  have hgate := (ComputableInPolyTime.snd encTransitionData encSlotGate).comp
    (ComputableInPolyTime.snd encUnary et)
  have hdraw := (isPPTOn_drawDecCoinList S hθ htable).preprocess hlam
  have hzero := (polyTime_zeroCoinList S hθ htable).comp hlam
  have hpair : ComputableInPolyTime (fun p : List ℕ × List ℕ => (p.2, p.1))
      encCoinLists encCoinLists :=
    (ComputableInPolyTime.snd encCoinList encCoinList).prod
      (ComputableInPolyTime.fst encCoinList encCoinList)
  have hnext : IsPPTOn (encProd ei encCoinList) encCoinLists
      (fun p => (fun c₁ => (p.2, c₁)) <$> (drawDecCoinList (S.tp p.1.1)).run) :=
    (hdraw.preprocess (ComputableInPolyTime.fst ei encCoinList)).pair
      (ComputableInPolyTime.snd ei encCoinList)
  have hn := hdraw.bind_with
    (second := fun (a : SlotInput) c₀ =>
      (fun c₁ => (c₀, c₁)) <$> (drawDecCoinList (S.tp a.1)).run) hnext
  have hi := (hdraw.pair hzero).map hpair
  have hc := (hzero.prod hzero).isPPTOn
  have hcoins := IsPPTOn.cond (polyTime_isNand.comp hgate) hn
    (IsPPTOn.cond (polyTime_isIdentity.comp hgate) hi hc)
  have hjoin : ComputableInPolyTime
      (fun p : SlotInput × CoinLists => (p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2))
      (encProd ei encCoinLists) encSlotInput := by
    have hp := ComputableInPolyTime.id' (encIn := encProd ei encCoinLists)
    exact hp.fst'.fst'.prod (hp.fst'.snd'.fst'.prod
      (hp.fst'.snd'.snd'.prod hp.snd'))
  refine (hcoins.map_with (f := fun (a : SlotInput) c =>
    (a.1, a.2.1, a.2.2, c.1, c.2)) hjoin).congr fun ⟨lam, d, gate⟩ => ?_
  cases gate <;> simp only [isNand, isIdentity, Bool.false_eq_true, ite_true, ite_false,
    slotWithCoins, drawSlotCoinLists, drawRun_bind, drawRun_pure, drawRun_map, bind_pure_comp,
    Functor.map_map, Function.comp_apply, map_bind, map_pure]

private abbrev ReadInput := ℕ × TransitionData × ℕ × List ℕ
private abbrev ReadPrepared := ReadInput × (ℕ × List ℕ)
private abbrev encReadPrepared : ReadPrepared ↪ List Bool :=
  encProd encReadDrawnInput (encProd encUnary encCoinList)

private def readR (a : ReadInput) : ℕ := a.2.2.1

private theorem polyTime_readR : ComputableInPolyTime readR encReadDrawnInput encNat := by
  have h := ComputableInPolyTime.id' (encIn := encReadDrawnInput)
  exact h.snd'.snd'.fst'

private def readArgs (a : ReadInput) : ℕ × ℕ := (a.1, readR a)

private theorem polyTime_readArgs :
    ComputableInPolyTime readArgs encReadDrawnInput (encProd encUnary encNat) := by
  have h := ComputableInPolyTime.id' (encIn := encReadDrawnInput)
  exact h.fst'.prod polyTime_readR

private noncomputable def readBudget (S : LevelledSetup) : ReadInput → ℕ :=
  (fun a : ℕ × ℕ => (S.tp a.1).d a.2 * (a.2 - 1)) ∘ readArgs

private theorem polyTime_readBudget (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (readBudget S) encReadDrawnInput encNat :=
  (polyTime_readCoinCount S htable).comp polyTime_readArgs

private noncomputable def prepareRead (S : LevelledSetup) (p : ReadInput × ℕ) : ReadPrepared :=
  (p.1, (S.prm p.1.1).t, List.replicate p.2 p.1.2.2.1)

private theorem polyTime_prepareRead (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (prepareRead S) (encProd encReadDrawnInput encUnary) encReadPrepared := by
  let ei := encReadDrawnInput
  have ha := ComputableInPolyTime.fst ei encUnary
  have hlam := (ComputableInPolyTime.fst encUnary _).comp ha
  have ht := (unary_t_at_lambda S htable).comp hlam
  have hlist := ComputableInPolyTime.replicate (ComputableInPolyTime.snd ei encUnary)
    (polyTime_readR.comp ha)
  exact ha.prod (ht.prod hlist)

private noncomputable def assembleRead (a : ReadPrepared) : ProbComp (ℕ × TransitionData × ℕ × List ℕ × List ℕ) :=
  (fun coins => (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2, coins)) <$>
    (a.2.2.mapM (drawField a.2.1)).run

private theorem isPPTOn_assembleRead : IsPPTOn encReadPrepared encReadInput assembleRead := by
  let ei := encReadPrepared
  have h := isPPTOn_drawFieldList.preprocess
    (ComputableInPolyTime.snd encReadDrawnInput (encProd encUnary encCoinList))
  have hjoin : ComputableInPolyTime
      (fun p : ReadPrepared × List ℕ => (p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2, p.2))
      (encProd ei encCoinList) encReadInput := by
    have hp := ComputableInPolyTime.id' (encIn := encProd ei encCoinList)
    exact hp.fst'.fst'.fst'.prod (hp.fst'.fst'.snd'.fst'.prod
      (hp.fst'.fst'.snd'.snd'.fst'.prod (hp.fst'.fst'.snd'.snd'.snd'.prod hp.snd')))
  exact h.map_with (f := fun (a : ReadPrepared) coins =>
    (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2, coins)) hjoin

private theorem assembleRead_eq (S : LevelledSetup) (a : ReadInput) :
    assembleRead (prepareRead S (a, readBudget S a)) = readWithCoins S a := by
  rcases a with ⟨lam, d, r, ω⟩
  have h := List.mapM_map (m := DrawComp) (l := varTriplesOf (S.tp lam) r)
    (f := fun _ => r) (g := drawField (S.tp lam).t)
  rw [List.map_const', length_varTriplesOf] at h
  have ht : (S.tp lam).t = (S.prm lam).t := rfl
  simpa only [ht, assembleRead, prepareRead, readBudget, readArgs, readR, Function.comp_def,
    readWithCoins, drawReadCoins] using
    congrArg (fun p : DrawComp (List ℕ) => (fun c => (lam, d, r, ω, c)) <$> p.run) h

/-- The binary modulus can be arbitrarily large away from support. Materialize precisely the
requested count with the unary-budget schedule before invoking the capped sampler. -/
theorem timedOn_readWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, TimedOn encReadDrawnInput encReadInput (readWithCoins S)
      S.ReadDrawnSupported (fun _ a => p.eval a.1) := by
  obtain ⟨p, hp⟩ := exists_polynomial_readDrawnInput_length_add_budget S hθ had
  obtain ⟨c, d, hprepare⟩ := timeAndSpace_with_unary_budget (polyTime_readBudget S htable)
    (polyTime_prepareRead S htable) ((0, default, 0, []), 0, [])
  obtain ⟨t, ht, hsample⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    isPPTOn_assembleRead
  obtain ⟨k, e, he⟩ := ht.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (p + 1) * (3 * (p + 1) + 1) ^ d
  let out : Polynomial ℕ := 2 * q + Polynomial.C k * (q + 1) ^ e + 4
  have h := (hsample.preprocess hprepare).congr (fun a => congrArg ProbComp.eval (assembleRead_eq S a))
  refine ⟨out, _, h, ?_⟩
  intro i a ha
  cases i
  have hp' := hp a ha
  have hbound : c * (readBudget S a + 1) *
      (3 * ((encReadDrawnInput a).length + readBudget S a + 1) + 1) ^ d ≤ q.eval a.1 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow]
    change _ + readBudget S a ≤ _ at hp'
    gcongr
    exact (Nat.le_add_left _ _).trans hp'
  have hmid := (hprepare.length_le a).trans hbound
  have ht' : t (prepareRead S (a, readBudget S a)) ≤ k * (q.eval a.1 + 1) ^ e :=
    (he _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmid 1) _))
  simp only [out, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hbound) ht') _

theorem timedOn_decPolyWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, TimedOn encDecPolyDrawnInput encDecPolyInput (decPolyWithCoins S)
      S.DecPolyDrawnSupported (fun _ a => p.eval a.1) := by
  obtain ⟨p, hp⟩ := exists_polynomial_decPolyDrawnInput_length S hθ had
  exact timedOn_of_isPPTOn (isPPTOn_decPolyWithCoins S hθ htable) ⟨p, fun _ a ha => hp a ha⟩

theorem timedOn_slotWithCoins (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, TimedOn encSlotDrawnInput encSlotInput (slotWithCoins S)
      S.SlotDrawnSupported (fun _ a => p.eval a.1) := by
  obtain ⟨p, hp⟩ := exists_polynomial_slotDrawnInput_length S hθ had
  exact timedOn_of_isPPTOn (isPPTOn_slotWithCoins S hθ htable) ⟨p, fun _ a ha => hp a ha⟩

end LevelledHE.Lib.Efficiency

end
