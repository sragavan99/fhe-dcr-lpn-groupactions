module

public import LevelledHE.Lib.TransitionAlt.DerivedBitReadMachine
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import LevelledHE.Lib.Lanes.TransitionSupport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Iteration.Add

/-! The derived key-bit loop draws one fresh field-three read per wire. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open ComputableInPolyTime
open LevelledHE.Lib.Efficiency LevelledHE.Lib.EfficiencyAlt

/-- The transition and basis width remain fixed. The unfinished indices and reverse
output register record progress through the standard basis. -/
structure DerivedBitState where
  lam : ℕ
  key : TransitionData
  width : ℕ
  todo : List ℕ
  doneRev : List ℕ

enc_structure encDerivedBitState : DerivedBitState where
  lam : encUnary,
  key : encTransitionData,
  width : encUnary,
  todo : (encList encNat),
  doneRev : (encList encNat)

abbrev DerivedBitsInput := ℕ × TransitionData
abbrev encDerivedBitsInput := encProd encUnary encTransitionData

/-- Supported states store the transition's actual basis width and a well-formed key. -/
def DerivedBitReady (S : LevelledSetup) (a : DerivedBitState) : Prop :=
  S.Tests a.lam ∧ a.key.WellFormed (S.tp a.lam) ∧ a.width = 4 * (S.tp a.lam).t

abbrev DerivedBitSupported (S : LevelledSetup) : Unit → Set DerivedBitsInput :=
  fun _ => {a | S.Tests a.1 ∧ a.2.WellFormed (S.tp a.1)}

/-- Homomorphically evaluate the residue-one coefficient row. -/
def derivedReadResult (a : TransitionData × List (List ℤ)) : ℕ :=
  derivedCombine (a.1, a.2.getD 1 [])

/-- Read a basis vector with fresh capped field-three coins, then evaluate its residue-one row. -/
noncomputable def drawDerivedAt (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (width i : ℕ) : ProbComp ℕ :=
  (fun rows => derivedReadResult (d, rows)) <$>
    S.readDrawn (readThreeArgs (lam, d, derivedBasis width i))

theorem drawDerivedAt_eq (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (i : Fin (4 * (S.tp lam).t)) :
    drawDerivedAt S lam d (4 * (S.tp lam).t) i =
      (do
        let coins ← (drawReadCoins (S.tp lam) 3).run
        pure (derivedBit (d.toPublic (S.tp lam)) i (readCoinsOf (S.tp lam) 3 coins))) := by
  rw [drawDerivedAt, readThreeArgs, LevelledSetup.readDrawn, drawRun_bind, map_bind]
  simp only [drawRun_pure, map_pure, derivedReadResult, readThreeRow_eq, derivedCombine_eq]

private theorem derivedReadResult_lt {d : TransitionData} (hd : 0 < d.N')
    (rows : List (List ℤ)) :
    derivedReadResult (d, rows) < d.N' ^ 2 := by
  let : NeZero (d.N' ^ 2) := ⟨pow_ne_zero _ hd.ne'⟩
  unfold derivedReadResult derivedCombine
  exact ZMod.val_lt _

theorem mem_drawDerivedAt_lt (S : LevelledSetup) {lam : ℕ} {d : TransitionData}
    {width i : ℕ} (hd : 0 < d.N') {c : ℕ}
    (hc : c ∈ (drawDerivedAt S lam d width i).eval.support) : c < d.N' ^ 2 := by
  rw [drawDerivedAt, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨rows, _, rfl⟩ := hc
  exact derivedReadResult_lt hd rows

/-- Consume the first index and prepend its ciphertext to the reverse accumulator. -/
def derivedBitStore (a : DerivedBitState) (c : ℕ) : DerivedBitState :=
  { a with todo := a.todo.tail, doneRev := c :: a.doneRev }

/-- The empty list is a completed state. Every other state draws its first index. -/
noncomputable def derivedBitStep (S : LevelledSetup) (a : DerivedBitState) :
    ProbComp DerivedBitState :=
  if a.todo.isEmpty then pure a
  else derivedBitStore a <$> drawDerivedAt S a.lam a.key a.width (a.todo.headD 0)

/-- Initialize the index queue in increasing order. -/
noncomputable def derivedBitInitial (S : LevelledSetup) (a : DerivedBitsInput) : DerivedBitState :=
  let width := 4 * (S.tp a.1).t
  ⟨a.1, a.2, width, List.range width, []⟩

theorem polytime_derivedBitInitial (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (derivedBitInitial S) encDerivedBitsInput encDerivedBitState := by
  have h := id' (encIn := encDerivedBitsInput)
  have hw := unary_mul' (const 4) ((unary_t_at_lambda S htable).comp h.fst')
  exact encDerivedBitState_mk_polyTime h.fst' h.snd' hw (range_binary.comp hw) (const [])

private theorem iterate_derivedBitStep (S : LevelledSetup) (lam : ℕ) (d : TransitionData)
    (width : ℕ) (todo doneRev : List ℕ) :
    OracleComp.iterate todo.length (derivedBitStep S) ⟨lam, d, width, todo, doneRev⟩ =
      (do
        let cs ← todo.mapM (drawDerivedAt S lam d width)
        pure ⟨lam, d, width, [], cs.reverse ++ doneRev⟩) := by
  induction todo generalizing doneRev with
  | nil => simp only [List.length_nil, OracleComp.iterate_zero, List.mapM_nil, pure_bind,
      List.reverse_nil, List.nil_append]
  | cons i todo ih =>
    simp only [List.length_cons, OracleComp.iterate_succ_bind,
      derivedBitStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      bind_map_left, derivedBitStore, List.tail_cons, List.mapM_cons, bind_assoc]
    apply congrArg (fun remainder => drawDerivedAt S lam d width i >>= remainder)
    funext c
    have he := ih (c :: doneRev)
    simpa only [map_pure, pure_bind, List.reverse_cons, List.append_assoc,
      List.singleton_append] using he

/-- Reversing the final register returns exactly the frozen fresh-coin draw in wire order. -/
theorem derivedBitLoop_eq (S : LevelledSetup) (a : DerivedBitsInput) :
    (fun s : DerivedBitState => s.doneRev.reverse) <$>
      OracleComp.iterate (derivedBitInitial S a).todo.length (derivedBitStep S) (derivedBitInitial S a) =
      (drawDerivedBits (a.2.toPublic (S.tp a.1))).run := by
  let width := 4 * (S.tp a.1).t
  change (fun s : DerivedBitState => s.doneRev.reverse) <$>
      OracleComp.iterate (List.range width).length (derivedBitStep S)
        ⟨a.1, a.2, width, List.range width, []⟩ = _
  rw [iterate_derivedBitStep]
  simp only [List.append_nil, map_bind, map_pure, List.reverse_reverse, bind_pure,
    drawDerivedBits, drawRun_mapM, drawRun_bind, drawRun_pure]
  rw [← List.map_coe_finRange_eq_range, List.mapM_map]
  apply congrArg (fun f : Fin width → ProbComp ℕ => (List.finRange width).mapM f)
  funext i
  exact drawDerivedAt_eq S a.1 a.2 i

private def derivedStateReadArgs (a : DerivedBitState) : ReadThreeInput :=
  (a.lam, a.key, derivedBasis a.width (a.todo.headD 0))

private theorem polytime_derivedStateReadArgs :
    ComputableInPolyTime derivedStateReadArgs encDerivedBitState encReadThreeInput := by
  have h := id' (encIn := encDerivedBitState)
  have hi := listHeadDWithInput (encDerivedBitState_todo_polyTime h) (const 0)
  have hω := polytime_derivedBasis.comp ((encDerivedBitState_width_polyTime h).prod hi)
  exact (encDerivedBitState_lam_polyTime h).prod ((encDerivedBitState_key_polyTime h).prod hω)

private theorem polytime_derivedReadRow :
    ComputableInPolyTime (fun q : DerivedBitState × List (List ℤ) =>
      (q.1.key, q.2.getD 1 [])) (encProd encDerivedBitState encIntLists) encDerivedCombineInput := by
  have h := id' (encIn := encProd encDerivedBitState encIntLists)
  exact (encDerivedBitState_key_polyTime h.fst').prod
    (listGetD_binary [] h.snd' (const (encOut := encNat) 1))

private theorem polytime_derivedBitStore :
    ComputableInPolyTime (fun q : DerivedBitState × ℕ => derivedBitStore q.1 q.2)
      (encProd encDerivedBitState encNat) encDerivedBitState := by
  have h := id' (encIn := encProd encDerivedBitState encNat)
  exact encDerivedBitState_mk_polyTime (encDerivedBitState_lam_polyTime h.fst')
    (encDerivedBitState_key_polyTime h.fst') (encDerivedBitState_width_polyTime h.fst')
    ((listTail encNat).comp (encDerivedBitState_todo_polyTime h.fst'))
    (cons' h.snd' (encDerivedBitState_doneRev_polyTime h.fst'))

private theorem tidy_derivedCombine :
    ∃ p : Polynomial ℕ, TidyTimedOn encDerivedCombineInput encNat (fun a => pure (derivedCombine a))
      (fun _ : Unit => {a | 0 < a.1.N'}) (fun _ a => p.eval (encDerivedCombineInput a).length) := by
  obtain ⟨p, hp⟩ := detTimedOn_derivedCombine
  obtain ⟨c, h⟩ := TidyTimedOn.of_det hp
  exact ⟨Polynomial.C c * (p + 1), by
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
      using h⟩

private theorem tidy_derivedBitDraw (S : LevelledSetup) {p : Polynomial ℕ}
    (hread : TidyTimedOn encReadThreeInput encIntLists (fun a => S.readDrawn (readThreeArgs a))
      (readThreeSupported S) (fun _ a => p.eval (encReadThreeInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encDerivedBitState encNat
      (fun a => drawDerivedAt S a.lam a.key a.width (a.todo.headD 0))
      (fun _ : Unit => {a | DerivedBitReady S a}) (fun _ a => q.eval (encDerivedBitState a).length) := by
  let U : Unit → Set DerivedBitState := fun _ => {a | DerivedBitReady S a}
  obtain ⟨r, hread'⟩ := hread.preprocess_polytime (U := U) polytime_derivedStateReadArgs
    (fun _ a ha => by
      obtain ⟨ht, hk, hw⟩ := ha
      simp only [derivedStateReadArgs, hw]
      exact derivedBasis_readThreeSupported S ht hk _)
  obtain ⟨k, hpair⟩ := hread'.pair (id' (encIn := encDerivedBitState))
  have hpair' : TidyTimedOn encDerivedBitState (encProd encDerivedBitState encIntLists)
      (fun a => (fun rows => (a, rows)) <$> S.readDrawn (readThreeArgs (derivedStateReadArgs a)))
      U (fun _ a => (k + r).eval (encDerivedBitState a).length) := by
    simpa only [Polynomial.eval_add] using hpair
  obtain ⟨_, hrow⟩ := hpair'.map_polytime polytime_derivedReadRow
  obtain ⟨_, hcombine⟩ := tidy_derivedCombine
  obtain ⟨q, h⟩ := hrow.bind_polynomial hcombine (fun _ a ha b hb => by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨rows, hr, rfl⟩ := hb
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact Lanes.modulus_pos ha.2.1.2.1)
  refine ⟨q, h.congr fun a => ?_⟩
  simp only [bind_pure_comp, Functor.map_map,
    derivedReadResult, drawDerivedAt, derivedStateReadArgs]

theorem tidy_derivedBitStep (S : LevelledSetup) {p : Polynomial ℕ}
    (hread : TidyTimedOn encReadThreeInput encIntLists (fun a => S.readDrawn (readThreeArgs a))
      (readThreeSupported S) (fun _ a => p.eval (encReadThreeInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encDerivedBitState encDerivedBitState (derivedBitStep S)
      (fun _ : Unit => {a | DerivedBitReady S a}) (fun _ a => q.eval (encDerivedBitState a).length) := by
  let U : Unit → Set DerivedBitState := fun _ => {a | DerivedBitReady S a}
  obtain ⟨r, hdraw⟩ := tidy_derivedBitDraw S hread
  obtain ⟨k, hp⟩ := hdraw.pair (id' (encIn := encDerivedBitState))
  have hp' : TidyTimedOn encDerivedBitState (encProd encDerivedBitState encNat)
      (fun a => (fun c => (a, c)) <$> drawDerivedAt S a.lam a.key a.width (a.todo.headD 0))
      U (fun _ a => (k + r).eval (encDerivedBitState a).length) := by
    simpa only [Polynomial.eval_add] using hp
  obtain ⟨_, hdrawStore⟩ := hp'.map_polytime polytime_derivedBitStore
  obtain ⟨_, hid⟩ := TidyTimedOn.of_polyTime (U := U) (id' (encIn := encDerivedBitState))
  have htest := (listIsEmpty' encNat).comp (encDerivedBitState_todo_polyTime id')
  obtain ⟨q, h⟩ := TidyTimedOn.cond_polynomial htest hid hdrawStore (U := U)
    (fun _ a ha => by split <;> exact ha)
  refine ⟨q, h.congr fun a => ?_⟩
  simp only [derivedBitStep, Function.comp_apply, Functor.map_map]

end LevelledHE.Lib.TransitionAlt

end
