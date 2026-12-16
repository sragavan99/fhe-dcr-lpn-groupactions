module

public import LevelledHE.Lib.TransitionAlt.DerivedBitLoop
import LevelledHE.Lib.Lanes.TransitionSupport
import LevelledHE.Lib.FHE.ClosedCountdown
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen

/-! Exact sampling of the encrypted key bits with a polynomial supported clock. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime Polynomial
open LevelledHE.Lib.EfficiencyAlt

private theorem derived_bit_state_nonempty (a : DerivedBitState) : encDerivedBitState a ≠ [] := by
  have h : 0 < (encDerivedBitState a).length := by enc_len [encDerivedBitState_apply]
  exact List.ne_nil_of_length_pos h

private theorem derived_bit_step_decreases (S : LevelledSetup) (a : DerivedBitState)
    (ha : 0 < a.todo.length) (b : DerivedBitState) (hb : b ∈ (derivedBitStep S a).eval.support) :
    b.todo.length + 1 = a.todo.length := by
  cases ht : a.todo with
  | nil => simp [ht] at ha
  | cons i tail =>
    simp only [derivedBitStep, ht, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨c, _, rfl⟩ := hb
    simp only [derivedBitStore, ht, List.tail_cons, List.length_cons]

private structure DerivedBitInvariant (S : LevelledSetup) (initial a : DerivedBitState) :
    Prop where
  ready : DerivedBitReady S a
  lam_eq : a.lam = initial.lam
  key_eq : a.key = initial.key
  width_eq : a.width = initial.width
  todo_sublist : a.todo.Sublist initial.todo
  done_length_le : a.doneRev.length ≤ initial.todo.length + initial.doneRev.length - a.todo.length
  done_size_le : ∀ c ∈ a.doneRev, (encNat c).length ≤ 2 * (encDerivedBitState initial).length

private theorem derived_bit_initial_invariant (S : LevelledSetup) (a : DerivedBitState)
    (ha : DerivedBitReady S a) : DerivedBitInvariant S a a := by
  refine ⟨ha, rfl, rfl, rfl, List.Sublist.refl _, by omega, ?_⟩
  intro c hc
  have h := length_le_encList_of_mem encNat hc
  enc_len [encDerivedBitState_apply]

private theorem derived_bit_step_invariant (S : LevelledSetup) {initial a b : DerivedBitState}
    (ha : DerivedBitInvariant S initial a) (hb : b ∈ (derivedBitStep S a).eval.support) :
    DerivedBitInvariant S initial b := by
  cases ht : a.todo with
  | nil =>
    simp only [derivedBitStep, ht, List.isEmpty_nil, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst b
    exact ha
  | cons i tail =>
    simp only [derivedBitStep, ht, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    refine ⟨ha.ready, ha.lam_eq, ha.key_eq, ha.width_eq,
      (List.tail_sublist _).trans ha.todo_sublist, ?_, ?_⟩
    · have hcount := ha.done_length_le
      have hlen := ha.todo_sublist.length_le
      simp only [derivedBitStore, ht, List.tail_cons, List.length_cons] at hcount hlen ⊢
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have hp := Lanes.modulus_pos ha.ready.2.1.2.1
        have hlt := mem_drawDerivedAt_lt S hp hc
        have hN' : (encNat initial.key.N').length ≤ (encDerivedBitState initial).length := by
          enc_len [encDerivedBitState_apply, encTransitionData_apply]
        have hmul := length_encNat_mul_le initial.key.N' initial.key.N'
        rw [← pow_two] at hmul
        rw [ha.key_eq] at hlt
        exact (length_encNat_mono hlt.le).trans (hmul.trans (by omega))
      · exact ha.done_size_le x hx

private theorem derived_bit_prefix_bound (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ a : DerivedBitState, DerivedBitReady S a → ∀ i : ℕ,
      ∀ b ∈ (ProbComp.eval (OracleComp.iterate i (derivedBitStep S) a)).support,
        DerivedBitReady S b ∧ (encDerivedBitState b).length ≤ p.eval (encDerivedBitState a).length := by
  let p : Polynomial ℕ := 2 * (4 * X + X * (4 * X + 1)) + 4
  refine ⟨p, ?_⟩
  intro a ha i b hb
  have h := ProbComp.iterate_invariant i (derivedBitStep S) a
    (fun _ s => DerivedBitInvariant S a s) (derived_bit_initial_invariant S a ha)
    (fun _ _ _ hs _ ht => derived_bit_step_invariant S hs ht) b hb
  refine ⟨h.ready, ?_⟩
  let n := (encDerivedBitState a).length
  have hlam : b.lam ≤ n := by rw [h.lam_eq]; dsimp [n]; enc_len [encDerivedBitState_apply]
  have hkey : (encTransitionData b.key).length ≤ n := by rw [h.key_eq]; dsimp [n]; enc_len [encDerivedBitState_apply]
  have hw : b.width ≤ n := by rw [h.width_eq]; dsimp [n]; enc_len [encDerivedBitState_apply]
  have ht : (encList encNat b.todo).length ≤ n :=
    (length_encList_sublist _ h.todo_sublist).trans (by dsimp [n]; enc_len [encDerivedBitState_apply])
  have htodo := length_le_length_encList encNat a.todo
  have hdone := length_le_length_encList encNat a.doneRev
  have hcount : b.doneRev.length ≤ n := by
    have hle := h.done_length_le.trans (Nat.sub_le _ _)
    dsimp [n]
    enc_len [encDerivedBitState_apply]
  have hentries := (length_encList_le encNat b.doneRev (b := 2 * n) h.done_size_le).trans
    (Nat.mul_le_mul_right _ hcount)
  change (encDerivedBitState b).length ≤ p.eval n
  simp only [p, eval_ofNat, eval_add, eval_mul, eval_X, eval_one]
  have hh := hentries
  rw [show 2 * (2 * n) = 4 * n by omega] at hh
  enc_len [encDerivedBitState_apply]

private theorem polytime_derivedBitTest :
    ComputableInPolyTime (fun a : DerivedBitState => if a.todo.length = 0 then [] else [true])
      encDerivedBitState encBits := by
  have h := (listIsEmpty' encNat).comp (encDerivedBitState_todo_polyTime id')
  refine (ite h (const (encOut := encBits) []) (const [true])).of_enc_eq fun a => ?_
  simp only [Function.comp_apply, List.isEmpty_iff_length_eq_zero]

private theorem tidy_derivedBitCountdown (S : LevelledSetup) {p : Polynomial ℕ}
    (hread : TidyTimedOn encReadThreeInput encIntLists (fun a => S.readDrawn (readThreeArgs a))
      (readThreeSupported S) (fun _ a => p.eval (encReadThreeInput a).length)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encDerivedBitState encDerivedBitState
      (fun a => OracleComp.iterate a.todo.length (derivedBitStep S) a)
      (fun _ : Unit => {a | DerivedBitReady S a}) (fun _ a => q.eval (encDerivedBitState a).length) := by
  obtain ⟨_, hStep⟩ := tidy_derivedBitStep S hread
  obtain ⟨B, hB⟩ := derived_bit_prefix_bound S
  refine FHE.tidy_countdown_polynomial (B := B) hStep polytime_derivedBitTest
    derived_bit_state_nonempty (derived_bit_step_decreases S) ?_ ?_
  · intro a _
    have h := length_le_length_encList encNat a.todo
    enc_len [encDerivedBitState_apply]
  · intro a ha i _ b hb
    exact hB a ha i b hb

/-- The same exact sampling program draws all derived ciphertexts, with a polynomial bound on
the encoding length for every transition supported by the FHE key generator. -/
theorem tidy_drawDerivedBits (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) {p : Polynomial ℕ}
    (hgiven : DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported (fun _ a => p.eval a.1)) :
    ∃ q : Polynomial ℕ, TidyTimedOn encDerivedBitsInput (encList encNat)
      (fun a : DerivedBitsInput => (drawDerivedBits (a.2.toPublic (S.tp a.1))).run)
      (DerivedBitSupported S) (fun _ a => q.eval (encDerivedBitsInput a).length) := by
  obtain ⟨_, hread⟩ := tidy_readThreeDrawn S hθ htable hgiven
  obtain ⟨_, hloop⟩ := tidy_derivedBitCountdown S hread
  obtain ⟨_, hfinish⟩ := hloop.map_polytime
    ((listReverse encNat).comp (encDerivedBitState_doneRev_polyTime id'))
  obtain ⟨q, h⟩ := hfinish.preprocess_polytime (U := DerivedBitSupported S)
    (polytime_derivedBitInitial S htable) (fun _ a ha => ⟨ha.1, ha.2, rfl⟩)
  exact ⟨q, h.congr fun a => congrArg ProbComp.eval (derivedBitLoop_eq S a)⟩

end LevelledHE.Lib.TransitionAlt

end
