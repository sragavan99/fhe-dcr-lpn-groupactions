module

public import LevelledHE.Lib.SEClosed.Schedule
public import LevelledHE.Lib.SEClosed.LaneTime
public import LevelledHE.Lib.SECycleAlt.InitialStore
import LevelledHE.Lib.SEPairsAlt.ClosedNormalization
import LevelledHE.Lib.SEClosed.Setup
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Sanity.Chain
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Traverse

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Circuits Cslib.Probability
open Lib.SEClosed Lib.SECycleAlt

/-- Operand bundles accepted by the lane machine. -/
def ClosedOperandReady (N : ℕ) (B : List SE.Pair) : Prop :=
  (∃ k, B.length = 2 ^ k) ∧ ∀ c ∈ B, SE.PairInRange N c

/-- The typed lookup used in the frozen closed evaluator. -/
def closedTypedWire {m : ℕ} (C : SE.SchemeCircuit m) (N : ℕ)
    (input : Fin m → List SE.Pair) (prev : Fin C.size → List SE.Pair) :
    Wire m C.size → List SE.Pair
  | .input i => input i
  | .gate g =>
    match (C.program.lines g).op with
    | .const b => [SE.constantPair N b]
    | _ => prev g

/-- The numeric store preserves input and constant slots, realizes the typed history on
completed gates, and has admissible operand bundles at every wire. -/
structure ClosedStoreMatches {m : ℕ} (C : SE.SchemeCircuit m) (N : ℕ)
    (input : Fin m → List SE.Pair) (done : List (ClosedScheduleEntry C))
    (store : List (List SE.Pair)) (prev : Fin C.size → List SE.Pair) : Prop where
  length_eq : store.length = m + C.size
  input_eq : ∀ i : Fin m, store.getD i.val [(1, 1)] = input i
  const_eq : ∀ (g : Fin C.size) (b : Bool), (C.program.lines g).op = .const b →
    store.getD (m + g.val) [(1, 1)] = [SE.constantPair N b]
  done_eq : ∀ e ∈ done, store.getD (m + e.1.val) [(1, 1)] = prev e.1
  ready : ∀ w : Wire m C.size, ClosedOperandReady N (store.getD w.toNat [(1, 1)])

private theorem one_lt_closedModulus {lam N : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N) : 1 < N := by
  refine (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) ?_).trans_le hN.2.1
  change 2 * (SE.params lam).t - 2 ≠ 0
  have := ht.t_ge
  omega

theorem closedInitialStore_matches {lam N m : ℕ} (ht : SE.SetupTests lam)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (C : SE.SchemeCircuit m) (cs : List (List Bool)) :
    ClosedStoreMatches C N
      (fun i => SE.closedInputBundle (SE.params lam).t (SE.params lam).nu N (cs.getD i []))
      [] (closedInitialStore lam N ⟨m, C⟩ cs) (fun _ => []) := by
  refine ⟨closedInitialStore_length .., closedInitialStore_getD_input lam N ⟨m, C⟩ cs,
    fun g b h => closedInitialStore_getD_const lam N ⟨m, C⟩ cs g h, by simp, ?_⟩
  have hNtwo : 2 ≤ N := one_lt_closedModulus ht hN
  have hN2 : 1 < N ^ 2 := one_lt_pow₀ (one_lt_closedModulus ht hN) (by decide)
  intro w
  rw [closedInitialStore_getD_wire]
  cases w with
  | input i => exact closedInputBundle_normalized ht hN (cs.getD i [])
  | gate g =>
    change ClosedOperandReady N (closedInitialGateBundle N (C.program.lines g).op)
    have hfallback : ClosedOperandReady N [(1, 1)] :=
      ⟨⟨0, rfl⟩, fun c hc => (List.mem_singleton.mp hc).symm ▸ ⟨hN2, hN2⟩⟩
    cases (C.program.lines g).op with
    | nand => exact hfallback
    | ident => exact hfallback
    | const b =>
      change ClosedOperandReady N [SE.constantPair N b]
      obtain ⟨μ, hμ⟩ := (correctLane_constantPair (x := 0) hN hNtwo b).1
      exact ⟨⟨0, rfl⟩, fun c hc => (List.mem_singleton.mp hc).symm ▸ hμ.1.1⟩

theorem closedScheduledGate_nonconstant {m : ℕ} {C : SE.SchemeCircuit m}
    {e : ClosedScheduleEntry C} (he : e ∈ SE.closedSchedule C) (b : Bool) :
    (C.program.lines e.1).op ≠ .const b := by
  rw [SE.closedSchedule, List.mem_filterMap] at he
  obtain ⟨g, _, hg⟩ := he
  dsimp only at hg
  split at hg
  · generalize hline : C.program.lines g = line at hg
    obtain ⟨op, wires⟩ := line
    cases op <;> cases hg <;> rw [hline] <;> intro h <;> cases h
  · contradiction

theorem ClosedStoreMatches.lookup {m N : ℕ} {C : SE.SchemeCircuit m}
    {input : Fin m → List SE.Pair} {done : List (ClosedScheduleEntry C)}
    {store : List (List SE.Pair)} {prev : Fin C.size → List SE.Pair}
    (h : ClosedStoreMatches C N input done store prev) (w : Wire m C.size)
    (hw : ∀ g, w = .gate g → (∀ b, (C.program.lines g).op ≠ .const b) →
      ∃ e ∈ done, e.1 = g) :
    store.getD w.toNat [(1, 1)] = closedTypedWire C N input prev w := by
  cases w with
  | input i => exact h.input_eq i
  | gate g =>
    rw [Wire.toNat_gate, closedTypedWire]
    cases hop : (C.program.lines g).op
    · obtain ⟨e, he, rfl⟩ := hw g rfl (fun b hb => by simp only [hop, reduceCtorEq] at hb)
      exact h.done_eq e he
    · obtain ⟨e, he, rfl⟩ := hw g rfl (fun b hb => by simp only [hop, reduceCtorEq] at hb)
      exact h.done_eq e he
    · exact h.const_eq g _ hop

theorem ClosedStoreMatches.commit {m N : ℕ} {C : SE.SchemeCircuit m}
    {input : Fin m → List SE.Pair} {done : List (ClosedScheduleEntry C)}
    {store : List (List SE.Pair)} {prev : Fin C.size → List SE.Pair}
    (h : ClosedStoreMatches C N input done store prev) {e : ClosedScheduleEntry C}
    (he : e ∈ SE.closedSchedule C) {B : List SE.Pair} (hB : ClosedOperandReady N B) :
    ClosedStoreMatches C N input (done ++ [e]) (store.set (m + e.1.val) B)
      (Function.update prev e.1 B) := by
  have hidx : m + e.1.val < store.length := by rw [h.length_eq]; exact Nat.add_lt_add_left e.1.isLt m
  have hlookup (w : Wire m C.size) (hw : w ≠ .gate e.1) :
      (store.set (m + e.1.val) B).getD w.toNat [(1, 1)] = store.getD w.toNat [(1, 1)] :=
    List.getD_set_ne fun heq => hw (Wire.toNat_injective heq.symm)
  refine ⟨List.length_set.trans h.length_eq, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hlookup (.input i) (by simp)).trans (h.input_eq i)
  · intro g b hg
    have hne : (Wire.gate g : Wire m C.size) ≠ .gate e.1 := by
      intro heq
      cases heq
      exact closedScheduledGate_nonconstant he b hg
    exact (hlookup (.gate g) hne).trans (h.const_eq g b hg)
  · intro u hu
    by_cases hug : u.1 = e.1
    · rw [hug, Function.update_self, List.getD_set_self hidx]
    · have hu' : u ∈ done := (List.mem_append.mp hu).resolve_right (fun he' =>
        hug (congrArg Prod.fst (List.mem_singleton.mp he')))
      rw [Function.update_of_ne hug]
      exact (hlookup (.gate u.1) (fun heq => hug (Wire.gate.inj heq))).trans (h.done_eq u hu')
  · intro w
    by_cases hw : w = .gate e.1
    · rw [hw, Wire.toNat_gate, List.getD_set_self hidx]
      exact hB
    · rw [hlookup w hw]
      exact h.ready w

theorem closedLaneInput_supported {lam : ℕ} (ht : SE.SetupTests lam)
    {evk : List Bool} {d : SE.TransitionData}
    (hread : SE.readClosedEvaluationKey (SE.params lam).toTransitionParams (SE.params lam).J evk = some d)
    (nand : Bool) (operands : List (List SE.Pair))
    (hLen : operands.length = (if nand then 2 else 1))
    (hReady : ∀ B ∈ operands, ClosedOperandReady d.N B) :
    closedLaneInput lam d nand operands ∈ SE.LaneInvocationSupported := by
  obtain ⟨hN, hJ, hwidth⟩ := readClosedEvaluationKey_normalized ht hread
  refine ⟨ht, hN, List.length_replicate, ?_, hLen, hReady⟩
  intro T hT
  change T ∈ List.replicate ((SE.params lam).Gamma + 1) d.monomials at hT
  rw [(List.mem_replicate.mp hT).2]
  exact ⟨hJ, hwidth⟩

theorem closedGateBundle_operandReady {lam : ℕ} (ht : SE.SetupTests lam)
    (d : SE.TransitionData) (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams d.N)
    (ty : NodeType) (operands : List (List SE.Pair)) {count : ℕ} (hc : ∃ k, count = 2 ^ k)
    {B : List SE.Pair}
    (hB : B ∈ (SE.closedGateBundle (SE.params lam) (d.toPublic (SE.params lam).toTransitionParams)
      (SE.derivedInputs (d.toPublic (SE.params lam).toTransitionParams)) ty operands count).run.eval.support) :
    ClosedOperandReady d.N B := by
  rw [SE.closedGateBundle, SEInfraAlt.seDrawRun_mapM, ProbComp.mem_support_mapM_iff] at hB
  refine ⟨?_, ?_⟩
  · exact hc.imp fun k hk => hB.length_eq.symm.trans (List.length_range.trans hk)
  · intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    have h := Sanity.Chain.forall₂_getElem hB i (hB.length_eq.symm ▸ hi) hi
    exact closedLane_range ht d hN ty operands h

end LevelledHE.Lib.SEPairsAlt

end
