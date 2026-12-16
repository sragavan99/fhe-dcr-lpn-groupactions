module

public import LevelledHE.Lib.FHE.ClosedWrapper
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Levelled
import LevelledHE.Sanity.Samplers

/-! Uniform output width of the closed evaluator. -/
@[expose] public section
namespace LevelledHE.Lib.FHE

open Cslib Cslib.Crypto Cslib.Probability

private theorem length_writeLanes (w : ℕ) (xs : List ℕ) :
    (xs.flatMap (writeBits w)).length = w * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Sanity.Levelled.length_writeBits,
      ih, Nat.mul_succ, Nat.add_comm]

private theorem closedGateBundle_length (S : LevelledSetup) (n : ℕ)
    {pub : TransitionPublic (S.tp n)} {ty : NodeType} {operands : List (List ℕ)}
    {count : ℕ} {bundle : List ℕ}
    (h : bundle ∈ OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support)
      (S.closedGateBundle n pub ty operands count)) : bundle.length = count := by
  change bundle ∈ OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support)
    ((List.range count).mapM fun _ => S.closedLane n pub ty operands) at h
  have hlen := (Sanity.Chain.forall₂_of_mem_supportWith_mapM
    (fun _ : ℕ => S.closedLane n pub ty operands) (List.range count) bundle h).length_eq.symm
  simpa only [List.length_range] using hlen

attribute [local irreducible] LevelledHE.LevelledSetup.closedGateBundle

private theorem closedEvalBundles_length (S : LevelledSetup) (n : ℕ)
    {pub : TransitionPublic (S.tp n)} {m : ℕ} {C : NandCircuit m 1} {inputs : Fin m → List ℕ}
    {bundle : List ℕ}
    (h : bundle ∈ OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support)
      (S.closedEvalBundles n pub C inputs)) : bundle.length = (S.prm n).nu := by
  simp only [LevelledSetup.closedEvalBundles, OracleComp.mem_supportWith_bind_iff] at h
  obtain ⟨_, _, h⟩ := h
  exact closedGateBundle_length S n (pub := pub) (ty := .ident) h


/-- Every evaluated ciphertext has the claimed length, including on arbitrary input words. -/
theorem closedScheme_evaluate_length (S : LevelledSetup) (n : ℕ) (pk : List Bool)
    (C : Σ m, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature m 1) (cs : List (List Bool))
    {c : List Bool} (hc : c ∈ (ProbComp.eval ((closedScheme S).evaluate n pk C cs)).support) :
    c.length = Main.ciphertextWidth S n := by
  classical
  change c ∈ (ProbComp.eval (S.closedEval n (closedEvkOfWord S n pk) _ cs).run).support at hc
  rw [Sanity.Samplers.support_run] at hc
  by_cases ht : S.Tests n
  · rw [Main.ciphertextWidth, ite_eq_left ht]
    generalize closedEvkOfWord S n pk = evk at hc
    cases evk with
    | empty | zero =>
      simp only [LevelledSetup.closedEval, ite_eq_left ht,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
      subst c
      exact List.length_replicate
    | key d =>
      simp only [LevelledSetup.closedEval, ite_eq_left ht, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
      obtain ⟨bundle, hb, rfl⟩ := hc
      have hlen : bundle.length = (S.prm n).nu :=
        closedEvalBundles_length S n (pub := d.toPublic (S.tp n)) hb
      rw [length_writeLanes, hlen]
  · simp only [LevelledSetup.closedEval, Main.ciphertextWidth, ite_eq_right ht,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc ⊢
    subst c
    rfl

end LevelledHE.Lib.FHE

end
