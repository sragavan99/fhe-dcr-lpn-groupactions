/-
The composition proof adapts Samuel Schlesinger's `tidy_map_with_retained` from
`CslibFrontier/Computability/Probabilistic/Oracle/Time/Capture.lean` (Apache 2.0).
-/

module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-! Explicit-time composition of a tidy call with a retained word. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM

private theorem tidy_of_inO {α β Operation : Type} [DecidableEq Operation] {ei : α ↪ List Bool}
    {eo : β ↪ List Bool} {f : α → β} {T S : α → ℕ} (h : ComputableInO f ei eo T S) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapePTM k Bool Q Operation) (c : ℕ),
      ∀ a, M.ComputesTidily (ei a) (c * (T a + 1)) (pure (eo (f a))) := by
  obtain ⟨c, ⟨_, _, _, tm, htm⟩, _⟩ := Turing.MultiTapeTM.Internal.NormalForm.inO h
  exact ⟨_, _, inferInstance, ofDeterministic tm, c, fun a =>
    ComputesTidily.of_deterministic (htm a)⟩

/-- Prepare a tidy oracle call, retain a separate framed word, and use both in a deterministic
continuation. The clock charges preparation and copying, the call at its prepared input, and
the continuation's largest cost on the support of the call. -/
theorem exists_computesTidily_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → FunctionOracleComp Operation γ} {time : β → ℕ} {read finish Sp Sk : α → ℕ}
    {T S : σ × γ → ℕ}
    (hp : Internal.Oracle.ComputesTidilyInTimeOn small result time prog)
    (hprepare : ComputableInO prepare input small read Sp)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read Sk)
    (hpost : ComputableInO post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c, Internal.Oracle.ComputesTidilyInTimeOn input output
      (fun a => c * (read a + time (prepare a) + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨hops, kn, Qn, hqn, N, hn⟩ := hp
  let := hops
  obtain ⟨kp, Qp, hqp, P, cp, hP⟩ := tidy_of_inO (Operation := Operation) hprepare
  obtain ⟨kf, Qf, hqf, F, cf, hF⟩ := tidy_of_inO (Operation := Operation) hkeep
  obtain ⟨ke, Qe, hqe, E, ce, hE⟩ := tidy_of_inO (Operation := Operation) hpost
  let M := E.tidyComp (appendPTM F (N.tidyComp P true)) true
  refine ⟨25 * cp + 5 * cf + ce + 59, hops, _, _, inferInstance, M, fun a => ?_⟩
  let src := prepare a
  let firstTime := cp * (read a + 1)
  let copyTime := cf * (read a + 1)
  let coreTime := time src
  let total := copyTime + (5 * firstTime + coreTime + 9)
  have hprep : P.ComputesTidily (input a) firstTime (small <$> (pure src :
      FunctionOracleComp Operation β)) := by simpa [src, firstTime] using hP a
  have hcore := ComputesTidily.comp_encoded small true hprep
    (prog₂ := fun v => result <$> prog v) (t₂ := coreTime) (tm₂ := N)
    (fun b State oracle s s' hb => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hb
      obtain ⟨rfl, _⟩ := Prod.mk.inj hb
      exact hn _)
  have hboth := (hF a).append (tm₂ := N.tidyComp P true)
    (prog₂ := fun _ => result <$> prog src)
    (t₂ := 5 * firstTime + coreTime + 9) (fun _ _ _ _ _ _ => by simpa using hcore)
  let outProg := (fun b => (keep a, b)) <$> prog src
  have hpair : (appendPTM F (N.tidyComp P true)).ComputesTidily (input a) total
      (encProd frame result <$> outProg) := by
    simpa only [outProg, total, copyTime, encBits, Function.Embedding.coe_refl, id_eq,
      pure_bind, Functor.map_map, encProd_apply, Function.comp_def] using hboth
  have hlast := ComputesTidily.comp_encoded (encProd frame result) true hpair (tm₂ := E)
    (prog₂ := fun ab => pure (output (post ab))) (t₂ := ce * (finish a + 1))
    (fun ab State oracle s s' hab => by
      rw [show outProg = (fun b => (keep a, b)) <$> prog src from rfl,
        ProbOracleComp.runWith_map] at hab
      obtain ⟨⟨b, t⟩, hb, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (hE _).mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (hfinish a State oracle s (b, t) hb) 1)))
  refine (hlast.mono ?_).congr fun _ _ _ => ?_
  · dsimp only [total, firstTime, copyTime, coreTime, src]
    nlinarith [Nat.zero_le (read a), Nat.zero_le (finish a),
      Nat.zero_le (time (prepare a))]
  · simp only [outProg, bind_pure_comp, Functor.map_map]
    rfl

end LevelledHE.Lib.AmpSizeAlt

end
