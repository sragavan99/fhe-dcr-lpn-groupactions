module

public import LevelledHE.Lib.AmpSize.Rounds
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords

/-! Explicit-time composition of realizer phases for the amplifier. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open Turing.MultiTapePTM.Internal.Oracle

/-- A bounded fair-bit sampler can run as a clean phase at a polynomial in its own input length. -/
theorem exists_tidy_sample_of_ppt {α β Op : Type} [DecidableEq Op] [Finite Op]
    {ei : α ↪ List Bool} {eo : β ↪ List Bool} {prog : α → ProbComp β}
    (h : IsPPTOn ei eo prog) :
    ∃ c d, ComputesTidilyInTimeOn (Operation := Op) ei eo
      (fun a => c * ((ei a).length + 1) ^ d) (fun a => ProbOracleComp.sample (prog a)) :=
  (h.isOraclePPTOn (Operation := Op)).oraclePhase.exists_tidy_clock

/-- A tidy phase with no external oracle realizes the corresponding closed program. -/
theorem computesInTimeOn_of_tidy_sample {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {prog : α → ProbComp β} {t : α → ℕ}
    (h : ComputesTidilyInTimeOn (Operation := Empty) ei eo t
      (fun a => ProbOracleComp.sample (prog a))) :
    ComputesInTimeOn ei eo t prog := by
  obtain ⟨_, _, _, _, M, hM⟩ := h
  refine ⟨_, _, inferInstance, M, fun a => ?_⟩
  have htidy : M.ComputesTidily (ei a) (t a) (ProbOracleComp.sample (eo <$> prog a)) := by
    simpa only [ProbOracleComp.sample_map] using hM a
  exact ⟨by simpa only [ProbComp.eval_map] using htidy.eval_runClosed_sample.symm,
    htidy.closed_halted⟩

/-- Charge the cost of computing a phase's input and then its own clock. -/
theorem exists_tidy_preprocess_inO {α β γ Op : Type} [DecidableEq Op] [Finite Op]
    {ei : α ↪ List Bool} {em : β ↪ List Bool} {eo : γ ↪ List Bool}
    {f : α → β} {prog : β → FunctionOracleComp Op γ} {T S : α → ℕ} {t : β → ℕ}
    (h : ComputesTidilyInTimeOn em eo t prog)
    (hf : ComputableInO f ei em T S) :
    ∃ c, ComputesTidilyInTimeOn ei eo (fun a => c * (T a + t (f a) + 1))
      (fun a => prog (f a)) := by
  obtain ⟨c, hp⟩ := exists_tidy_pure_of_inO (Op := Op) hf
  have hb := hp.bind (u := fun a => t (f a)) h (fun a _ _ _ z hz => by
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    rw [congrArg Prod.fst hz])
  simp only [pure_bind] at hb
  refine ⟨5 * c + 10, hb.mono fun a => ?_⟩
  have hpre := Nat.mul_le_mul_left (5 * c) (show T a + 1 ≤ T a + t (f a) + 1 by omega)
  have ht := Nat.mul_le_mul_left 10 (show t (f a) + 1 ≤ T a + t (f a) + 1 by omega)
  rw [Nat.add_mul]
  calc
    5 * (c * (T a + 1)) + t (f a) + 9 ≤ 5 * (c * (T a + 1)) + 10 * (t (f a) + 1) := by omega
    _ ≤ (5 * c) * (T a + t (f a) + 1) + 10 * (T a + t (f a) + 1) := by
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add hpre ht

/-- Charge the original phase and the largest cost of computing a function of its output. -/
theorem exists_tidy_map_inO {α β γ Op : Type} [DecidableEq Op] [Finite Op]
    {ei : α ↪ List Bool} {em : β ↪ List Bool} {eo : γ ↪ List Bool}
    {prog : α → FunctionOracleComp Op β} {f : β → γ} {t u : α → ℕ} {T S : β → ℕ}
    (h : ComputesTidilyInTimeOn ei em t prog) (hf : ComputableInO f em eo T S)
    (hu : ∀ a (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) s,
      ∀ z ∈ (ProbOracleComp.runWith oracle (prog a) s).support, T z.1 ≤ u a) :
    ∃ c, ComputesTidilyInTimeOn ei eo (fun a => c * (t a + u a + 1))
      (fun a => f <$> prog a) := by
  obtain ⟨c, hp⟩ := exists_tidy_pure_of_inO (Op := Op) hf
  have hb := h.bind (u := fun a => c * (u a + 1)) hp (fun a State oracle s z hz =>
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (hu a State oracle s z hz) 1))
  simp only [bind_pure_comp] at hb
  refine ⟨c + 14, hb.mono fun a => ?_⟩
  have hc := Nat.mul_le_mul_left c (show u a + 1 ≤ t a + u a + 1 by omega)
  have ht := Nat.mul_le_mul_left 14 (show t a + 1 ≤ t a + u a + 1 by omega)
  rw [Nat.add_mul]
  calc
    5 * t a + c * (u a + 1) + 9 ≤ c * (u a + 1) + 14 * (t a + 1) := by omega
    _ ≤ _ := Nat.add_le_add hc ht

/-- Run a phase on the first component of a framed pair. The second component is copied within a
linear clock even when the phase itself has a polynomial cost on its smaller input. -/
theorem exists_tidy_with_context {α β σ Op : Type} [DecidableEq Op]
    {ei : α ↪ List Bool} {eo : β ↪ List Bool} {ec : σ ↪ List Bool}
    {prog : α → FunctionOracleComp Op β} {t width : α → ℕ}
    (h : ComputesTidilyInTimeOn ei eo t prog)
    (hwidth : ∀ a (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) s,
      ∀ z ∈ (ProbOracleComp.runWith oracle (prog a) s).support, (eo z.1).length ≤ width a) :
    ∃ c, ComputesTidilyInTimeOn (encProd ei ec) (encProd eo ec)
      (fun p => c * (t p.1 + width p.1 + (encProd ei ec p).length + 1))
      (fun p => (fun b => (b, p.2)) <$> prog p.1) := by
  let input := encProd ei ec
  let read (p : α × σ) := (input p).length
  let finish (p : α × σ) := 2 * (ec p.2).length + 1 + width p.1
  have hkeep : ComputableInO (fun p : α × σ => delimit (ec p.2)) input encBits read read :=
    ComputableInO.of_linear ((ComputableInDegree.of_delimit (encIn := ec) (encMid := encBits)
      (f := fun b => delimit (ec b)) (fun _ => rfl)).comp
      (ComputableInDegree.snd ei ec))
  have hpost : ComputableInO (fun p : σ × β => (p.2, p.1)) (encProd ec eo) (encProd eo ec)
      (fun p => (encProd ec eo p).length) (fun p => (encProd ec eo p).length) :=
    ComputableInO.of_linear ((ComputableInDegree.snd ec eo).prod (ComputableInDegree.fst ec eo))
  obtain ⟨c, hc⟩ := LevelledHE.Lib.AmpSizeAlt.exists_computesTidily_map_with_retained
    (finish := finish) h (ComputableInO.fst ei ec) hkeep hpost (fun p State oracle s z hz => by
      simp only [Cslib.Encoding.length_encProd, finish]
      have hlen := hwidth p.1 State oracle s z hz
      omega)
  refine ⟨3 * c, hc.mono fun p => ?_⟩
  rw [Nat.mul_comm 3 c, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [finish, Cslib.Encoding.length_encProd]
  omega

end LevelledHE.Lib.AmpSize

end
