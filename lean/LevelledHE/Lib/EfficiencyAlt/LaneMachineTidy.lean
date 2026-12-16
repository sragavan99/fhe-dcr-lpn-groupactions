module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-! Closed explicit-time certificates whose machines can be reused as clean phases. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM
open Turing.MultiTapePTM.Internal.Oracle

/-- An exact clean realization on every typed input with a time bound on supported inputs. -/
def TidyTimedOn {ι α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (f : α → ProbComp β) (U : ι → Set α) (bound : ι → α → ℕ) : Prop :=
  ∃ T, ComputesTidilyInTimeOn (Operation := Empty) encIn encOut T
    (fun a => ProbOracleComp.sample (f a)) ∧
    ∀ i a, a ∈ U i → T a ≤ bound i a

theorem TidyTimedOn.toTimedOn {ι α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → ProbComp β} {U : ι → Set α} {p : ι → α → ℕ}
    (h : TidyTimedOn encIn encOut f U p) : TimedOn encIn encOut f U p := by
  obtain ⟨t, ⟨_, k, Q, fin, M, hM⟩, hp⟩ := h
  refine ⟨t, ⟨k, Q, fin, M, fun a => ?_⟩, hp⟩
  have ha := hM a
  rw [← ProbOracleComp.sample_map] at ha
  exact ⟨by rw [ha.eval_runClosed_sample, ProbComp.eval_map], ha.closed_halted⟩

theorem TidyTimedOn.congr {ι α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → ProbComp β} {U : ι → Set α} {p : ι → α → ℕ}
    (h : TidyTimedOn encIn encOut f U p) (heq : ∀ a, (f a).eval = (g a).eval) :
    TidyTimedOn encIn encOut g U p := by
  obtain ⟨t, ⟨hop, k, Q, fin, M, hM⟩, hp⟩ := h
  exact ⟨t, ⟨hop, k, Q, fin, M, fun a => (hM a).congr fun State oracle s => by
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, heq a]⟩, hp⟩

/-- A globally polynomial-time sampler is reusable as a clean phase with a polynomial clock. -/
theorem TidyTimedOn.of_isPPTOn {ι α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → ProbComp β} {U : ι → Set α} {size : ι → α → ℕ}
    (h : IsPPTOn encIn encOut f)
    (hlen : ∃ q : Polynomial ℕ, ∀ i a, a ∈ U i → (encIn a).length ≤ q.eval (size i a)) :
    ∃ p : Polynomial ℕ, TidyTimedOn encIn encOut f U (fun i a => p.eval (size i a)) := by
  obtain ⟨c, d, hM⟩ := (h.isOraclePPTOn (Operation := Empty)).oraclePhase.exists_tidy_clock
  obtain ⟨q, hq⟩ := hlen
  refine ⟨Polynomial.C c * (q + 1) ^ d, _, hM, fun i a ha => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (hq i a ha) 1) d)

/-- A deterministic realization can be made tidy with overhead linear in its time. -/
theorem tidy_time_of_deterministic {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ c, ComputesTidilyInTimeOn (Operation := Empty) encIn encOut (fun a => c * (t a + 1))
      (fun a => pure (f a)) := by
  obtain ⟨k, State, fin, M, hM⟩ := h
  refine ⟨5 * k + 6, inferInstance, _, _, inferInstance, ofDeterministic (tidy false true M),
    fun a => ?_⟩
  have ht := ((hM a).space_linear).computesTidily_tidy Bool.false_ne_true
  have hp := ComputesTidily.of_deterministic (Operation := Empty) ht
  have ht' : 2 * t a + 3 * (k * t a + k) + 2 * k + 4 ≤ (5 * k + 6) * (t a + 1) := by
    nlinarith
  simpa only [map_pure] using hp.mono ht'

theorem TidyTimedOn.of_det {ι α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {U : ι → Set α} {p : ι → α → ℕ}
    (h : DetTimedOn encIn encOut f U p) :
    ∃ c, TidyTimedOn encIn encOut (fun a => pure (f a)) U (fun i a => c * (p i a + 1)) := by
  obtain ⟨t, s, hts, hp⟩ := h
  obtain ⟨c, hc⟩ := tidy_time_of_deterministic hts
  exact ⟨c, _, hc, fun i a ha => Nat.mul_le_mul_left c (Nat.add_le_add_right (hp i a ha) 1)⟩

private theorem lane_finite_support_eval {α : Type} (f : ProbComp α) : f.eval.support.Finite := by
  rw [ProbComp.support_eval]
  induction f using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- Bind exact clean phases, charging the continuation only on supported intermediate values. -/
theorem TidyTimedOn.bind {ι α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : α → ProbComp β} {g : β → ProbComp γ}
    {U : ι → Set α} {V : ι → Set β} {p : ι → α → ℕ} {q : ι → β → ℕ} {r : ι → α → ℕ}
    (hf : TidyTimedOn encIn encMid f U p) (hg : TidyTimedOn encMid encOut g V q)
    (hs : ∀ i a, a ∈ U i → ∀ b ∈ (f a).eval.support, b ∈ V i ∧ q i b ≤ r i a) :
    TidyTimedOn encIn encOut (fun a => f a >>= g) U (fun i a => 5 * p i a + r i a + 9) := by
  obtain ⟨t, ht, hp⟩ := hf
  obtain ⟨u, hu, hq⟩ := hg
  let supTime (a : α) := (lane_finite_support_eval (f a)).toFinset.sup u
  have hsup (a : α) (b : β) (hb : b ∈ (f a).eval.support) : u b ≤ supTime a :=
    Finset.le_sup ((lane_finite_support_eval (f a)).mem_toFinset.mpr hb)
  have hm := ht.bind (u := supTime) hu (fun a State oracle s z hz => by
    rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    exact hsup a b hb)
  refine ⟨_, by simpa only [ProbOracleComp.sample_bind] using hm, fun i a ha => ?_⟩
  have hbound : supTime a ≤ r i a := Finset.sup_le fun b hb => by
    obtain ⟨hbV, hbr⟩ := hs i a ha b ((lane_finite_support_eval (f a)).mem_toFinset.mp hb)
    exact (hq i b hbV).trans hbr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (hp i a ha)) hbound) _


/-- A strict polynomial-time deterministic phase has a tidy clock polynomial in its input length. -/
theorem TidyTimedOn.of_polyTime {ι α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {U : ι → Set α}
    (h : ComputableInPolyTime f encIn encOut) :
    ∃ p : Polynomial ℕ, TidyTimedOn encIn encOut (fun a => pure (f a)) U
      (fun _ a => p.eval (encIn a).length) := by
  obtain ⟨c, d, hc⟩ := (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
    h).exists_tidy_clock
  exact ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, _, hc, fun _ _ _ => by simp⟩

/-- A clean phase's time bound also bounds every encoded result on the supported inputs. -/
theorem TidyTimedOn.length_le {ι α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → ProbComp β} {U : ι → Set α} {p : ι → α → ℕ}
    (h : TidyTimedOn encIn encOut f U p) (i : ι) (a : α) (ha : a ∈ U i)
    (b : β) (hb : b ∈ (f a).eval.support) : (encOut b).length ≤ p i a := by
  obtain ⟨t, ht, hp⟩ := h.toTimedOn
  exact (ht.length_le a hb).trans (hp i a ha)

/-- Bind clean phases whose supported bounds are polynomial in their encoded input lengths. -/
theorem TidyTimedOn.bind_polynomial {ι α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → ProbComp β} {g : β → ProbComp γ} {U : ι → Set α} {V : ι → Set β}
    {p q : Polynomial ℕ}
    (hf : TidyTimedOn encIn encMid f U (fun _ a => p.eval (encIn a).length))
    (hg : TidyTimedOn encMid encOut g V (fun _ b => q.eval (encMid b).length))
    (hs : ∀ i a, a ∈ U i → ∀ b ∈ (f a).eval.support, b ∈ V i) :
    ∃ r : Polynomial ℕ, TidyTimedOn encIn encOut (fun a => f a >>= g) U
      (fun _ a => r.eval (encIn a).length) := by
  refine ⟨Polynomial.C 5 * p + q.comp p + Polynomial.C 9, ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    using hf.bind (r := fun _ a => q.eval (p.eval (encIn a).length)) hg (fun i a ha b hb =>
      ⟨hs i a ha b hb, Polynomial.eval_mono q (hf.length_le i a ha b hb)⟩)


/-- Retain polynomial-time data beside a clean computation's result. -/
theorem TidyTimedOn.pair {ι α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : α → β} {g : α → ProbComp γ} {U : ι → Set α}
    {p : ι → α → ℕ} (hg : TidyTimedOn encIn encOut g U p)
    (hf : ComputableInPolyTime f encIn encMid) :
    ∃ q : Polynomial ℕ, TidyTimedOn encIn (encProd encMid encOut)
      (fun a => (fun b => (f a, b)) <$> g a) U (fun i a => q.eval (encIn a).length + p i a) := by
  obtain ⟨tg, ⟨hop, kg, Qg, hQg, M, hM⟩, hg⟩ := hg
  obtain ⟨c, d, ⟨_, kf, Qf, hQf, F, hF⟩⟩ :=
    (IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
      ((ComputableInPolyTime.bitsFrame encMid).comp hf)).exists_tidy_clock
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun a => c * ((encIn a).length + 1) ^ d + tg a,
    ⟨hop, _, _, inferInstance, appendPTM F M, fun a => ?_⟩, ?_⟩
  · have h := (hF a).append fun _ _ _ _ _ _ => hM a
    simp only [map_pure, encBits, Function.Embedding.coe_refl, id_eq, pure_bind] at h
    simpa only [ProbOracleComp.sample_map, Functor.map_map, encProd_apply, Function.comp_apply] using h
  · intro i a ha
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow]
    exact Nat.add_le_add_left (hg i a ha) _

end LevelledHE.Lib.EfficiencyAlt

end
