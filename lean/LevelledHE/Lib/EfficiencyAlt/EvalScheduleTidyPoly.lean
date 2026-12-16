module

public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidy
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy

/-! Polynomial clock bounds for deterministic prefixes, readouts, and selected branches. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle

/-- A polynomial-time test needs the supported-input premise only for the selected branch. -/
theorem TidyTimedOn.cond_polynomial {ι α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {test : α → Bool} {yes no : α → ProbComp β} {U V W : ι → Set α}
    {p q : Polynomial ℕ}
    (ht : ComputableInPolyTime test encIn encBool)
    (hy : TidyTimedOn encIn encOut yes V (fun _ a => p.eval (encIn a).length))
    (hn : TidyTimedOn encIn encOut no W (fun _ a => q.eval (encIn a).length))
    (hs : ∀ i a, a ∈ U i → if test a then a ∈ V i else a ∈ W i) :
    ∃ r : Polynomial ℕ, TidyTimedOn encIn encOut (fun a => if test a then yes a else no a) U
      (fun _ a => r.eval (encIn a).length) := by
  obtain ⟨ty, hty, hy⟩ := hy
  obtain ⟨tn, htn, hn⟩ := hn
  obtain ⟨c, d, h⟩ := tidy_cond_polytime ht hty htn
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d + p + q + Polynomial.C 10,
    fun a => c * ((encIn a).length + 1) ^ d + (if test a then ty a else tn a) + 10, ?_, ?_⟩
  · convert h using 1
    funext a
    cases ht : test a <;> simp [ht]
  · intro i a ha
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hb := hs i a ha
    cases ht : test a
    · simp only [ht, Bool.false_eq_true, ite_false] at hb ⊢
      have hbound : tn a ≤ q.eval (encIn a).length := hn i a hb
      omega
    · simp only [ht, ite_true] at hb ⊢
      have hbound : ty a ≤ p.eval (encIn a).length := hy i a hb
      omega

/-- A deterministic prefix can supply a supported input to a tidy probabilistic phase. -/
theorem TidyTimedOn.preprocess_polytime {ι α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → β} {g : β → ProbComp γ} {U : ι → Set α} {V : ι → Set β} {q : Polynomial ℕ}
    (hg : TidyTimedOn encMid encOut g V (fun _ b => q.eval (encMid b).length))
    (hf : ComputableInPolyTime f encIn encMid) (hs : ∀ i a, a ∈ U i → f a ∈ V i) :
    ∃ r : Polynomial ℕ, TidyTimedOn encIn encOut (fun a => g (f a)) U
      (fun _ a => r.eval (encIn a).length) := by
  obtain ⟨_, h⟩ := TidyTimedOn.of_polyTime (U := U) hf
  obtain ⟨r, hr⟩ := h.bind_polynomial hg (fun i a ha b hb => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst b
    exact hs i a ha)
  exact ⟨r, hr.congr fun a => by simp⟩

/-- A deterministic readout runs on the output of the probabilistic phase. -/
theorem TidyTimedOn.map_polytime {ι α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → ProbComp β} {g : β → γ} {U : ι → Set α} {p : Polynomial ℕ}
    (hf : TidyTimedOn encIn encMid f U (fun _ a => p.eval (encIn a).length))
    (hg : ComputableInPolyTime g encMid encOut) :
    ∃ r : Polynomial ℕ, TidyTimedOn encIn encOut (fun a => g <$> f a) U
      (fun _ a => r.eval (encIn a).length) := by
  obtain ⟨_, h⟩ := TidyTimedOn.of_polyTime (U := fun _ : ι => Set.univ) hg
  obtain ⟨r, hr⟩ := hf.bind_polynomial h (fun _ _ _ _ _ => Set.mem_univ _)
  exact ⟨r, hr.congr fun a => by rw [bind_pure_comp]⟩

end LevelledHE.Lib.EfficiencyAlt

end
