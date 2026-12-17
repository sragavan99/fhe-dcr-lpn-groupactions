module

public import LevelledHE.Lib.SEInfra.Interpreter
public import LevelledHE.Lib.Main.Clock
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

theorem wordAdvantage_congr {X Y : PMF (List Bool)} {A B : List Bool → ProbComp Bool}
    (h : ∀ w ∈ X.support ∪ Y.support, ProbComp.eval (A w) = ProbComp.eval (B w)) :
    SE.wordAdvantage X Y A = SE.wordAdvantage X Y B := by
  have hX : distinguishingGame X A = distinguishingGame X B := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    exact PMF.bind_congr_on_support _ _ _ fun w hw => h w (Or.inl hw)
  have hY : distinguishingGame Y A = distinguishingGame Y B := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    exact PMF.bind_congr_on_support _ _ _ fun w hw => h w (Or.inr hw)
  rw [SE.wordAdvantage, hX, hY]
  rfl

/-- A polynomial circuit family can be used as advice. The common target program is
clocked on the supported inputs as in Part I's `Main.timedOn_clock`. Outside the domain
the two laws coincide, so those branches require no circuit advice. -/
theorem negligible_wordAdvantage_of_circuits {X Y : ℕ → PMF (List Bool)}
    (secure : NonuniformlyIndistinguishable X Y)
    (domain : ℕ → Prop) {n : ℕ → ℕ} (C : (lam : ℕ) → Circuit Boolean.signature (n lam) 1)
    (hpoly : PolynomiallyBounded (fun lam => open Classical in
      if domain lam then n lam + (C lam).size else 0))
    (hwidth : ∀ lam, domain lam → ∀ w ∈ (X lam).support ∪ (Y lam).support, w.length = n lam)
    (hoff : ∀ lam, ¬ domain lam → X lam = Y lam) :
    Negligible (fun lam => SE.wordAdvantage (X lam) (Y lam) (SE.cycleCircuitTest (C lam))) := by
  classical
  let R lam := (2 ^ 12 + 1) + lam + (if domain lam then n lam + (C lam).size else 0)
  have hR : PolynomiallyBounded R := ((PolynomiallyBounded.const _).add
    (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop)).add hpoly
  obtain ⟨D, hD⟩ := Lib.SEInfra.exists_cycleCircuitInterpreter
  have hex (lam : ℕ) (h : domain lam) :
      ∃ advice : List Bool,
        D.SizeAtMostOn lam advice {w | w.length = n lam} (R lam ^ 128 : ℕ) ∧
        ∀ w, w.length = n lam →
          ProbComp.eval (D.atSize lam advice w) = ProbComp.eval (SE.cycleCircuitTest (C lam) w) := by
    have hRlo : 2 ^ 12 ≤ R lam := by dsimp only [R]; omega
    have hsize : 1 + lam + n lam + (C lam).size ≤ 2 * R lam ^ 40 := by
      have h1 : 1 + lam + n lam + (C lam).size ≤ R lam := by
        dsimp only [R]
        rw [ite_eq_left h]
        omega
      exact h1.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact hD lam (n lam) (R lam) (C lam) hRlo hsize

  choose payload hsize heval using hex
  let advice lam := if h : domain lam then payload lam h else []
  have hadvice : PolynomiallyBounded (fun lam => (advice lam).length) := by
    apply (hR.pow 128).mono_of_le
    intro lam
    by_cases h : domain lam
    · simp only [advice, dite_eq_left h]
      exact_mod_cast (hsize lam h).1
    · simp [advice, h]
  let supported (_ : Unit) : Set ((ℕ × List Bool) × List Bool) :=
    {a | domain a.1.1 ∧ a.1.2 = advice a.1.1 ∧ a.2.length = n a.1.1}
  let program (a : (ℕ × List Bool) × List Bool) := (fun b => [b]) <$> D.run a
  have hprogram : ComputesInTimeOn encAdvisedInput encBits D.time program := by
    obtain ⟨k, State, hfinite, machine, hmachine⟩ := D.realized
    refine ⟨k, State, hfinite, machine, fun a => ⟨?_, (hmachine a).2⟩⟩
    simp only [program, ProbComp.eval_map, PMF.map_comp]
    exact (hmachine a).1
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp (hR.pow 128)
  let g x := c * (x + 1) ^ d
  have hg : PolynomiallyBounded g := by dsimp only [g]; fun_prop
  have hclocked : TimedOn encAdvisedInput encBits program supported
      (fun _ a => R a.1.1 ^ 128) := by
    refine ⟨D.time, hprogram, ?_⟩
    rintro i ⟨⟨lam, a⟩, w⟩ (ha : domain lam ∧ a = advice lam ∧ w.length = n lam)
    obtain ⟨h, rfl, hw⟩ := ha
    simp only [advice, dite_eq_left h]
    exact_mod_cast (hsize lam h).2 w hw
  obtain ⟨clock, hclock, hclock_eval⟩ := Lib.Main.timedOn_clock hclocked hg (by
    intro i a _
    apply (hcd a.1.1).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply]
    omega)
  let test a := (fun w : List Bool => w.headD false) <$> clock a
  have htest : IsPPTOn encAdvisedInput encBool test := hclock.map (by polytime)
  have hn := secure advice hadvice test htest
  refine hn.congr fun lam => ?_
  change SE.wordAdvantage (X lam) (Y lam) (fun w => test ((lam, advice lam), w)) = _
  by_cases h : domain lam
  · apply wordAdvantage_congr
    intro w hw
    have hw' := hwidth lam h w hw
    have hs : ((lam, advice lam), w) ∈ supported () := ⟨h, rfl, hw'⟩
    have hclock' := hclock_eval () ((lam, advice lam), w) hs
    have he := heval lam h w hw'
    change ProbComp.eval (D.run ((lam, payload lam h), w)) = _ at he
    simp only [test, ProbComp.eval_map, hclock', program, PMF.map_comp, Function.comp_def,
      List.headD_cons]
    rw [show (fun b : Bool => b) = id from rfl, PMF.map_id]
    simpa only [advice, dite_eq_left h] using he
  · rw [hoff lam h]
    simp only [SE.wordAdvantage, Game.advantage_self]

end LevelledHE.Lib.SECycle

end
