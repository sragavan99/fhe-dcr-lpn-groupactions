module

public import LevelledHE.Lib.SupportTest.Decoding
public import LevelledHE.Statements.lem_syndrome
import CslibFrontier.Probability.Uniform

/-! The columns of a uniform matrix selected by the support of a light word are independent
except with the probability bounded by the syndrome lemma. -/

@[expose] public section

namespace LevelledHE.Lib.SupportTest

open Cslib Cslib.Probability

private theorem uniform_map_selected_columns {r k d m : ℕ} [NeZero r]
    (g : Fin m → Fin d) (hg : Function.Injective g) :
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).map
        (fun G (j : Fin m) (a : Fin k) => G a (g j)) =
      PMF.uniformOfFintype (Fin m → Fin k → ZMod r) := by
  let e : Matrix (Fin k) (Fin d) (ZMod r) ≃ (Fin d → Fin k → ZMod r) :=
    (Matrix.transposeAddEquiv (Fin k) (Fin d) (ZMod r)).toEquiv.trans Matrix.of.symm
  have h₁ := PMF.uniformOfFintype_map_equiv e
  have h₂ := PMF.uniformOfFintype_map_comp (R := Fin k → ZMod r) hg
  calc
    _ = ((PMF.uniformOfFintype _).map e).map (fun x => x ∘ g) := by
      rw [PMF.map_comp]
      rfl
    _ = _ := h₁ ▸ h₂

/-- Odd primality supplies the factor of two in the rank and dependence bounds. -/
theorem three_le_prime_ne_two {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) : 3 ≤ r := by
  have hp : 2 ≤ r := (Fact.out : r.Prime).two_le
  omega

theorem wordSupport_card_le_of_light {r n : ℕ} {f : Fin (4 * n + 1) → ZMod r}
    (hlight : IsLight f) : (wordSupport f).card ≤ n := by
  have hs : ((wordSupport f).card : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) / 4 := by
    simpa only [wordSupport_card, IsLight] using hlight
  by_contra! h
  have h' : ((n + 1 : ℕ) : ℝ) ≤ (wordSupport f).card := by exact_mod_cast h
  push_cast at hs h'
  linarith only [hs, h']

/-- Probability that the columns on the support of a light word are dependent, under a
uniform unconditioned syndrome matrix. -/
theorem supportColumns_dependent_le (syndrome : Statements.lem_syndrome)
    {r : ℕ} [Fact r.Prime] (hr : r ≠ 2) (n : ℕ)
    (f : Fin (4 * n + 1) → ZMod r) (hlight : IsLight f) :
    Pr[PMF.uniformOfFintype (Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)),
        {G | ¬ LinearIndependent (ZMod r) (fun j : wordSupport f => fun a => G a j)}] ≤
      (r : ℝ) ^ (-(n : ℤ)) / 2 := by
  let S := wordSupport f
  let Mat := Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r)
  let U : PMF Mat := PMF.uniformOfFintype Mat
  change (U.toOuterMeasure {G | ¬ LinearIndependent (ZMod r)
    (fun j : S => fun a => G a j)}).toReal ≤ _
  have hcard : S.card ≤ n := wordSupport_card_le_of_light hlight
  have hr₃ : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast three_le_prime_ne_two hr
  by_cases hS : S.card = 0
  · have : IsEmpty S := Fintype.card_eq_zero_iff.mp ((Fintype.card_coe S).trans hS)
    have hE : {G : Mat |
        ¬ LinearIndependent (ZMod r) (fun j : S => fun a => G a j)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact linearIndependent_empty_type
    simp only [hE, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let g : Fin S.card → Fin (4 * n + 1) := fun j => (e j : Fin (4 * n + 1))
    have hg : Function.Injective g := Subtype.val_injective.comp e.injective
    let C : Mat → Fin S.card → Fin (3 * n + 1) → ZMod r := fun G j a => G a (g j)
    have hE : C ⁻¹' {v | ¬ LinearIndependent (ZMod r) v} =
        {G | ¬ LinearIndependent (ZMod r) (fun j : S => fun a => G a j)} := by
      ext G
      change (¬ LinearIndependent (ZMod r) (C G)) ↔
        ¬ LinearIndependent (ZMod r) (fun j : S => fun a => G a j)
      exact not_congr (linearIndependent_equiv e (R := ZMod r)
        (f := fun j : S => (fun a : Fin (3 * n + 1) => G a j)))
    have hmap : U.map C = PMF.uniformOfFintype _ :=
      uniform_map_selected_columns (k := 3 * n + 1) g hg
    rw [← hE, ← PMF.toOuterMeasure_map_apply, hmap]
    have hd := (syndrome r n (by omega)).2.2.2 S.card (3 * n + 1)
      (Nat.pos_of_ne_zero hS) (by omega)
    refine hd.trans ?_
    have hp : (r : ℝ) ^ ((S.card : ℤ) - ((3 * n + 1 : ℕ) : ℤ)) ≤
        (r : ℝ) ^ (-(n : ℤ)) :=
      zpow_le_zpow_right₀ (by linarith only [hr₃]) (by omega)
    exact (div_le_div_of_nonneg_right hp (by linarith only [hr₃])).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hr₃]))

end LevelledHE.Lib.SupportTest

end
