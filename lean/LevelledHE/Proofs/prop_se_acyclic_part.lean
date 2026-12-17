module

public import LevelledHE.Statements.prop_se_acyclic_part
public import LevelledHE.Lib.SECycle.Security
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Proofs.lem_se_samplers

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Lib.SECycle

/-- The asymptotic table-free statement in `prop:se-acyclic-part`, s11_closed.tex.
It applies the marked DDH assumption to a fixed advised tester after reindexing from the
security parameter to the short-exponent length, and transfers the resulting fixed-bit
bound through the capped sampler comparison to chosen-pair IND-CPA. -/
theorem se_acyclic_nonuniform_indcpa (P : SE.PrimeSampler) (ε : ℝ) (hε : (2 : ℝ) / 3 < ε)
    (hε' : ε < 1) (hDDH : SE.SEDDHAssumption P SE.seT ε) (hP : P.NegligibleErrors) :
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (SE.acyclicKeyGen P)
      (fun lam pk b => (SE.freshEnc lam pk b).run) := by
  exact acyclic_nonuniform_indcpa lem_se_samplers lem_se_admissible P hε hε' hDDH hP

set_option maxHeartbeats 600000 in
/-- Compose the arithmetic shift and public flag with the adversary and transfer the two
exact tests to the capped key-generation and encryption law. -/
theorem se_acyclic_circuitAdvantage (P : SE.PrimeSampler) (lam : ℕ) (hp : SE.KeyCycleDefined P lam)
    (A : Circuit Boolean.signature (1 + 20 * (SE.params lam).t) 1) :
    let p := SE.params lam
    let X := SE.seddhReal P SE.seT p.ell
    let Y := SE.seddhRandom P SE.seT p.ell
    ∃ A₀ A₁ : Circuit Boolean.signature (20 * p.t) 1,
      A₀.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
      A₁.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
      (∀ word ∈ X.support ∪ Y.support,
        SE.cycleCircuitTest A₀ word = SE.cycleCircuitTest A (true :: word) ∧
        SE.cycleCircuitTest A₁ word = SE.cycleCircuitTest A (true :: SE.keyCycleShift p.t word)) ∧
      (SE.wordAdvantage (SE.acyclicINDCPALaw P lam false) (SE.acyclicINDCPALaw P lam true)
        (SE.cycleCircuitTest A) : ℝ) ≤
        (SE.wordAdvantage X Y (SE.cycleCircuitTest A₀) : ℝ) +
        (SE.wordAdvantage X Y (SE.cycleCircuitTest A₁) : ℝ) + 2 * SE.keyCycleSamplingError P p := by
  let p := SE.params lam
  let X := SE.seddhReal P SE.seT p.ell
  let Y := SE.seddhRandom P SE.seT p.ell
  obtain ⟨A₀, A₁, hA₀, hA₁, he⟩ := acyclicShiftCircuits hp A
  refine ⟨A₀, A₁, hA₀, hA₁, he, ?_⟩
  have h0 : SE.wordAdvantage X Y (SE.cycleCircuitTest A₀) =
      SE.wordAdvantage X Y (SE.cycleCircuitTest A ∘ List.cons true) :=
    wordAdvantage_congr (X := X) (Y := Y) fun word hw => congrArg ProbComp.eval (he word hw).1
  have h1 : SE.wordAdvantage X Y (SE.cycleCircuitTest A₁) =
      SE.wordAdvantage X Y (SE.cycleCircuitTest A ∘ List.cons true ∘ SE.keyCycleShift p.t) :=
    wordAdvantage_congr (X := X) (Y := Y) fun word hw => congrArg ProbComp.eval (he word hw).2
  change (SE.wordAdvantage (SE.acyclicINDCPALaw P lam false) (SE.acyclicINDCPALaw P lam true)
    (SE.cycleCircuitTest A) : ℝ) ≤ (SE.wordAdvantage X Y (SE.cycleCircuitTest A₀) : ℝ) +
    (SE.wordAdvantage X Y (SE.cycleCircuitTest A₁) : ℝ) + 2 * SE.keyCycleSamplingError P p
  rw [h0, h1]
  exact acyclicINDCPALaw_advantage lem_se_samplers lem_se_admissible P lam hp (SE.cycleCircuitTest A)

theorem prop_se_acyclic_part : Statements.prop_se_acyclic_part := by
  obtain ⟨D, hD⟩ := Lib.SEInfra.exists_cycleCircuitInterpreter
  refine ⟨D, hD, ?_⟩
  intro P
  refine ⟨keyCycleGame_project_defined P, tableFreeDDH_of_keyCycleAssumption P,
    se_acyclic_circuitAdvantage P, ?_⟩
  intro ε hε hε' hDDH
  obtain ⟨ell₀, hBound⟩ := hDDH.2.2.2 D
  refine ⟨⟨ell₀, hBound, ?_⟩, negligible_markedDDH_error hε hε',
    se_acyclic_nonuniform_indcpa P ε hε hε' hDDH⟩
  intro lam hp
  let p := SE.params lam
  let eta := SE.seddhExponent ε p.ell
  let width := 20 * p.t
  dsimp only
  intro hcut R hR hbudget
  have hFirst := seddh_cycleCircuitTest_le hD hBound hp hcut hR hbudget
  refine ⟨hFirst, ?_⟩
  intro A hsize _
  change 1 + p.ell + (1 + width + A.size + SE.keyCycleShiftBudget p.t) ≤ 2 * R ^ 40 at hsize
  obtain ⟨A₀, A₁, hA₀, hA₁, _, hred⟩ := se_acyclic_circuitAdvantage P lam hp A
  have h₀ : 1 + p.ell + width + A₀.size ≤ 2 * R ^ 40 := by
    change A₀.size ≤ A.size + SE.keyCycleShiftBudget p.t at hA₀
    omega
  have h₁ : 1 + p.ell + width + A₁.size ≤ 2 * R ^ 40 := by
    change A₁.size ≤ A.size + SE.keyCycleShiftBudget p.t at hA₁
    omega
  have hmark₀ := hFirst A₀ h₀
  have hmark₁ := hFirst A₁ h₁
  change _ ≤ (2 : ℝ) ^ (1 - eta) + 2 * SE.keyCycleSamplingError P p
  rw [show (1 - eta) = 1 + -eta by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith only [hmark₀, hmark₁, hred]

end LevelledHE

end
