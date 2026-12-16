module

public import LevelledHE.Defs.G.TransitionLaws

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.G Cslib Cslib.Quantum
open LevelledHE.P2 (Density QWord bitNat groupTurns WireHasPhase fusionInput fusionProgram
  fusePhases fusionStep fusionSign equatorialDensity OutsideWires splitWord)

/-- `lem:g-accumulator`, paper-v3 g_transition.tex at 42f397fa. For any fixed list of accepted
fusions, the true labels give the input phases and update the header and running sums with
their recorded signs. The tensor-product invariant holds at completed CNOT-and-measurement
boundaries, when Phase uses the accumulator again. It also holds beside an independent
outside state. The completion estimate uses sum zero for `ψ_k = 0` and the final filter
for each other term. A single placed fusion starts from an already prepared accumulator
and a fresh equatorial target, giving the signed header update and conditional product
state on each equiprobable branch. -/
def lem_g_accumulator : Prop :=
  ∀ (b : ℕ) (D : GroupAction b) (J m fusions : ℕ), 1 ≤ J → m ≤ J →
  ∀ (a : D.Group) (bits : Fin m → Bool) (coefficients : Fin m → ℚ)
    (terms : Fin fusions → Fin m) (labels : Fin fusions → D.Group),
    (∀ k, 0 ≤ coefficients k ∧ coefficients k < 1) →
    let phases := fun i => groupTurns (labels i * (a + (bitNat (bits (terms i)) : D.Group)))
    let invariant := fun {n : ℕ} (accumulator : Fin n)
        (law : PMF (List Bool × D.Group × Density (QWord n))) =>
      ∀ result ∈ law.support,
        let sums := phaseRunningSum terms labels result.1
        result.1.length = fusions ∧ result.2.1 = ∑ k : Fin m, sums k ∧
          ∃ (φ : ℝ) (period : ℤ), WireHasPhase accumulator φ result.2.2 ∧
            φ = groupTurns (result.2.1 * a) +
              (∑ k : Fin m, groupTurns ((bitNat (bits k) : D.Group) * sums k)) + period ∧
            ((∀ k, if coefficients k = 0 then sums k = 0 else phaseFilter J (sums k) (coefficients k)) →
              ∃ (ζ : ℝ) (winding : ℤ), |ζ| ≤ (m : ℝ) * phaseFilterWidth J D.order ∧
                φ = groupTurns (result.2.1 * a) + phaseTarget coefficients bits + ζ + winding)
    invariant ⟨0, by omega⟩
      ((fusionProgram b D.pointBits D.order fusions labels).runExact D.toGroupAction
        (fusionInput phases)) ∧
    (∀ (n : ℕ) (wires : Fin (1 + fusions) ↪ Fin n) (outside : Density (OutsideWires wires)),
      let accumulator := wires ⟨0, by omega⟩
      let inputs := List.ofFn fun i => (labels i, ⟨wires (Fin.natAdd 1 i), by
        intro h
        have eq : 0 = 1 + i.val := congrArg Fin.val (wires.injective h)
        omega⟩)
      let joint := ((fusionInput phases).tensor outside).reindex (splitEquiv wires)
      invariant accumulator ((fusePhases accumulator inputs).runExact D.toGroupAction joint)) ∧
    ∀ (n : ℕ) (wires : Fin 2 ↪ Fin n) (outside : Density (OutsideWires wires))
      (φ₀ ψ : ℝ) (h₀ ξ : D.Group),
      let distinct : wires 0 ≠ wires 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (wires.injective h)
      let placed := fun (control target : Density (QWord 1)) =>
        (((control.tensor target).reindex (splitWord 1 1)).tensor outside).reindex (splitEquiv wires)
      let step : P2.Program b D.pointBits n D.Group := do
        let z ← fusionStep (wires 0) (wires 1) distinct
        pure (h₀ + fusionSign z ξ)
      step.runExact D.toGroupAction (placed (equatorialDensity φ₀) (equatorialDensity ψ)) =
        (ProbComp.eval (ProbComp.uniform Bool)).map fun z =>
          ([z], h₀ + fusionSign z ξ,
            placed (equatorialDensity (φ₀ + fusionSign z ψ)) (Density.basis (fun _ => z)))

end LevelledHE.Statements
