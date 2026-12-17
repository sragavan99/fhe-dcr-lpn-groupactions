module

public import LevelledHE.Defs.SE.Assumptions
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE LevelledHE.SE Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

open Classical in
/-- `rem:se-uniformity`, short-exponent write-up s2_assumption.tex at a7d4e8d8.
The map `γ ↦ γ^(2N)` has equal fibers and gives the uniform law on its image.
The order and subgroup clauses concern each possible base. The positive-part mass difference
is its exact total variation distance for the literal long-exponent draw. At fixed
`(N,g,x)`, replacing the real game's single long power and the random game's two
independent long powers by uniform subgroup elements changes the two laws by
at most `1/(4N_*)` and `2/(4N_*)`. The change in advantage is less than `1/N_*`. -/
def rem_se_uniformity : Prop :=
  ∀ (t N : ℕ) [NeZero (N ^ 2)], 3 ≤ t → IsModulus t N →
    let G := (ZMod (N ^ 2))ˣ
    let power : G → G := fun gamma => gamma ^ (2 * N)
    let image := Finset.univ.image power
    (∀ gamma gamma' : G, power (gamma * gamma') = power gamma * power gamma') ∧
    (∀ g ∈ image, ∀ g' ∈ image,
      (Finset.univ.filter fun gamma => power gamma = g).card =
        (Finset.univ.filter fun gamma => power gamma = g').card) ∧
    (PMF.uniformOfFintype G).map power =
      PMF.uniformOfFinset image ⟨power 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩ ∧
    Nat.Coprime N N.totient ∧
    (∀ g ∈ image,
      let o := orderOf g
      let r₀ := N ^ 2 % o
      let actual := (uniformRange (N ^ 2)).map fun s => g ^ s
      let uniform := (uniformRange o).map fun s => g ^ s
      let distance : ℝ := (r₀ : ℝ) * ((o : ℝ) - r₀) / (o * (N : ℝ) ^ 2)
      o ∣ N.totient ∧
      (∃ F : G, (F : ZMod (N ^ 2)) = 1 + (N : ZMod (N ^ 2)) ∧
        Disjoint (Subgroup.zpowers g) (Subgroup.zpowers F)) ∧
      (∑' u : G, (actual u - uniform u)).toReal = distance ∧
      distance ≤ (o : ℝ) / (4 * (N : ℝ) ^ 2) ∧
      (o : ℝ) / (4 * (N : ℝ) ^ 2) < 1 / (4 * (N : ℝ)) ∧
      (actual = uniform ↔ o ∣ N ^ 2) ∧
      ∀ x : ℕ,
        let gVal := (g : ZMod (N ^ 2)).val
        let actualReal := seddhRealPair N gVal x
        let actualRandom := seddhRandomPair N gVal
        let uniformReal := (uniformRange o).map (seddhRealPairAt N gVal x)
        let uniformRandom := (uniformRange o).bind fun rhoPrime =>
          (uniformRange o).bind fun s =>
            (uniformRange N).map (seddhRandomPairAt N gVal rhoPrime s)
        CloseTo actualReal uniformReal (1 / (4 * (Nstar t : ℝ≥0∞))) ∧
        CloseTo actualRandom uniformRandom (2 / (4 * (Nstar t : ℝ≥0∞))) ∧
        ∀ test : ℕ × ℕ → ProbComp Bool,
          let advantage (real random : PMF (ℕ × ℕ)) : ℝ :=
            Game.advantage (Game.withSetup real test) (Game.withSetup random test)
          let change := |advantage actualReal actualRandom - advantage uniformReal uniformRandom|
          change ≤ 3 / (4 * (Nstar t : ℝ)) ∧ change < 1 / (Nstar t : ℝ))

end LevelledHE.Statements

end
