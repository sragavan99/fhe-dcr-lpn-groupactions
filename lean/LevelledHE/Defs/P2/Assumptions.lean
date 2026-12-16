module

public import LevelledHE.Defs.Assumptions
public import LevelledHE.Defs.P2.Family
public import LevelledHE.Defs.P2.Quantum

/-! # Quantitative assumptions against advised quantum circuits -/

@[expose] public section

namespace LevelledHE.P2

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- The noise rate of `asm:lpn-binary`, with a real exponent `δ`. For rational `δ` in
`def:p2-params`, `Params.eta` computes this rate by integer arithmetic. -/
noncomputable def binaryNoiseRate (δ : ℝ) (n : ℕ) : ℝ :=
  1 / 2 ^ ⌈δ * Real.logb 2 n⌉₊

/-- The real input law of `asm:lpn-binary`. The frontier's decision-LWE law over `ZMod 2`
uses one uniform secret, a uniform matrix and independent noise bits. Its binary word contains
one bit per entry, row by row, with the label first in each row of the augmented matrix. -/
noncomputable def binaryLPNReal (δ : ℝ) (n m : ℕ) : PMF (List Bool) :=
  LWE.realEnsemble (fun _ => n) (fun _ => m) (fun _ => 1)
    (fun _ => lpnNoise 2 (binaryNoiseRate δ n)) n

/-- The random input law of `asm:lpn-binary`. Every entry of the direction matrix and label
vector is an independent fair bit, encoded as in the real law. -/
noncomputable def binaryLPNRandom (n m : ℕ) : PMF (List Bool) :=
  LWE.uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => 1) n

/-- `asm:lpn-binary`, paper-v2 prelims.tex at f625dadd, for `0 < εL` and `0 < δ < 1`.
For all sufficiently large dimensions and every allowed sample count, the bound holds for each
circuit of the specified size with any quantum advice. The input qubits contain exactly the
`m * (n+1)` bits of the challenge word. -/
def BinaryLPNAssumption (εL δ : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    let exponent := (n : ℝ) ^ εL
    (m : ℝ) ≤ 2 ^ exponent →
    ∀ A : QuantumTest, A.inputQubits = m * (n + 1) →
      (A.size : ℝ) ≤ 2 ^ exponent →
      (A.advantage (binaryLPNReal δ n m) (binaryLPNRandom n m) : ℝ) ≤ 2 ^ (-exponent)

/-- The paper's `L_{|G|}[c,C]`, with `b` the bit length of `|G|` and binary logarithms. -/
noncomputable def lNotation (b : ℕ) (c C : ℝ) : ℝ :=
  Real.exp (C * (b : ℝ) ^ c * (Real.logb 2 b) ^ (1 - c))

/-- The challenge word of `asm:gadh`, with the public description followed by four canonical
point words. At each bit length all four points have the same width fixed by the description. -/
def encodeGADH {b : ℕ} (D : GroupAction b) (x₀ X Y Z : D.Point) : List Bool :=
  D.pp ++ D.pointWord x₀ ++ D.pointWord X ++ D.pointWord Y ++ D.pointWord Z

/-- The full input width of a circuit distinguishing the two action games. -/
def gadhInputWidth {b : ℕ} (D : GroupAction b) : ℕ := D.pp.length + 4 * D.pointBits

/-- The real action challenge has a uniform origin and two independent uniform shifts. Its last
point uses the sum of those shifts. -/
noncomputable def gadhReal {b : ℕ} (D : GroupAction b) : PMF (List Bool) := do
  let x₀ ← PMF.uniformOfFintype D.Point
  let a ← PMF.uniformOfFintype D.Group
  let r ← PMF.uniformOfFintype D.Group
  pure (encodeGADH D x₀ (D.act a x₀) (D.act r x₀) (D.act (a + r) x₀))

/-- The random action challenge replaces the sum of the shifts by an independent uniform one. -/
noncomputable def gadhRandom {b : ℕ} (D : GroupAction b) : PMF (List Bool) := do
  let x₀ ← PMF.uniformOfFintype D.Point
  let a ← PMF.uniformOfFintype D.Group
  let r ← PMF.uniformOfFintype D.Group
  let u ← PMF.uniformOfFintype D.Group
  pure (encodeGADH D x₀ (D.act a x₀) (D.act r x₀) (D.act u x₀))

/-- `asm:gadh`, paper-v2 prelims.tex at f625dadd. Decisional group-action Diffie--Hellman at
`L_{|G|}[1/3]`. For every positive `C`, there is a bit-length threshold after which every
circuit of size at most `L_{|G|}[1/3,C]`, with any quantum advice, has advantage at most
`1/L_{|G|}[1/3,C]` on the two games at the designated public description. -/
def GADHAssumption (F : ActionFamily) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ hb : 0 < b,
    let D := F.description b hb
    let bound := lNotation b (1 / 3) C
    ∀ A : QuantumTest, A.inputQubits = gadhInputWidth D →
      (A.size : ℝ) ≤ bound → (A.advantage (gadhReal D) (gadhRandom D) : ℝ) ≤ 1 / bound

end LevelledHE.P2

end
