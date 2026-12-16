module

public import LevelledHE.Defs.P2.Quantum
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Data.Matrix.Block
public import Batteries.Data.Nat.Lemmas

/-!
# The three exact quantum operations

Paper-v2 p2_setup.tex at f625dadd, `def:prim-fourier`, `def:prim-action` and `def:prim-measure`.
The two group operations extend by identity on the complement of their specified input
subspaces. This supplies total ideal semantics on well-sized words.
-/

@[expose] public section

namespace LevelledHE.P2

open Cslib.Quantum Matrix

/-- Least-significant-first binary representation of a group element. -/
def groupEncoding {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) : ZMod N ↪ QWord κ :=
  ⟨fun a i => a.val.testBit i, by
    intro a b eq
    apply ZMod.val_injective N
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < κ
    · exact congrFun eq ⟨i, hi⟩
    · have hp : 2 ^ κ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (a.val_lt.trans_le (fit.trans hp)),
        Nat.testBit_lt_two_pow (b.val_lt.trans_le (fit.trans hp))]⟩

/-- The integer encoded by a computational-basis word. -/
def wordNat {n : ℕ} (word : QWord n) : ℕ :=
  Nat.ofBits word

/-- A density matrix has support in the span of the given subset of basis states. -/
def Density.SupportedOn {ι : Type*} [Fintype ι] (ρ : Density ι) (allowed : Set ι) : Prop :=
  ∀ j k, j ∉ allowed ∨ k ∉ allowed → ρ.val j k = 0

/-- The group subspace is spanned by the group encodings in the computational basis. -/
def groupBasis {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) : Set (QWord κ) :=
  Set.range (groupEncoding fit)

/-- The point subspace is spanned by canonical point encodings. -/
def pointBasis {X : Type*} {p : ℕ} (encoding : X ↪ QWord p) : Set (QWord p) :=
  Set.range encoding

/-- The Fourier unitary `F_G` on the group subspace and the identity on its orthogonal
complement. The library's `qft` uses the paper's positive exponent. -/
noncomputable def fourierGate {N κ : ℕ} [NeZero N] (fit : N ≤ 2 ^ κ) : Gate κ := by
  classical
  let E := (Equiv.sumCongr (Equiv.ofInjective (groupEncoding fit) (groupEncoding fit).injective)
    (Equiv.refl {w // w ∉ groupBasis fit})).trans (Equiv.Set.sumCompl (groupBasis fit))
  let F : Matrix (ZMod N) (ZMod N) ℂ := (qft N).val
  refine reindexUnitary E ⟨fromBlocks F 0 0 1, ?_⟩
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hF : F * Fᴴ = 1 := (mem_unitaryGroup_iff.mp (qft N).property)
  simp [hF, fromBlocks_one]

/-- The ordered computational basis of the group, point and target registers. -/
def coherentBasisEquiv (κ p : ℕ) : QWord ((κ + p) + p) ≃ QWord κ × QWord p × QWord p :=
  (splitWord (κ + p) p).trans
    ((Equiv.prodCongr (splitWord κ p) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The input subspace of the coherent action on basis labels. The target register is arbitrary. -/
def coherentBasis {N κ p : ℕ} [NeZero N] {X : Type*} (fit : N ≤ 2 ^ κ)
    (encoding : X ↪ QWord p) : Set (QWord ((κ + p) + p)) :=
  {w | (coherentBasisEquiv κ p w).1 ∈ groupBasis fit ∧
       (coherentBasisEquiv κ p w).2.1 ∈ pointBasis encoding}

/-- Point encoding XORed into the target by the coherent action. -/
noncomputable def actionMask {N κ p : ℕ} [NeZero N] {X : Type*}
    (fit : N ≤ 2 ^ κ) (encoding : X ↪ QWord p) (act : ZMod N → X → X)
    (group : QWord κ) (point : QWord p) : QWord p := by
  classical
  exact if ha : ∃ a, groupEncoding fit a = group then
    if hx : ∃ x, encoding x = point then
      encoding (act (Classical.choose ha) (Classical.choose hx))
    else fun _ => false
  else fun _ => false

/-- Apply the paper's XOR on encoded basis states. Raw words outside the specified subspace
have an all-zero XOR mask. -/
noncomputable def coherentActionBasis {N κ p : ℕ} [NeZero N] {X : Type*}
    (fit : N ≤ 2 ^ κ) (encoding : X ↪ QWord p) (act : ZMod N → X → X)
    (words : QWord κ × QWord p × QWord p) : QWord κ × QWord p × QWord p :=
  (words.1, words.2.1, fun i => words.2.2 i ^^ actionMask fit encoding act words.1 words.2.1 i)

/-- The coherent action `U_star` is the permutation unitary implementing the XOR action.
Its input wires are group, point, and target, in that order. -/
noncomputable def coherentActionGate {N κ p : ℕ} [NeZero N] {X : Type*}
    (fit : N ≤ 2 ^ κ) (encoding : X ↪ QWord p) (act : ZMod N → X → X) :
    Gate ((κ + p) + p) :=
  let E := coherentBasisEquiv κ p
  Gate.ofInvolutive (fun w => E.symm (coherentActionBasis fit encoding act (E w))) (by
    intro w
    apply E.injective
    simp only [Equiv.apply_symm_apply]
    obtain ⟨a, x, v⟩ := E w
    simp [coherentActionBasis])

/-- `exp(2πi φ)`, where the phase `φ` is measured in turns. -/
noncomputable def turnPhase (φ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I)

/-- The phase gate `diag(1, exp(2πi φ))`. It is an exact operator used to define the rotated
measurement. -/
noncomputable def turnPhaseGate (φ : ℝ) : Gate 1 :=
  ⟨diagonal (fun x => if x 0 then turnPhase φ else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1 with x
    change (if x 0 then turnPhase φ else 1) * star (if x 0 then turnPhase φ else 1) = 1
    by_cases hx : x 0
    · simp only [hx, ↓reduceIte]
      have h : ‖turnPhase φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [show star (turnPhase φ) = (starRingEnd ℂ) (turnPhase φ) from rfl, Complex.mul_conj]
      simp [← Complex.sq_norm, h]
    · simp [hx]⟩

/-- The normalized equatorial state. The bit selects the plus state (false) or the minus
state (true). -/
noncomputable def equatorial (φ : ℝ) (minus : Bool) : Qubits 1 :=
  unitaryEquiv (turnPhaseGate φ * Gate.hadamard) (ket (fun _ => minus))

/-- The rotation `Rot_φ`, a Hadamard after the negative phase shift. -/
noncomputable def rotatedGate (φ : ℝ) : Gate 1 :=
  Gate.hadamard * turnPhaseGate (-φ)

/-- Exact equatorial measurement of one qubit entangled with an arbitrary finite reference.
The measured qubit is discarded and the reference state is returned with the bit outcome. -/
noncomputable def rotatedMeasurement {R : Type*} [Fintype R] [DecidableEq R]
    (φ : ℝ) (ρ : Density (QWord 1 × R)) : PMF (Bool × Density R) :=
  ((ρ.applyUnitary (onFirst (rotatedGate φ))).measure (fun w => w.1 0)).map
    fun (b, post) => (b, post.discardFirst)

/-- Exact Fourier sampling with the measured register still present after measurement. -/
noncomputable def fourierSample {N κ : ℕ} [NeZero N] {R : Type*} [Fintype R] [DecidableEq R]
    (fit : N ≤ 2 ^ κ) (ρ : Density (QWord κ × R)) :
    PMF (QWord κ × Density (QWord κ × R)) :=
  (ρ.applyUnitary (onFirst (fourierGate fit))).measure Prod.fst

end LevelledHE.P2
