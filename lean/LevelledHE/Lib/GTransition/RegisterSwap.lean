module

public import LevelledHE.Lib.GTransition.Comparison
public import LevelledHE.Lib.GTransition.Reversible
public import LevelledHE.Lib.GTransition.Fusion
public import LevelledHE.Lib.GTransition.TrialMarginal

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Matrix
open G.TransitionArithmetic (swapRegisters)

private def swapWire {n width first second : ℕ} (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (i : Fin n) : Fin n :=
  if hi : first ≤ i.val ∧ i.val < first + width then ⟨second + (i.val - first), by omega⟩
  else if hi : second ≤ i.val ∧ i.val < second + width then ⟨first + (i.val - second), by omega⟩
  else i

private theorem swapWire_involutive {n width first second : ℕ}
    (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) :
    Function.Involutive (swapWire hfirst hsecond) := by
  intro i
  by_cases hf : first ≤ i.val ∧ i.val < first + width
  · simp only [swapWire, dite_eq_left hf]
    rw [dite_eq_right (show ¬(first ≤ second + (i.val - first) ∧
      second + (i.val - first) < first + width) by omega),
      dite_eq_left (show second ≤ second + (i.val - first) ∧ second + (i.val - first) < second + width by omega)]
    apply Fin.ext
    dsimp only
    omega
  · by_cases hs : second ≤ i.val ∧ i.val < second + width
    · simp only [swapWire, dite_eq_right hf, dite_eq_left hs]
      rw [dite_eq_left (show first ≤ first + (i.val - second) ∧ first + (i.val - second) < first + width by omega)]
      apply Fin.ext
      dsimp only
      omega
    · simp only [swapWire, dite_eq_right hf, dite_eq_right hs]

/-- The wire permutation implemented by the interval swap circuit. -/
@[no_expose] def swapWirePerm {n width first second : ℕ} (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) : Equiv.Perm (Fin n) :=
  (swapWire_involutive hfirst hsecond hsep).toPerm _

theorem swapWirePerm_symm {n width first second : ℕ} (hfirst : first + width ≤ n)
    (hsecond : second + width ≤ n) (hsep : first + width ≤ second ∨ second + width ≤ first) :
    (swapWirePerm hfirst hsecond hsep).symm = swapWirePerm hfirst hsecond hsep := by
  ext i
  rfl

theorem swapWirePerm_first {n width first second : ℕ} (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) (i : Fin n)
    (hi : first ≤ i.val ∧ i.val < first + width) :
    (swapWirePerm hfirst hsecond hsep i).val = second + (i.val - first) := by
  simp only [swapWirePerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, swapWire, dite_eq_left hi]

theorem swapWirePerm_second {n width first second : ℕ} (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) (i : Fin n)
    (hi : second ≤ i.val ∧ i.val < second + width) :
    (swapWirePerm hfirst hsecond hsep i).val = first + (i.val - second) := by
  simp only [swapWirePerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, swapWire,
    dite_eq_right (show ¬(first ≤ i.val ∧ i.val < first + width) by omega), dite_eq_left hi]

theorem swapWirePerm_outside {n width first second : ℕ} (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) (i : Fin n)
    (hf : ¬(first ≤ i.val ∧ i.val < first + width)) (hs : ¬(second ≤ i.val ∧ i.val < second + width)) :
    swapWirePerm hfirst hsecond hsep i = i := by
  simp only [swapWirePerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, swapWire, dite_eq_right hf, dite_eq_right hs]

def wordPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (QWord n) :=
  Equiv.arrowCongr p (Equiv.refl Bool)

theorem swapRegisters_wordPermutation {n width first second : ℕ} (w : QWord n)
    (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) :
    (swapRegisters width first second).foldl (fun w g => g.apply w) w =
      wordPermutation (swapWirePerm hfirst hsecond hsep) w := by
  funext i
  change _ = w (swapWirePerm hfirst hsecond hsep i)
  rw [swapRegisters_apply w hfirst hsecond hsep i]
  by_cases hf : first ≤ i.val ∧ i.val < first + width
  · simp only [ite_eq_left hf, readWire, dite_eq_left (show second + (i.val - first) < n by omega)]
    congr 1
    exact (Fin.ext (swapWirePerm_first hfirst hsecond hsep i hf)).symm
  · by_cases hs : second ≤ i.val ∧ i.val < second + width
    · simp only [ite_eq_right hf, ite_eq_left hs, readWire,
        dite_eq_left (show first + (i.val - second) < n by omega)]
      congr 1
      exact (Fin.ext (swapWirePerm_second hfirst hsecond hsep i hs)).symm
    · rw [ite_eq_right hf, ite_eq_right hs, swapWirePerm_outside hfirst hsecond hsep i hf hs]

/-- The reversible swap transports arbitrary matrix entries, including off-diagonal terms. -/
theorem applyUnitary_swapRegisters {n width first second : ℕ} (ρ : Density (QWord n))
    (hfirst : first + width ≤ n) (hsecond : second + width ≤ n)
    (hsep : first + width ≤ second ∨ second + width ≤ first) :
    ρ.applyUnitary (reversibleProgramUnitary n (swapRegisters width first second)) =
      ρ.reindex (wordPermutation (swapWirePerm hfirst hsecond hsep)).symm := by
  apply apply_permutation
  intro y x
  have he := congrFun (reversibleProgramUnitary_mulVec_ket (swapRegisters width first second)
    (swapRegisters_wellFormed hfirst hsecond hsep) x) y
  simpa only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, swapRegisters_wordPermutation x hfirst hsecond hsep] using he

def outsideIndexPermutation {k n : ℕ} (wires : Fin k ↪ Fin n) (p : Equiv.Perm (Fin n)) :
    OutsideIndex wires ≃ OutsideIndex (wires.trans p.toEmbedding) where
  toFun j := ⟨p j.val, fun ⟨i, hi⟩ => j.property ⟨i, p.injective hi⟩⟩
  invFun j := ⟨p.symm j.val, fun ⟨i, hi⟩ => j.property ⟨i, (p.symm_apply_eq.mp hi.symm).symm⟩⟩
  left_inv j := Subtype.ext (p.symm_apply_apply j.val)
  right_inv j := Subtype.ext (p.apply_symm_apply j.val)

def outsideWirePermutation {k n : ℕ} (wires : Fin k ↪ Fin n) (p : Equiv.Perm (Fin n)) :
    OutsideWires (wires.trans p.toEmbedding) ≃ OutsideWires wires :=
  Equiv.arrowCongr (outsideIndexPermutation wires p).symm (Equiv.refl Bool)

/-- A permutation of wire addresses transports a factored state to the new placement. -/
theorem reindex_wordPermutation_tensor {k n : ℕ} (wires : Fin k ↪ Fin n) (p : Equiv.Perm (Fin n))
    (localState : Density (QWord k)) (outside : Density (OutsideWires wires)) :
    ((localState.tensor outside).reindex (splitEquiv wires)).reindex (wordPermutation p).symm =
      ((localState.tensor (outside.reindex (outsideWirePermutation wires p))).reindex
        (splitEquiv (wires.trans p.toEmbedding))) := by
  apply Subtype.ext
  ext x y
  rfl

end LevelledHE.Lib.GTransition

end
