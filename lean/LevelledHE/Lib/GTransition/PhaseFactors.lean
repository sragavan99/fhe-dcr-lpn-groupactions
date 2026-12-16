module

public import LevelledHE.Lib.GTransition.Circuit
public import LevelledHE.Lib.GTransition.PhasePlacement

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Quantum Cslib.Probability Matrix
open P2 (PaperGate Density QWord OutsideWires WireHasPhase oneWire equatorialDensity fusionStep fusionSign)
open Sanity.P2.Quantum (basis_entry)
open scoped BigOperators Kronecker

private noncomputable def zeroQubit : Density (QWord 1) := Density.basis (fun _ => false)

private theorem zeroQubit_entry (x y : Bool) :
    qubitEntry zeroQubit x y = if x = false ∧ y = false then 1 else 0 := by
  rw [qubitEntry, zeroQubit, basis_entry]
  have h (z : Bool) : ((fun _ : Fin 1 => z) = fun _ => false) ↔ z = false := by
    constructor
    · exact fun hz => congrFun hz 0
    · rintro rfl
      rfl
  simp only [h]

private theorem zeroBasis_entries {n : ℕ} (x y : QWord n) :
    (Density.basis (fun _ : Fin n => false)).val x y = ∏ i, qubitEntry zeroQubit (x i) (y i) := by
  rw [basis_entry]
  by_cases h : x = (fun _ => false) ∧ y = (fun _ => false)
  · obtain ⟨rfl, rfl⟩ := h
    simp [zeroQubit_entry]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ : ∃ i, ¬(x i = false ∧ y i = false) := by
      by_contra hall
      push Not at hall
      exact h (funext (fun i => (hall i).1)) (funext (fun i => (hall i).2))
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zeroQubit_entry, ite_eq_right hi])).symm

/-- The freshly allocated register factors over all its wires. -/
theorem zeroBasis_hasFactors (n : ℕ) :
    HasQubitFactors (Function.Embedding.refl (Fin n)) (fun _ => Density.basis (fun _ => false))
      (Density.basis (fun _ => false)) (Density.basis (fun _ => false)) := by
  intro x y
  rw [zeroBasis_entries]
  have hout (z : QWord n) :
      (fun j : {j : Fin n // ¬∃ i, Function.Embedding.refl (Fin n) i = j} => z j.val) =
        fun _ => false := by
    funext j
    exact (j.property ⟨j.val, rfl⟩).elim
  rw [basis_entry, hout x, hout y, ite_eq_left ⟨rfl, rfl⟩, mul_one]
  rfl

/-- Product factors that are all zero on a trial register imply the freshness used by
the raw-trial placement theorem. -/
theorem HasQubitFactors.freshOn {n k : ℕ} (wires : Fin k ↪ Fin n)
    (factors : Fin n → Density (QWord 1)) (out : Density (OutsideWires (Function.Embedding.refl (Fin n))))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors (Function.Embedding.refl (Fin n)) factors out ρ)
    (hzero : ∀ i, factors (wires i) = Density.basis (fun _ => false)) : FreshOn wires ρ := by
  intro x y h
  have hi : ∃ i, ¬(x (wires i) = false ∧ y (wires i) = false) := by
    by_contra hall
    push Not at hall
    exact h.elim (fun hx => hx (funext (fun i => (hall i).1))) (fun hy => hy (funext (fun i => (hall i).2)))
  obtain ⟨i, hi⟩ := hi
  rw [hρ, Finset.prod_eq_zero (Finset.mem_univ (wires i)) ?_, zero_mul]
  change qubitEntry (factors (wires i)) (x (wires i)) (y (wires i)) = 0
  rw [show factors (wires i) = zeroQubit from hzero i, zeroQubit_entry, ite_eq_right hi]

/-- Pad a retained trial qubit with blank qubits in the local trial layout. -/
noncomputable def padTrialState {n : ℕ} (target : Fin n) (state : Density (QWord 1)) :
    Density (QWord n) :=
  (state.tensor (Density.basis (fun _ => false))).reindex (splitEquiv (oneWire target))

private theorem padTrialState_entries {n : ℕ} (target : Fin n)
    (state : Density (QWord 1)) (x y : QWord n) :
    (padTrialState target state).val x y =
      ∏ i, qubitEntry (Function.update (fun _ : Fin n => zeroQubit) target state i) (x i) (y i) := by
  classical
  let g := fun i : Fin n =>
    qubitEntry (Function.update (fun _ : Fin n => zeroQubit) target state i) (x i) (y i)
  change (padTrialState target state).val x y = ∏ i, g i
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ target)]
  change state.val (x ∘ oneWire target) (y ∘ oneWire target) *
    (Density.basis (fun _ : {i : Fin n // ¬∃ j : Fin 1, oneWire target j = i} => false)).val
      (fun j => x j.val) (fun j => y j.val) = _
  rw [qubitEntry_apply]
  have htarget : g target = qubitEntry state (x target) (y target) := by
    simp only [g, Function.update_self]
  rw [htarget, basis_entry]
  congr 1
  by_cases hzero : ∀ i : Fin n, i ≠ target → x i = false ∧ y i = false
  · have hpair : ((fun j : {i : Fin n // ¬∃ k : Fin 1, oneWire target k = i} => x j.val) = fun _ => false) ∧
        ((fun j : {i : Fin n // ¬∃ k : Fin 1, oneWire target k = i} => y j.val) = fun _ => false) := by
      exact ⟨funext (fun i => (hzero i.val (fun h => i.property ⟨0, h.symm⟩)).1),
        funext (fun i => (hzero i.val (fun h => i.property ⟨0, h.symm⟩)).2)⟩
    rw [ite_eq_left hpair]
    symm
    apply Finset.prod_eq_one
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    simp only [g, Function.update_of_ne hne, zeroQubit_entry, hzero i hne, and_self, ite_true]
  · push Not at hzero
    obtain ⟨i, hne, hi⟩ := hzero
    have hi' : ¬(x i = false ∧ y i = false) := by push Not; exact hi
    let j : {i : Fin n // ¬∃ k : Fin 1, oneWire target k = i} :=
      ⟨i, fun ⟨k, hk⟩ => hne hk.symm⟩
    rw [ite_eq_right (fun ⟨hx, hy⟩ => hi' ⟨congrFun hx j, congrFun hy j⟩)]
    symm
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    simp only [g, Function.update_of_ne hne, zeroQubit_entry, hi', ite_false]

/-- Install the replacement qubit and keep the original outside marginal. -/
noncomputable def installTrialState {k n : ℕ} (wires : Fin k ↪ Fin n) (target : Fin k)
    (initial : Density (QWord n)) (state : Density (QWord 1)) : Density (QWord n) :=
  ((padTrialState target state).tensor ((initial.reindex (splitEquiv wires).symm).discardFirst)).reindex
    (splitEquiv wires)

set_option backward.isDefEq.respectTransparency false in
/-- The replacement modifies only the factor on its retained target. This also
preserves every disjoint slot's zero factors. -/
theorem HasQubitFactors.installTrial {n k : ℕ} (wires : Fin k ↪ Fin n) (target : Fin k)
    (factors : Fin n → Density (QWord 1))
    (out : Density (OutsideWires (Function.Embedding.refl (Fin n))))
    (initial : Density (QWord n))
    (hinitial : HasQubitFactors (Function.Embedding.refl (Fin n)) factors out initial)
    (hzero : ∀ i, factors (wires i) = Density.basis (fun _ => false)) (state : Density (QWord 1)) :
    HasQubitFactors (Function.Embedding.refl (Fin n)) (Function.update factors (wires target) state) out
      (installTrialState wires target initial state) := by
  classical
  let basis := Density.basis (fun _ : Fin k => false)
  obtain ⟨outside, hsplit, hreplace⟩ := split_qubitFactors
    (Function.Embedding.refl (Fin n)) wires factors out initial hinitial basis (by
      intro x y
      rw [zeroBasis_entries]
      exact Finset.prod_congr rfl (fun i _ => by rw [hzero]; rfl))
  change Density (OutsideWires wires) at outside
  have hout : (initial.reindex (splitEquiv wires).symm).discardFirst = outside := by
    rw [show initial = (basis.tensor outside).reindex (splitEquiv wires) from hsplit,
      GInfra.density_reindex_trans, Equiv.symm_trans_self]
    change (Density.reindex (basis.tensor outside) (Equiv.refl _)).discardFirst = outside
    rw [GInfra.density_reindex_refl]
    apply Subtype.ext
    change partialTraceLeft (_ ⊗ₖ _) = _
    rw [partialTraceLeft_kronecker, basis.property.trace_eq_one, one_smul]
  unfold installTrialState
  rw [hout]
  apply hreplace
  · intro i hi
    exact Function.update_of_ne (fun h => hi ⟨target, h.symm⟩) ..
  · intro x y
    rw [padTrialState_entries]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = target
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne (fun he => h (wires.injective he)), hzero]
      rfl

theorem HasQubitFactors.retainQubit {n : ℕ} (factors : Fin n → Density (QWord 1))
    (out : Density (OutsideWires (Function.Embedding.refl (Fin n))))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors (Function.Embedding.refl (Fin n)) factors out ρ)
    (wire : Fin n) :
    G.retainQubit wire ρ = factors wire := by
  obtain ⟨rest, hsplit, -⟩ := split_qubitFactors (Function.Embedding.refl (Fin n)) (oneWire wire)
    factors out ρ hρ (factors wire) (by
      intro x y
      rw [Fin.prod_univ_one]
      exact qubitEntry_apply _ _ _)
  change Density (OutsideWires (oneWire wire)) at rest
  change ρ = ((factors wire).tensor rest).reindex (splitEquiv (oneWire wire)) at hsplit
  rw [hsplit]
  change ((Density.reindex _ _).reindex _).discardSecond = _
  rw [GInfra.density_reindex_trans, Equiv.symm_trans_self, GInfra.density_reindex_refl,
    GInfra.density_discardSecond_tensor]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Phase fusion step draws a uniform sign, updates the accumulator factor by the
signed input phase, and replaces the target by its measured basis state. -/
theorem HasQubitFactors.runFusion {b n : ℕ} (D : G.GroupAction b)
    (factors : Fin n → Density (QWord 1)) (out : Density (OutsideWires (Function.Embedding.refl (Fin n))))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors (Function.Embedding.refl (Fin n)) factors out ρ)
    (accumulator target : Fin n) (hne : accumulator ≠ target) (φ ψ : ℝ)
    (hφ : factors accumulator = equatorialDensity φ) (hψ : factors target = equatorialDensity ψ)
    (history record : List Bool) :
    ∃ post : Bool → Density (QWord n),
      G.Program.runJointFrom (b := b) (width := D.pointBits) D.coherentGate .exact
        (fusionStep accumulator target hne) ρ history record =
        (PMF.uniformOfFintype Bool).map (fun z => (history ++ [z], record ++ [z], z, post z)) ∧
      ∀ z, HasQubitFactors (Function.Embedding.refl (Fin n))
        (Function.update (Function.update factors accumulator (equatorialDensity (φ + fusionSign z ψ)))
          target (Density.basis (fun _ => z))) out (post z) := by
  obtain ⟨rest, he, hf⟩ := replace_fusion_factors (Function.Embedding.refl (Fin n))
    factors out ρ hρ accumulator target hne φ ψ hφ hψ
  let wires := (selectPair accumulator target hne).trans (Function.Embedding.refl (Fin n))
  let post (z : Bool) := fusionPlacement wires rest (equatorialDensity (φ + fusionSign z ψ))
    (Density.basis (fun _ => z))
  refine ⟨post, ?_, hf⟩
  let valid : (PaperGate.cnot (wires 0) (wires 1)).WellFormed n :=
    ⟨accumulator.isLt, target.isLt, fun h => hne (Fin.ext h)⟩
  change (((ρ.applyUnitary ((PaperGate.cnot (wires 0) (wires 1)).matrix valid)).measure
    (fun x => x (wires 1))).bind (fun (z, σ) =>
      PMF.pure (history ++ [z], record ++ [z], z, σ))) = _
  rw [he, cnot_matrix_eq wires, measure_placedFusion, PMF.bind_map]
  rfl

end LevelledHE.Lib.GTransition

end
