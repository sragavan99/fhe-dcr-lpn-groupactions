module

public import LevelledHE.Defs.G.TransitionArithmetic
public import LevelledHE.Lib.GSetup.Basis
public import LevelledHE.Lib.GInfra.Composition

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib.Quantum LevelledHE.G Matrix
open LevelledHE.P2 (QWord Density Program)
open LevelledHE.Lib.GSetup (BoundedPaperGate expandedGate paperUnitary mulVec_expandedGate_ket)

private theorem applyUnitary_mul {X : Type*} [Fintype X] [DecidableEq X] (ρ : Density X)
    (U V : unitaryGroup X ℂ) : (ρ.applyUnitary U).applyUnitary V = ρ.applyUnitary (V * U) := by
  apply Subtype.ext
  change V.val * (U.val * ρ.val * star U.val) * star V.val = (V.val * U.val) * ρ.val * star (V.val * U.val)
  rw [star_mul]
  simp only [mul_assoc]

private theorem paperUnitary_foldl {n : ℕ} (L : List (BoundedPaperGate n)) (U : Gate n) :
    L.foldl (fun V g => g.val.matrix g.property * V) U = paperUnitary L * U := by
  unfold paperUnitary
  simpa only [one_mul] using
    (List.foldl_hom (· * U) (l := L) (init := 1)
      (fun V g => (mul_assoc (g.val.matrix g.property) V U).symm))

private theorem paperUnitary_cons {n : ℕ} (g : BoundedPaperGate n) (L : List (BoundedPaperGate n)) :
    paperUnitary (g :: L) = paperUnitary L * g.val.matrix g.property := by
  change L.foldl (fun V g => g.val.matrix g.property * V) (g.val.matrix g.property * 1) = _
  rw [mul_one, paperUnitary_foldl]

/-- Evaluate a list of ordinary gates in chronological order without adding records. -/
theorem runJointFrom_applyGateList {b width n : ℕ} (ideal : Gate (b + width + width))
    (s : FixedSchedule b width) (gates : List (BoundedPaperGate n)) (ρ : Density (QWord n))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s (gates.forM fun g => P2.Program.applyGate g.val g.property) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (paperUnitary gates)) := by
  induction gates generalizing ρ with
  | nil =>
    change PMF.pure (history, record, (), ρ) = PMF.pure (history, record, (), ρ.applyUnitary 1)
    have h : ρ.applyUnitary 1 = ρ := by
      apply Subtype.ext
      change (1 : Matrix (QWord n) (QWord n) ℂ) * ρ.val * star 1 = ρ.val
      simp
    rw [h]
  | cons g gates ih =>
    change G.Program.runJointFrom ideal s
      (gates.forM fun g => P2.Program.applyGate g.val g.property)
      (ρ.applyUnitary (g.val.matrix g.property)) history record = _
    rw [ih, applyUnitary_mul, paperUnitary_cons]

/-- The unitary implemented by the reversible program, including its behavior on lists
containing skipped ill-formed commands. -/
noncomputable def reversibleProgramUnitary (n : ℕ) (gates : List ReversibleGate) : Gate n :=
  gates.foldr (fun gate later =>
    if h : gate.WellFormed n then later * paperUnitary (expandedGate gate h) else later) 1

private theorem forM_map {b width n : ℕ} {α β : Type*} (xs : List α)
    (f : α → β) (g : β → Program b width n Unit) :
    (xs.map f).forM g = xs.forM (g ∘ f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (g (f x) >>= (fun _ => (xs.map f).forM g)) =
      (g (f x) >>= (fun _ => xs.forM (g ∘ f)))
    rw [ih]

private theorem runJointFrom_expand {b width n : ℕ} (ideal : Gate (b + width + width))
    (s : FixedSchedule b width) (g : ReversibleGate) (h : g.WellFormed n)
    (ρ : Density (QWord n)) (history record : List Bool) :
    G.Program.runJointFrom ideal s (g.expand.attach.forM fun a =>
      P2.Program.applyGate a.val (g.expand_wellFormed h a.property)) ρ history record =
        PMF.pure (history, record, (), ρ.applyUnitary (paperUnitary (expandedGate g h))) := by
  have hg := runJointFrom_applyGateList ideal s (expandedGate g h) ρ history record
  simp only [expandedGate, forM_map] at hg
  exact hg

/-- The exact joint semantics of applying reversible gates consists solely of their deterministic
unitary update. The result and measurement records carry no extra information. -/
theorem runJointFrom_applyReversible {b width n : ℕ} (ideal : Gate (b + width + width))
    (s : FixedSchedule b width) (gates : List ReversibleGate) (ρ : Density (QWord n))
    (history record : List Bool) :
    G.Program.runJointFrom ideal s (TransitionArithmetic.applyReversible gates) ρ history record =
      PMF.pure (history, record, (), ρ.applyUnitary (reversibleProgramUnitary n gates)) := by
  induction gates generalizing ρ with
  | nil => exact runJointFrom_applyGateList ideal s [] ρ history record
  | cons g gates ih =>
    change G.Program.runJointFrom ideal s ((if valid : g.WellFormed n then
      g.expand.attach.forM (fun a => P2.Program.applyGate a.val (g.expand_wellFormed valid a.property))
      else pure ()).bind fun _ => TransitionArithmetic.applyReversible gates) ρ history record = _
    rw [GInfra.runJointFrom_bind, reversibleProgramUnitary, List.foldr_cons]
    by_cases h : g.WellFormed n
    · rw [dite_eq_left h, dite_eq_left h, runJointFrom_expand, PMF.pure_bind]
      dsimp only
      rw [ih, applyUnitary_mul]
      rfl
    · rw [dite_eq_right h, dite_eq_right h]
      change (PMF.pure (history, record, (), ρ)).bind (fun (h, r, _, post) =>
        G.Program.runJointFrom ideal s (TransitionArithmetic.applyReversible gates) post h r) = _
      rw [PMF.pure_bind]
      dsimp only
      exact ih ρ

/-- Every well-formed reversible program maps basis vectors by the ordinary Boolean gate list. -/
theorem reversibleProgramUnitary_mulVec_ket {n : ℕ} (gates : List ReversibleGate)
    (h : ∀ g ∈ gates, g.WellFormed n) (x : QWord n) :
    (reversibleProgramUnitary n gates).val.mulVec (ket x).ofLp =
      (ket (gates.foldl (fun w g => g.apply w) x)).ofLp := by
  induction gates generalizing x with
  | nil => simp [reversibleProgramUnitary]
  | cons g gates ih =>
    have hg := h g (List.mem_cons_self ..)
    simp only [reversibleProgramUnitary, List.foldr_cons, dite_eq_left hg, List.foldl_cons,
      Submonoid.coe_mul, ← Matrix.mulVec_mulVec, mulVec_expandedGate_ket]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) (g.apply x)

/-- A basis density follows the Boolean gate computation on the entire register. -/
theorem applyUnitary_reversible_basis {n : ℕ} (gates : List ReversibleGate)
    (h : ∀ g ∈ gates, g.WellFormed n) (x : QWord n) :
    (Density.basis x).applyUnitary (reversibleProgramUnitary n gates) =
      Density.basis (gates.foldl (fun w g => g.apply w) x) := by
  apply Subtype.ext
  simp only [Density.applyUnitary, Density.basis, star_eq_conjTranspose, mul_pureState_mul_conjTranspose,
    reversibleProgramUnitary_mulVec_ket gates h x, WithLp.toLp_ofLp]

end LevelledHE.Lib.GTransition

end
