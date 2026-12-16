module

public import LevelledHE.Lib.GInfra.Density
public import LevelledHE.Lib.GInfra.Composition
public import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open Cslib.Quantum Cslib.Probability Matrix P2
open scoped ENNReal ComplexOrder

section Readout

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def readoutLaw {A : Type*} (ρ : Density X) (f : X → A) : PMF A :=
  (POVM.basis.measureDensity ρ.val ρ.property).map f

private noncomputable def readoutPost {A : Type*} [DecidableEq A] (ρ : Density X) (f : X → A) (a : A) :
    Density X := by
  classical
  exact if h : a ∈ (readoutLaw ρ f).support then
    ⟨normalizeDensity (classicalDensityBranch f a ρ.val),
      isDensityMatrix_normalize_classicalDensityBranch f ρ.val ρ.property a h⟩
  else ρ

private theorem readout_smul_post {A : Type*} [DecidableEq A] (ρ : Density X) (f : X → A) (a : A) :
    (readoutLaw ρ f a).toReal • (readoutPost ρ f a).val = classicalDensityBranch f a ρ.val := by
  classical
  unfold readoutPost
  split
  · apply measureDensity_smul_normalize_classicalDensityBranch f ρ.val ρ.property
  · rename_i h
    have hz : readoutLaw ρ f a = 0 := not_not.mp (by simpa only [PMF.mem_support_iff] using h)
    rw [hz, ENNReal.toReal_zero, zero_smul]
    exact (classicalDensityBranch_eq_zero_of_not_mem_support f ρ.val ρ.property a h).symm

private theorem measure_as_map {A : Type*} [DecidableEq A] (ρ : Density X) (f : X → A) :
    ρ.measure f = (readoutLaw ρ f).map (fun a => (a, readoutPost ρ f a)) :=
  Sanity.P2.Quantum.measure_of_branches ρ f _ _ (fun a => (readout_smul_post ρ f a).symm)

private theorem branch_smul {A : Type*} [DecidableEq A] (f : X → A) (a : A) (c : ℝ)
    (m : Matrix X X ℂ) :
    classicalDensityBranch f a (c • m) = c • classicalDensityBranch f a m := by
  ext x y
  by_cases h : f x = a ∧ f y = a <;> simp [classicalDensityBranch_apply, h]

private theorem branch_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : A) (b : B) (m : Matrix X X ℂ) :
    classicalDensityBranch g b (classicalDensityBranch f a m) =
      classicalDensityBranch (fun x => (f x, g x)) (a, b) m := by
  ext x y
  simp only [classicalDensityBranch_apply, Prod.mk.injEq, ← ite_and]
  apply if_congr
  · tauto
  · rfl
  · rfl

private theorem readoutLaw_toReal {A : Type*} [DecidableEq A] (ρ : Density X) (f : X → A) (a : A) :
    (readoutLaw ρ f a).toReal = (classicalDensityBranch f a ρ.val).trace.re := by
  unfold readoutLaw
  rw [map_measureDensity_basis_apply, ENNReal.toReal_ofReal]
  exact (Complex.nonneg_iff.mp (classicalDensityBranch_posSemidef f a ρ.property.posSemidef).trace_nonneg).1

private theorem readout_weighted_branch {A B : Type*} [DecidableEq A] [DecidableEq B]
    (ρ : Density X) (f : X → A) (g : X → B) (a : A) (b : B) :
    (readoutLaw ρ f a).toReal • classicalDensityBranch g b (readoutPost ρ f a).val =
      classicalDensityBranch (fun x => (f x, g x)) (a, b) ρ.val := by
  rw [← branch_smul, readout_smul_post, branch_pair]

private theorem readoutLaw_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (ρ : Density X) (f : X → A) (g : X → B) (a : A) (b : B) :
    readoutLaw ρ f a * readoutLaw (readoutPost ρ f a) g b =
      readoutLaw ρ (fun x => (f x, g x)) (a, b) := by
  have he :
      (readoutLaw ρ f a * readoutLaw (readoutPost ρ f a) g b).toReal =
        (readoutLaw ρ (fun x => (f x, g x)) (a, b)).toReal := by
    rw [ENNReal.toReal_mul, readoutLaw_toReal (readoutPost ρ f a) g b,
      readoutLaw_toReal ρ (fun x => (f x, g x)) (a, b), ← readout_weighted_branch ρ f g a b,
      Matrix.trace_smul, Complex.smul_re]
    rfl
  have h₁ := PMF.apply_ne_top (readoutLaw ρ f) a
  have h₂ := PMF.apply_ne_top (readoutLaw (readoutPost ρ f a) g) b
  have h₃ := PMF.apply_ne_top (readoutLaw ρ (fun x => (f x, g x))) (a, b)
  simpa only [ENNReal.ofReal_toReal (ENNReal.mul_ne_top h₁ h₂), ENNReal.ofReal_toReal h₃]
    using congrArg ENNReal.ofReal he

private theorem readoutPost_val_of_mem {A : Type*} [DecidableEq A] (ρ : Density X) (f : X → A) (a : A)
    (h : a ∈ (readoutLaw ρ f).support) :
    (readoutPost ρ f a).val = normalizeDensity (classicalDensityBranch f a ρ.val) := by
  classical
  unfold readoutPost
  rw [dite_eq_left h]

private theorem readoutPost_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (ρ : Density X) (f : X → A) (g : X → B) (a : A) (b : B)
    (h : (a, b) ∈ (readoutLaw ρ (fun x => (f x, g x))).support) :
    readoutPost (readoutPost ρ f a) g b = readoutPost ρ (fun x => (f x, g x)) (a, b) := by
  classical
  have hab : readoutLaw ρ f a * readoutLaw (readoutPost ρ f a) g b ≠ 0 := by
    rw [readoutLaw_pair]
    exact (PMF.mem_support_iff ..).mp h
  have ha : readoutLaw ρ f a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ∈ (readoutLaw (readoutPost ρ f a) g).support :=
    (PMF.mem_support_iff ..).mpr (right_ne_zero_of_mul hab)
  apply Subtype.ext
  rw [readoutPost_val_of_mem _ _ _ hb, readoutPost_val_of_mem _ _ _ h]
  rw [← readout_weighted_branch ρ f g a b,
    normalizeDensity_smul (ENNReal.toReal_ne_zero.mpr ⟨ha, PMF.apply_ne_top (readoutLaw ρ f) a⟩)]

/-- Measuring two classical readouts in sequence gives their joint readout and its
conditional state, including when the readouts share wires. -/
theorem measure_readout_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (ρ : Density X) (f : X → A) (g : X → B) :
    (ρ.measure f).bind (fun (a, post) => (post.measure g).map (fun (b, σ) => ((a, b), σ))) =
      ρ.measure (fun x => (f x, g x)) := by
  classical
  let pa := readoutLaw ρ f
  let pb (a : A) := readoutLaw (readoutPost ρ f a) g
  let joint := pa.bind fun a => (pb a).bind fun b => PMF.pure (a, b)
  have hjoint : joint = readoutLaw ρ (fun x => (f x, g x)) := by
    ext ⟨a, b⟩
    rw [Cslib.Probability.PMF.bind_pair_apply]
    exact readoutLaw_pair ρ f g a b
  simp only [measure_as_map, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hcompose : (pa.bind fun a => (pb a).map fun b =>
        ((a, b), readoutPost (readoutPost ρ f a) g b)) =
      joint.map (fun (a, b) => ((a, b), readoutPost (readoutPost ρ f a) g b)) := by
    unfold joint
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hcompose, hjoint]
  apply Cslib.Probability.PMF.map_congr_on_support
  rintro ⟨a, b⟩ hab
  exact Prod.ext rfl (readoutPost_pair ρ f g a b hab)

/-- Relabeling a readout by an injective map preserves the conditional state. -/
theorem measure_readout_embed {A B : Type*} [DecidableEq A] [DecidableEq B]
    (ρ : Density X) (f : X → A) (e : A ↪ B) :
    ρ.measure (e ∘ f) = (ρ.measure f).map (fun (a, σ) => (e a, σ)) := by
  classical
  let law := (readoutLaw ρ f).map e
  let post : B → Density X := fun b => if h : b ∈ Set.range e then readoutPost ρ f h.choose else ρ
  have hpost (a : A) : post (e a) = readoutPost ρ f a := by
    have h : e a ∈ Set.range e := ⟨a, rfl⟩
    dsimp only [post]
    rw [dite_eq_left h, e.injective h.choose_spec]
  have hlaw : readoutLaw ρ (e ∘ f) = law := (PMF.map_comp ..).symm
  suffices h : ρ.measure (e ∘ f) = law.map (fun b => (b, post b)) by
    rw [h, measure_as_map]
    simp only [law, PMF.map_comp]
    congr 1
    funext a
    simp only [Function.comp_apply, hpost]
  apply Sanity.P2.Quantum.measure_of_branches
  intro b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    have hbranch : classicalDensityBranch (e ∘ f) (e a) ρ.val = classicalDensityBranch f a ρ.val := by
      ext x y
      simp only [classicalDensityBranch_apply, Function.comp_apply, e.injective.eq_iff]
    have hval : law (e a) = readoutLaw ρ f a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro z hz
        simp [show e a ≠ e z from fun h => hz (e.injective h.symm)]
    rw [hbranch, hpost, hval, readout_smul_post]
  · have hzero : law b = 0 := by
      rw [PMF.map_apply]
      simp [show ∀ a, b ≠ e a from fun a h => hb ⟨a, h.symm⟩]
    rw [hzero, ENNReal.toReal_zero, zero_smul]
    apply classicalDensityBranch_eq_zero_of_not_mem_support
    change b ∉ (readoutLaw ρ (e ∘ f)).support
    rw [hlaw, PMF.mem_support_iff, not_not]
    exact hzero

private theorem measure_readout_const {A : Type*} [DecidableEq A] (ρ : Density X) (a : A) :
    ρ.measure (fun _ => a) = PMF.pure (a, ρ) := by
  rw [← PMF.pure_map (fun b => (b, ρ))]
  apply Sanity.P2.Quantum.measure_of_branches
  intro b
  ext x y
  by_cases h : b = a
  · subst b
    simp [classicalDensityBranch_apply, PMF.pure_apply]
  · simp [classicalDensityBranch_apply, PMF.pure_apply, h, Ne.symm h]

end Readout

/-- The sequential register measurement agrees with a single computational readout.
Both procedure records keep the measured bits in wire order. -/
theorem measureWord_runJointFrom {b width n m : ℕ} (ideal : Gate (b + width + width))
    (schedule : G.FixedSchedule b width) (wires : Fin m → Fin n) (ρ : Density (QWord n))
    (history record : List Bool) :
    G.Program.runJointFrom ideal schedule (P2.Program.measureWord wires) ρ history record =
      (ρ.measure (fun w => w ∘ wires)).map
        (fun (bits, σ) => (history ++ List.ofFn bits, record ++ List.ofFn bits, bits, σ)) := by
  classical
  induction m generalizing ρ history record with
  | zero =>
    have he : (fun w : QWord n => w ∘ wires) = (fun _ => (Fin.elim0 : QWord 0)) := by
      funext w i
      exact Fin.elim0 i
    rw [he, measure_readout_const, PMF.pure_map]
    simp [P2.Program.measureWord, G.Program.runJointFrom]
  | succ m ih =>
    let f : QWord n → Bool := fun w => w (wires 0)
    let g : QWord n → QWord m := fun w i => w (wires i.succ)
    let e := (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).toEmbedding
    have he : (fun w : QWord n => w ∘ wires) = e ∘ (fun w => (f w, g w)) := by
      funext w
      exact (Fin.cons_self_tail (w ∘ wires)).symm
    rw [he, measure_readout_embed (f := fun w => (f w, g w)), ← measure_readout_pair ρ f g]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (ρ.measure f).bind (fun (a, σ) =>
        G.Program.runJointFrom ideal schedule
          ((P2.Program.measureWord (fun i => wires i.succ)).bind (fun tail => .done (Fin.cons (α := fun _ : Fin (m + 1) => Bool) a tail)))
          σ (history ++ [a]) (record ++ [a])) = _
    congr 1
    funext x
    rcases x with ⟨a, σ⟩
    dsimp only
    rw [Lib.GInfra.runJointFrom_bind, ih, PMF.bind_map]
    change (σ.measure g).map (fun (tail, τ) =>
      ((history ++ [a]) ++ List.ofFn tail, (record ++ [a]) ++ List.ofFn tail,
        Fin.cons (α := fun _ : Fin (m + 1) => Bool) a tail, τ)) = _
    congr 1
    funext x
    rcases x with ⟨tail, τ⟩
    simp only [e, Equiv.toEmbedding_apply, Fin.consEquiv_apply, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ, List.append_assoc, List.singleton_append]

end LevelledHE.Lib.GCycleAlt

end
