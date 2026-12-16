module

public import LevelledHE.Lib.GTransition.TrialFourier
public import LevelledHE.Lib.GTransition.TrialPoint
public import LevelledHE.Lib.GTransition.Actor

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open Cslib.Quantum Cslib.Probability Matrix P2 G Lib.GTransition
open scoped ENNReal

section Pairs

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def pairAmplitude (a b : X) (x : X) : ℂ :=
  if x = a ∨ x = b then ↑((Real.sqrt 2)⁻¹) else 0

omit [Fintype X] in
private theorem pairState_entry (a b x y : X) :
    (pureState (WithLp.toLp 2 (pairAmplitude a b))) x y =
      if (x = a ∨ x = b) ∧ (y = a ∨ y = b) then (1 / 2 : ℂ) else 0 := by
  rw [pureState_apply]
  change pairAmplitude a b x * star (pairAmplitude a b y) = _
  by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b <;>
    simp [pairAmplitude, hx, hy]
  simpa only [Complex.ofReal_inv, Nat.cast_ofNat] using sqrt_inv_mul_sqrt_inv 2

/-- The equal-amplitude superposition on two distinct basis words. -/
noncomputable def pairDensity (a b : X) (h : a ≠ b) : Density X :=
  ⟨_, ⟨posSemidef_pureState (WithLp.toLp 2 (pairAmplitude a b)), by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, pairState_entry, and_self]
    have hsplit (x : X) :
        (if x = a ∨ x = b then (1 / 2 : ℂ) else 0) =
          (if x = a then (1 / 2 : ℂ) else 0) + (if x = b then (1 / 2 : ℂ) else 0) := by
      by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num⟩⟩

theorem pairDensity_entry (a b : X) (h : a ≠ b) (x y : X) :
    (pairDensity a b h).val x y =
      if (x = a ∨ x = b) ∧ (y = a ∨ y = b) then (1 / 2 : ℂ) else 0 :=
  pairState_entry a b x y

variable {R M : Type*} [Fintype R] [Nonempty R]

private theorem uniform_map_at (target : R ↪ M) (r : R) :
    ((PMF.uniformOfFintype R).map target) (target r) = PMF.uniformOfFintype R r := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [show target r ≠ target s from fun he => hs (target.injective he.symm)]
  · simp

private theorem uniform_map_outside (target : R ↪ M) {a : M} (ha : a ∉ Set.range target) :
    ((PMF.uniformOfFintype R).map target) a = 0 := by
  classical
  rw [PMF.map_apply]
  have h (r : R) : a ≠ target r := fun he => ha ⟨r, he.symm⟩
  simp [h]

variable [DecidableEq M]

/-- A computational readout distinguishes the pairs in a flat superposition and
retains the coherence between the two words in each pair. -/
theorem measure_embedded_pairs
    (words : R × Bool ↪ X) (target : R ↪ M) (readout : X → M)
    (reads : ∀ r bit, readout (words (r, bit)) = target r)
    (ρ : Density X)
    (flat : ∀ x y, ρ.val x y =
      if x ∈ Set.range words ∧ y ∈ Set.range words then (2 * (Fintype.card R : ℂ))⁻¹ else 0) :
    ρ.measure readout = (PMF.uniformOfFintype R).map fun r =>
      (target r, pairDensity (words (r, false)) (words (r, true))
        (by intro h; have he := congrArg Prod.snd (words.injective h); cases he)) := by
  classical
  let post (r : R) : Density X :=
    pairDensity (words (r, false)) (words (r, true))
      (by intro h; have he := congrArg Prod.snd (words.injective h); cases he)
  let law := (PMF.uniformOfFintype R).map target
  let extend (a : M) : Density X := if h : a ∈ Set.range target then post h.choose else ρ
  have hextend (r : R) : extend (target r) = post r := by
    have h : target r ∈ Set.range target := ⟨r, rfl⟩
    have he := target.injective h.choose_spec
    dsimp only [extend]
    rw [dite_eq_left h, he]
  have hmask (r : R) (x : X) :
      readout x = target r ∧ x ∈ Set.range words ↔ x = words (r, false) ∨ x = words (r, true) := by
    constructor
    · rintro ⟨hx, ⟨⟨s, bit⟩, rfl⟩⟩
      have hs := target.injective ((reads s bit).symm.trans hx)
      subst s
      cases bit <;> simp
    · rintro (rfl | rfl)
      · exact ⟨reads r false, ⟨_, rfl⟩⟩
      · exact ⟨reads r true, ⟨_, rfl⟩⟩
  have hno (a : M) (ha : a ∉ Set.range target) (x : X) :
      readout x = a → x ∉ Set.range words := by
    rintro hx ⟨⟨r, bit⟩, rfl⟩
    exact ha ⟨r, (reads r bit).symm.trans hx⟩
  have branches (a : M) :
      classicalDensityBranch readout a ρ.val = (law a).toReal • (extend a).val := by
    ext x y
    rw [classicalDensityBranch_apply, flat, Matrix.smul_apply]
    by_cases ha : a ∈ Set.range target
    · obtain ⟨r, rfl⟩ := ha
      rw [hextend, show law (target r) = _ from uniform_map_at target r]
      simp only [post, pairDensity_entry, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_ite, smul_zero]
      have hxy : (readout x = target r ∧ readout y = target r) ∧
          (x ∈ Set.range words ∧ y ∈ Set.range words) ↔
          (readout x = target r ∧ x ∈ Set.range words) ∧
          (readout y = target r ∧ y ∈ Set.range words) := by tauto
      simp only [← ite_and, hxy, hmask]
      congr 1
      simp only [Algebra.smul_def, map_inv₀, map_natCast, _root_.mul_inv_rev, one_div]
    · rw [show law a = 0 from uniform_map_outside target ha, ENNReal.toReal_zero, zero_smul]
      split
      · rename_i h
        simp [hno a ha x h.1]
      · rfl
  convert Sanity.P2.Quantum.measure_of_branches ρ readout law extend branches using 1
  rw [show law = _ from rfl, PMF.map_comp]
  congr 1
  funext r
  simp [Function.comp_apply, hextend, post]

end Pairs

/-- A trial register in control, actor, input-point, and target order. -/
def trialPackedWord {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (point target : QWord D.pointBits) : QWord (phaseRunQubits b D.pointBits) :=
  (splitWord 1 (b + D.pointBits + D.pointBits)).symm
    ((fun _ => bit), (coherentBasisEquiv b D.pointBits).symm (D.groupEncoding actor, point, target))

abbrev trialCoreWord {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (target : QWord D.pointBits) : QWord (phaseRunQubits b D.pointBits) :=
  trialPackedWord D bit actor (fun _ => false) target

private theorem trialPacked_fields {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (point target : QWord D.pointBits) :
    let fields := splitWord 1 (b + D.pointBits + D.pointBits) (trialPackedWord D bit actor point target)
    (fields.1, coherentBasisEquiv b D.pointBits fields.2) =
      ((fun _ => bit), D.groupEncoding actor, point, target) := by
  simp only [trialPackedWord, Equiv.apply_symm_apply]

private theorem trialCore_params_inj {b : ℕ} (D : G.GroupAction b)
    {bit1 bit2 : Bool} {a1 a2 : D.Group} {t1 t2 : QWord D.pointBits}
    (h : trialCoreWord D bit1 a1 t1 = trialCoreWord D bit2 a2 t2) :
    bit1 = bit2 ∧ a1 = a2 ∧ t1 = t2 := by
  have hs := congrArg (splitWord 1 (b + D.pointBits + D.pointBits)) h
  simp only [trialCoreWord, trialPackedWord, Equiv.apply_symm_apply, Prod.mk.injEq] at hs
  have hp := (coherentBasisEquiv b D.pointBits).symm.injective hs.2
  simp only [Prod.mk.injEq] at hp
  exact ⟨congrFun hs.1 0, D.groupEncoding.injective hp.1, hp.2.2⟩

abbrev trialTargetWires (b width : ℕ) : Fin width ↪ Fin (phaseRunQubits b width) :=
  (Fin.natAddEmb (b + width)).trans (trialActionWires b width)

private theorem trialCore_target {b : ℕ} (D : G.GroupAction b) (bit : Bool)
    (actor : D.Group) (target : QWord D.pointBits) :
    trialCoreWord D bit actor target ∘ trialTargetWires b D.pointBits = target := by
  have h := congrArg (fun w => w.2.2.2) (trialPacked_fields D bit actor (fun _ => false) target)
  exact h

def pointTarget {b : ℕ} (D : G.GroupAction b) (x : D.Point) :
    D.Group ↪ QWord D.pointBits :=
  ⟨fun g => D.pointEncoding (D.act g x), D.pointEncoding.injective.comp (D.act_bijective x).injective⟩

def trialPairWords {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point) (shift : D.Group) :
    D.Group × Bool ↪ QWord (phaseRunQubits b D.pointBits) :=
  ⟨fun (reference, bit) => trialCoreWord D bit (reference - (if bit then shift else 0))
      (pointTarget D pair.1 reference), by
    rintro ⟨g, bit⟩ ⟨h, bit'⟩ he
    obtain ⟨hb, _, ht⟩ := trialCore_params_inj D he
    exact Prod.ext ((pointTarget D pair.1).injective ht) hb⟩

theorem trialPairWords_mem_iff {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (word : QWord (phaseRunQubits b D.pointBits)) :
    word ∈ Set.range (trialPairWords D pair shift) ↔
      ∃ bit actor, word = trialCoreWord D bit actor
        (D.pointEncoding (D.act actor (if bit then pair.2 else pair.1))) := by
  constructor
  · rintro ⟨⟨ref, bit⟩, rfl⟩
    refine ⟨bit, ref - (if bit then shift else 0), ?_⟩
    have hMatch := (pointTrial_matching_actor D pair shift ref
      (ref - (if bit then shift else 0)) bit hidden).2 rfl
    exact congrArg (trialCoreWord D bit _) (congrArg D.pointEncoding hMatch.symm)
  · rintro ⟨bit, actor, rfl⟩
    let ref := actor + (if bit then shift else 0)
    have hActor : actor = ref - (if bit then shift else 0) := (add_sub_cancel_right ..).symm
    have hMatch := (pointTrial_matching_actor D pair shift ref actor bit hidden).2 hActor
    refine ⟨(ref, bit), ?_⟩
    change trialCoreWord D bit (ref - _) (D.pointEncoding (D.act ref pair.1)) = _
    rw [← hActor, hMatch]

/-- The ideal loaded-and-cleared trial records a uniform target reference and retains the
two coherent actor branches matching that reference. -/
theorem measure_trial_target {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point) (shift : D.Group)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits)))
    (flat : ∀ x y, ρ.val x y =
      if x ∈ Set.range (trialPairWords D pair shift) ∧ y ∈ Set.range (trialPairWords D pair shift)
        then (2 * (D.order : ℂ))⁻¹ else 0) :
    ∃ post : D.Group → Density (QWord (phaseRunQubits b D.pointBits)),
      ρ.measure (fun w => w ∘ trialTargetWires b D.pointBits) =
        (PMF.uniformOfFintype D.Group).map (fun g => (pointTarget D pair.1 g, post g)) ∧
      ∀ ref x y, let t := pointTarget D pair.1 ref
        (post ref).val x y =
          if (x = trialCoreWord D false ref t ∨ x = trialCoreWord D true (ref - shift) t) ∧
            (y = trialCoreWord D false ref t ∨ y = trialCoreWord D true (ref - shift) t)
          then 1 / 2 else 0 := by
  classical
  let words := trialPairWords D pair shift
  have hne (g : D.Group) : words (g, false) ≠ words (g, true) := by
    intro h
    have he := congrArg Prod.snd (words.injective h)
    cases he
  let post (g : D.Group) := pairDensity (words (g, false)) (words (g, true)) (hne g)
  refine ⟨post, ?_, ?_⟩
  · have hread (g : D.Group) (bit : Bool) :
        words (g, bit) ∘ trialTargetWires b D.pointBits = pointTarget D pair.1 g :=
      trialCore_target D bit _ _
    have hflat (x y : QWord (phaseRunQubits b D.pointBits)) :
        ρ.val x y =
          if x ∈ Set.range words ∧ y ∈ Set.range words then (2 * (Fintype.card D.Group : ℂ))⁻¹ else 0 := by
      simpa only [ZMod.card] using flat x y
    exact measure_embedded_pairs words (pointTarget D pair.1) _ hread ρ hflat
  · intro g x y
    simp only [post, pairDensity_entry, words, trialPairWords, Function.Embedding.coeFn_mk,
      Bool.false_eq_true, ite_false, ite_true, sub_zero]

end LevelledHE.Lib.GCycleAlt

end
