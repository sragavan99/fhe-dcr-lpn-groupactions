module

public import LevelledHE.Lib.GTransition.Comparison
public import LevelledHE.Lib.GTransition.Reversible
public import LevelledHE.Lib.GInfra.Placement
public import CslibFrontier.Foundations.Data.BitString.Binary

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib Cslib.Quantum Matrix
open LevelledHE.Lib.GSetup (BoundedPaperGate paperUnitary)
open LevelledHE.Sanity.P2.Quantum (hadamard_place_entry)
open scoped ENNReal

private noncomputable def halfAmplitude : ℂ := ↑((Real.sqrt 2)⁻¹)

private noncomputable def wordAmplitude {n : ℕ} (active : List (Fin n)) (c : ℂ) :
    QWord n → ℂ :=
  fun x => if ∀ i, i ∉ active → x i = false then c else 0

private theorem hadamard_mulVec_wordAmplitude {n : ℕ} (active : List (Fin n)) (wire : Fin n)
    (fresh : wire ∉ active) (c : ℂ) :
    ((PaperGate.h wire.val).matrix wire.isLt).val.mulVec (wordAmplitude active c) =
      wordAmplitude (wire :: active) (halfAmplitude * c) := by
  classical
  funext y
  let x := Function.update y wire false
  have hz : x wire = false := Function.update_self .. 
  have ho (j : Fin n) (hj : j ≠ wire) : x j = y j := Function.update_of_ne hj ..
  have hcond : (∀ i, i ∉ active → x i = false) ↔ ∀ i, i ∉ wire :: active → y i = false := by
    constructor
    · intro h i hi
      have hn := not_or.mp (List.mem_cons.not.mp hi)
      rw [← ho i hn.1]
      exact h i hn.2
    · intro h i hi
      by_cases hEq : i = wire
      · subst i
        exact hz
      · rw [ho i hEq]
        exact h i (List.mem_cons.not.mpr (not_or.mpr ⟨hEq, hi⟩))
  change (∑ z, ((PaperGate.h wire.val).matrix wire.isLt).val y z * wordAmplitude active c z) = _
  rw [Finset.sum_eq_single x]
  · rw [hadamard_place_entry, ite_eq_left (fun i hi => (ho i hi).symm), hz, Bool.and_false]
    simp only [Bool.false_eq_true, ite_false, one_mul, wordAmplitude, hcond, halfAmplitude, mul_ite, mul_zero]
  · intro z _ hne
    rw [hadamard_place_entry]
    by_cases hs : ∀ i, i ≠ wire → y i = z i
    · have hzw : z wire ≠ false := by
        intro h
        apply hne
        funext i
        by_cases hEq : i = wire
        · subst i
          exact h.trans hz.symm
        · exact (hs i hEq).symm.trans (ho i hEq).symm
      have hbad : ¬∀ i, i ∉ active → z i = false := fun h => hzw (h wire fresh)
      simp [wordAmplitude, hbad]
    · simp [hs]
  · simp

private def hadamardGates {n : ℕ} (wires : List (Fin n)) : List (BoundedPaperGate n) :=
  wires.map fun i => ⟨.h i.val, i.isLt⟩

private theorem paperUnitary_mulVec_hadamards {n : ℕ} (wires : List (Fin n))
    (active : List (Fin n)) (h : (wires ++ active).Nodup) (c : ℂ) :
    (paperUnitary (hadamardGates wires)).val.mulVec (wordAmplitude active c) =
      wordAmplitude (wires ++ active) (halfAmplitude ^ wires.length * c) := by
  induction wires generalizing active c with
  | nil => simp [hadamardGates, paperUnitary]
  | cons i wires ih =>
    have h' : (wires ++ (i :: active)).Nodup := by
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp h
      obtain ⟨hw, ha, hd⟩ := List.nodup_append.mp ht
      refine List.nodup_append.mpr ⟨hw, List.nodup_cons.mpr
        ⟨fun ha => hi (List.mem_append_right _ ha), ha⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun heq => hi (List.mem_append_left _ (heq ▸ hx))
      · exact hd x hx y hy
    have hi : i ∉ active := fun ha => (List.nodup_cons.mp h).1 (List.mem_append_right wires ha)
    have hg :
        paperUnitary (hadamardGates (i :: wires)) =
          paperUnitary (hadamardGates wires) * ((PaperGate.h i.val).matrix i.isLt) := by
      unfold paperUnitary hadamardGates
      simp only [List.map_cons, List.foldl_cons, mul_one]
      simpa only [hadamardGates, one_mul] using
        (List.foldl_hom (· * ((PaperGate.h i.val).matrix i.isLt)) (l := hadamardGates wires)
          (init := 1) (fun U g => (mul_assoc (g.val.matrix g.property) U _).symm))
    rw [hg, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hadamard_mulVec_wordAmplitude _ _ hi,
      ih _ h', List.length_cons, pow_succ, mul_assoc]
    unfold wordAmplitude
    funext x
    simp only [List.mem_append, List.mem_cons, List.cons_append]
    simp only [or_left_comm]

/-- Applying Hadamards on distinct wires creates constant amplitudes on words that are
zero on the other wires. -/
private theorem hadamardGates_amplitudes {n : ℕ} (wires : List (Fin n)) (h : wires.Nodup) :
    (paperUnitary (hadamardGates wires)).val.mulVec (ket (fun _ : Fin n => false)).ofLp =
      wordAmplitude wires (halfAmplitude ^ wires.length) := by
  have hz : (ket (fun _ : Fin n => false)).ofLp = wordAmplitude [] 1 := by
    funext x
    rw [ket_apply, wordAmplitude]
    simp [funext_iff]
  rw [hz, paperUnitary_mulVec_hadamards wires [] (by simpa using h), List.append_nil, mul_one]

/-- The actor payload occupies the first wires of a proposal register. -/
def proposalWires (b : ℕ) : Fin b ↪ Fin (actorAttemptQubits b) :=
  (Fin.castAddEmb 1).trans (Fin.castAddEmb (b + 1))

private def proposalWord {b : ℕ} (v : QWord b) : QWord (actorAttemptQubits b) :=
  fun i => if hi : i.val < b then v ⟨i.val, hi⟩ else false

private def comparisonPermutation (b order : ℕ) : Equiv.Perm (QWord (actorAttemptQubits b)) :=
  let gates := (G.TransitionArithmetic.actorComparison b order).gates
  let h := actorComparison_wellFormed b order
  ⟨(fun w => gates.foldl (fun x g => g.apply x) w),
    (fun w => gates.reverse.foldl (fun x g => g.apply x) w),
    (fun w => reversible_foldl_reverse gates h w),
    fun w => by
      simpa only [List.reverse_reverse] using reversible_foldl_reverse gates.reverse
        (fun g hg => h g (List.mem_reverse.mp hg)) w⟩

private theorem comparisonPermutation_word {b order : ℕ} (v : QWord b) :
    comparisonPermutation b order (proposalWord v) =
      setWire (proposalWord v) b (decide (wordNat v < order)) := by
  have hsize : wordNat v < 2 ^ b := by
    have h := (BitString.equivFin b v).isLt
    rwa [BitString.val_equivFin_eq_ofBits] at h
  apply actorComparison_apply _ hsize
  · intro i hi
    simp [readWire, proposalWord, wordNat, hi, show i < actorAttemptQubits b by unfold actorAttemptQubits; omega]
  · simp [readWire, proposalWord]
  · intro i hi
    simp [readWire, proposalWord, show ¬(b + 1 + i < b) by omega]

private theorem comparison_mulVec {b order : ℕ} (v : QWord (actorAttemptQubits b) → ℂ)
    (x : QWord (actorAttemptQubits b)) :
    (reversibleProgramUnitary (actorAttemptQubits b) (G.TransitionArithmetic.actorComparison b order).gates).val.mulVec v
      (comparisonPermutation b order x) = v x := by
  classical
  let P := comparisonPermutation b order
  let U := (reversibleProgramUnitary (actorAttemptQubits b) (G.TransitionArithmetic.actorComparison b order).gates).val
  have entry (y z : QWord (actorAttemptQubits b)) : U y z = if y = P z then 1 else 0 := by
    have h := congrFun (reversibleProgramUnitary_mulVec_ket _ (actorComparison_wellFormed b order) z) y
    change U.mulVec (ket z).ofLp y = (ket (P z)).ofLp y at h
    simpa only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  show ∑ z, U (P x) z * v z = _
  simp [entry, P.injective.eq_iff, ite_mul]

private theorem proposalWord_amplitude {b : ℕ} (c : ℂ) (w : QWord (actorAttemptQubits b)) :
    wordAmplitude ((List.finRange b).map (proposalWires b)) c w =
      if w = proposalWord (w ∘ proposalWires b) then c else 0 := by
  classical
  unfold wordAmplitude
  congr 1
  apply propext
  have wires (i : Fin (actorAttemptQubits b)) :
      i ∈ (List.finRange b).map (proposalWires b) ↔ i.val < b := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨j, h⟩ => (congrArg Fin.val h) ▸ j.isLt,
      fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  constructor
  · intro h
    funext i
    by_cases hi : i.val < b
    · rw [proposalWord, dite_eq_left hi]
      rfl
    · rw [proposalWord, dite_eq_right hi]
      exact h i (mt (wires i).mp hi)
  · intro h i hi
    rw [h, proposalWord, dite_eq_right (mt (wires i).mpr hi)]

private theorem measure_fst {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (ρ : Density ι) (readout : ι → A) :
    (ρ.measure readout).map Prod.fst = (POVM.basis.measureDensity ρ.val ρ.property).map readout := by
  classical
  let law := (POVM.basis.measureDensity ρ.val ρ.property).map readout
  let post (a : A) : Density ι :=
    if h : a ∈ law.support then
      ⟨normalizeDensity (classicalDensityBranch readout a ρ.val),
        isDensityMatrix_normalize_classicalDensityBranch readout ρ.val ρ.property a h⟩
    else ρ
  change (law.bindOnSupport _).map Prod.fst = law
  have heq : ρ.measure readout = law.map fun a => (a, post a) := by
    unfold Density.measure
    change law.bindOnSupport _ = law.bind _
    rw [← PMF.bindOnSupport_eq_bind]
    congr 1
    funext a ha
    have ha' : a ∈ law.support := ha
    simp only [Function.comp_apply, post, dite_eq_left ha']
  change (ρ.measure readout).map Prod.fst = law
  rw [heq, PMF.map_comp]
  exact PMF.map_id law

private def proposalFlag (b : ℕ) : Fin (actorAttemptQubits b) :=
  ⟨b, by unfold actorAttemptQubits; omega⟩

private theorem proposalWord_read {b : ℕ} (v : QWord b) :
    proposalWord v ∘ proposalWires b = v := by
  funext i
  exact dite_eq_left i.isLt

private theorem sum_proposalWords {b : ℕ} (f : QWord b → ℂ) :
    (∑ w : QWord (actorAttemptQubits b),
      if w = proposalWord (w ∘ proposalWires b) then f (w ∘ proposalWires b) else 0) =
    ∑ v, f v := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun w _ => w ∘ proposalWires b) (fun v _ => proposalWord v)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun v _ => proposalWord_read v) (fun _ _ => rfl)
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, proposalWord_read]
  · intro w hw
    exact (Finset.mem_filter.mp hw).2.symm

private theorem halfAmplitude_norm (b : ℕ) :
    halfAmplitude ^ b * star (halfAmplitude ^ b) = (↑(((2 : ℝ) ^ b)⁻¹) : ℂ) := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [star_pow, ← mul_pow, halfAmplitude, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← mul_inv, hsqrt, ← Complex.ofReal_pow, inv_pow]

private noncomputable def actorBeforeMeasurement (b order : ℕ) : Density (QWord (actorAttemptQubits b)) :=
  ((Density.basis (fun _ : Fin (actorAttemptQubits b) => false)).applyUnitary
    (paperUnitary (hadamardGates ((List.finRange b).map (proposalWires b))))).applyUnitary
      (reversibleProgramUnitary (actorAttemptQubits b) (G.TransitionArithmetic.actorComparison b order).gates)

private theorem actorBeforeMeasurement_amplitudes (b order : ℕ) :
    ∃ ψ : EuclideanSpace ℂ (QWord (actorAttemptQubits b)),
      (actorBeforeMeasurement b order).val = pureState ψ ∧
      ∀ w, ψ.ofLp (comparisonPermutation b order w) =
        if w = proposalWord (w ∘ proposalWires b) then halfAmplitude ^ b else 0 := by
  let wires := (List.finRange b).map (proposalWires b)
  have hnodup : wires.Nodup :=
    (List.nodup_finRange b).map (proposalWires b).injective
  let U := (paperUnitary (hadamardGates wires)).val
  let V := (reversibleProgramUnitary (actorAttemptQubits b)
    (G.TransitionArithmetic.actorComparison b order).gates).val
  refine ⟨WithLp.toLp 2 (V.mulVec (U.mulVec (ket (fun _ : Fin (actorAttemptQubits b) => false)).ofLp)),
    ?_, ?_⟩
  · simp only [actorBeforeMeasurement, Density.basis, Density.applyUnitary, star_eq_conjTranspose,
      mul_pureState_mul_conjTranspose]
    rfl
  · intro w
    simp only [U, V]
    rw [hadamardGates_amplitudes wires hnodup, comparison_mulVec, proposalWord_amplitude]
    simp [wires]

private theorem reject_real_of_order_le {b order : ℕ} (horder : order < 2 ^ b) :
    (((actorBeforeMeasurement b order).measure (fun w => w (proposalFlag b))).map Prod.fst false) =
      ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹) := by
  classical
  rw [measure_fst, map_measureDensity_basis_apply]
  obtain ⟨ψ, hψ, hval⟩ := actorBeforeMeasurement_amplitudes b order
  rw [hψ]
  apply congrArg ENNReal.ofReal
  have hread (v : QWord b) :
      comparisonPermutation b order (proposalWord v) (proposalFlag b) = decide (wordNat v < order) := by
    rw [comparisonPermutation_word]
    simp [setWire, proposalFlag]
  simp only [Matrix.trace, Matrix.diag_apply, classicalDensityBranch_apply, and_self, pureState_apply]
  rw [← Equiv.sum_comp (comparisonPermutation b order) (fun w =>
    if w (proposalFlag b) = false then ψ.ofLp w * star (ψ.ofLp w) else 0)]
  simp only [hval]
  rw [show
    (∑ w : QWord (actorAttemptQubits b), if comparisonPermutation b order w (proposalFlag b) = false then
        (if w = proposalWord (w ∘ proposalWires b) then halfAmplitude ^ b else 0) *
          star (if w = proposalWord (w ∘ proposalWires b) then halfAmplitude ^ b else 0)
      else 0) =
      ∑ v : QWord b, if order ≤ wordNat v then halfAmplitude ^ b * star (halfAmplitude ^ b) else 0 by
    rw [← sum_proposalWords (fun v => if order ≤ wordNat v then
      halfAmplitude ^ b * star (halfAmplitude ^ b) else 0)]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w = proposalWord (w ∘ proposalWires b)
    · have hrw : comparisonPermutation b order w (proposalFlag b) =
          decide (wordNat (w ∘ proposalWires b) < order) :=
        (congrArg (fun z => comparisonPermutation b order z (proposalFlag b)) h).trans (hread _)
      simp only [ite_eq_left h, hrw, decide_eq_false_iff_not, not_lt]
    · simp [h]]
  rw [← (BitString.equivFin b).symm.sum_comp (fun v =>
    if order ≤ wordNat v then halfAmplitude ^ b * star (halfAmplitude ^ b) else 0)]
  have hn (i : Fin (2 ^ b)) : wordNat ((BitString.equivFin b).symm i) = i.val := by
    change Nat.ofBits _ = _
    rw [← BitString.val_equivFin_eq_ofBits, Equiv.apply_symm_apply]
  simp only [hn]
  rw [← Finset.sum_filter]
  have hfilter : ((Finset.univ : Finset (Fin (2 ^ b))).filter fun i => order ≤ i.val) =
      Finset.Ici (⟨order, horder⟩ : Fin (2 ^ b)) := by
    ext i
    simp
    rfl
  rw [hfilter, Finset.sum_const, Fin.card_Ici, halfAmplitude_norm, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem hadamardGates_forM {b width n : ℕ} (wires : List (Fin n)) :
    (hadamardGates wires).forM (fun g => Program.applyGate (κ := b) (p := width) g.val g.property) =
      wires.forM (fun i => Program.applyGate (.h i.val) i.isLt) := by
  induction wires with
  | nil => rfl
  | cons i wires ih =>
    change (Program.applyGate (.h i.val) i.isLt >>= fun _ => (hadamardGates wires).forM _) =
      (Program.applyGate (.h i.val) i.isLt >>= fun _ => wires.forM _)
    rw [ih]

private theorem runJointFrom_actorAttempt {b width : ℕ} (order : ℕ)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool) :
    G.Program.runJointFrom ideal schedule (actorAttemptProgram b order width)
        (Density.basis (fun _ => false)) history record =
      ((actorBeforeMeasurement b order).measure (fun x => x (proposalFlag b))).map
        (fun (bit, post) => (history ++ [bit], record ++ [bit], bit, post)) := by
  let wires := (List.finRange b).map (proposalWires b)
  have hlist (l : List (Fin b)) :
      ((l.map (proposalWires b)).forM fun w =>
        Program.applyGate (κ := b) (p := width) (.h w.val) w.isLt) =
      l.forM (fun i => Program.applyGate (.h ((proposalWires b) i).val) ((proposalWires b) i).isLt) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (Program.applyGate (.h ((proposalWires b) i).val) ((proposalWires b) i).isLt >>=
        fun _ => (l.map (proposalWires b)).forM _) =
        (Program.applyGate (.h ((proposalWires b) i).val) ((proposalWires b) i).isLt >>= fun _ => l.forM _)
      rw [ih]
  change G.Program.runJointFrom ideal schedule
    ((List.finRange b).forM (fun i => Program.applyGate (.h ((proposalWires b) i).val)
      ((proposalWires b) i).isLt) >>= fun _ =>
      G.TransitionArithmetic.applyReversible (G.TransitionArithmetic.actorComparison b order).gates >>= fun _ =>
      Program.measureBit (proposalFlag b)) (Density.basis (fun _ => false)) history record = _
  rw [← hlist (List.finRange b), ← hadamardGates_forM]
  change G.Program.runJointFrom ideal schedule
    (((hadamardGates wires).forM fun g => Program.applyGate g.val g.property).bind (fun _ =>
      (G.TransitionArithmetic.applyReversible (G.TransitionArithmetic.actorComparison b order).gates).bind
        (fun _ => Program.measureBit (proposalFlag b)))) (Density.basis (fun _ => false)) history record = _
  rw [GInfra.runJointFrom_bind, runJointFrom_applyGateList, PMF.pure_bind]
  dsimp only
  rw [GInfra.runJointFrom_bind, runJointFrom_applyReversible, PMF.pure_bind]
  rfl

/-- A proposal rejects precisely on the noncanonical words of the uniform actor register. -/
theorem actorAttempt_rejectProb {b width : ℕ} (order : ℕ) (horder : order < 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool) :
    ((G.Program.runJointFrom ideal schedule (actorAttemptProgram b order width)
        (Density.basis (fun _ => false)) history record).map (fun x => x.2.2.1)) false =
      ENNReal.ofReal ((2 ^ b - order : ℕ) * ((2 : ℝ) ^ b)⁻¹) := by
  rw [runJointFrom_actorAttempt, PMF.map_comp]
  exact reject_real_of_order_le horder

/-- The canonical basis word of an accepted actor has the comparison flag set and the
workspace clear. -/
def acceptedActorWord {b order : ℕ} [NeZero order] (horder : order ≤ 2 ^ b) :
    ZMod order ↪ QWord (actorAttemptQubits b) :=
  ⟨fun g i => if hi : i.val < b then groupEncoding horder g ⟨i.val, hi⟩ else decide (i.val = b), by
    intro x y h
    apply (groupEncoding horder).injective
    funext i
    have hi := congrFun h (proposalWires b i)
    simpa only [show (proposalWires b i).val = i.val from rfl, dite_eq_left i.isLt] using hi⟩

private theorem wordNat_groupEncoding {b order : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (g : ZMod order) : wordNat (groupEncoding horder g) = g.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold wordNat
  by_cases hi : i < b
  · exact Nat.testBit_ofBits_lt _ _ hi
  · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hi),
      Nat.testBit_lt_two_pow (g.val_lt.trans_le (horder.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))))]

private theorem comparison_groupEncoding {b order : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (g : ZMod order) :
    comparisonPermutation b order (proposalWord (groupEncoding horder g)) =
      acceptedActorWord horder g := by
  rw [comparisonPermutation_word, wordNat_groupEncoding, decide_eq_true g.val_lt]
  funext i
  by_cases h : i.val < b
  · have hne : i.val ≠ b := Nat.ne_of_lt h
    simp [acceptedActorWord, setWire, proposalWord, h, hne]
  · by_cases hEq : i.val = b
    · simp [acceptedActorWord, setWire, hEq]
    · simp [acceptedActorWord, setWire, proposalWord, h, hEq]

private theorem acceptedBranch_entries {b order : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (x y : QWord (actorAttemptQubits b)) :
    classicalDensityBranch (fun x => x (proposalFlag b)) true (actorBeforeMeasurement b order).val x y =
      if x ∈ Set.range (acceptedActorWord horder) ∧ y ∈ Set.range (acceptedActorWord horder) then
        halfAmplitude ^ b * star (halfAmplitude ^ b) else 0 := by
  classical
  obtain ⟨ψ, hρ, hψ⟩ := actorBeforeMeasurement_amplitudes b order
  have hamp (z : QWord (actorAttemptQubits b)) :
      (if z (proposalFlag b) = true then ψ.ofLp z else 0) =
        if z ∈ Set.range (acceptedActorWord horder) then halfAmplitude ^ b else 0 := by
    by_cases hz : z ∈ Set.range (acceptedActorWord horder)
    · obtain ⟨g, rfl⟩ := hz
      have hflag : acceptedActorWord horder g (proposalFlag b) = true := by
        simp [acceptedActorWord, proposalFlag]
      rw [ite_eq_left hflag, ite_eq_left ⟨g, rfl⟩, ← comparison_groupEncoding, hψ, proposalWord_read]
      exact ite_eq_left rfl
    · rw [ite_eq_right hz]
      obtain ⟨w, rfl⟩ := (comparisonPermutation b order).surjective z
      rw [hψ]
      split_ifs with hflag hw
      · exfalso
        let v := w ∘ proposalWires b
        have hv : wordNat v < order := by
          rw [hw, comparisonPermutation_word] at hflag
          simpa [v, setWire, proposalFlag] using hflag
        let g : ZMod order := wordNat v
        have hg : groupEncoding horder g = v := by
          funext i
          change g.val.testBit i.val = v i
          rw [show g.val = wordNat v from ZMod.val_natCast_of_lt hv]
          exact Nat.testBit_ofBits_lt _ _ i.isLt
        exact hz ⟨g, by rw [← comparison_groupEncoding, hg, ← hw]⟩
      · rfl
      · rfl
  rw [classicalDensityBranch_apply, hρ, pureState_apply]
  have hm :
      (if x (proposalFlag b) = true ∧ y (proposalFlag b) = true then
        ψ.ofLp x * star (ψ.ofLp y) else 0) =
      (if x (proposalFlag b) = true then ψ.ofLp x else 0) *
        star (if y (proposalFlag b) = true then ψ.ofLp y else 0) := by
    by_cases hx : x (proposalFlag b) = true <;> by_cases hy : y (proposalFlag b) = true <;>
      simp [hx, hy]
  rw [hm, hamp, hamp]
  by_cases hx : x ∈ Set.range (acceptedActorWord horder) <;>
    by_cases hy : y ∈ Set.range (acceptedActorWord horder) <;> simp [hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- Every accepted proposal is the uniform coherent state on the canonical group words,
with a fixed comparison flag and clear work wires. -/
theorem actorAttempt_success_entries {b order width : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool)
    (result : List Bool × List Bool × Bool × Density (QWord (actorAttemptQubits b)))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (actorAttemptProgram b order width)
      (Density.basis (fun _ => false)) history record).support) (haccept : result.2.2.1 = true)
    (x y : QWord (actorAttemptQubits b)) :
    result.2.2.2.val x y =
      if x ∈ Set.range (acceptedActorWord horder) ∧ y ∈ Set.range (acceptedActorWord horder) then
        (order : ℂ)⁻¹ else 0 := by
  classical
  rw [runJointFrom_actorAttempt] at hr
  obtain ⟨⟨bit, post⟩, hmeasure, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  change bit = true at haccept
  subst bit
  unfold Density.measure at hmeasure
  obtain ⟨actual, _, hpure⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp hmeasure
  have heq := (PMF.mem_support_pure_iff _ _).mp hpure
  have ht : actual = true := (congrArg Prod.fst heq).symm
  subst actual
  let branch := classicalDensityBranch
    (fun x => x (proposalFlag b)) true (actorBeforeMeasurement b order).val
  have hpost : post.val = normalizeDensity branch :=
    congrArg (fun p => (p.2 : Density (QWord (actorAttemptQubits b))).val) heq
  have htrace : branch.trace.re = (order : ℝ) * ((2 : ℝ) ^ b)⁻¹ := by
    change (∑ z, branch z z).re = _
    simp_rw [show ∀ z, branch z z = if z ∈ Set.range (acceptedActorWord horder) then
        halfAmplitude ^ b * star (halfAmplitude ^ b) else 0 from fun z => by
      simpa only [branch, and_self] using acceptedBranch_entries horder z z]
    rw [← Finset.sum_filter]
    have hfin : (Finset.univ.filter fun z => z ∈ Set.range (acceptedActorWord horder)) =
        Finset.univ.map (acceptedActorWord horder) := by
      ext z
      simp [Set.mem_range]
    rw [hfin, Finset.sum_const, Finset.card_map, Finset.card_univ, ZMod.card,
      halfAmplitude_norm, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  change post.val x y = _
  have hentry : branch x y = _ := acceptedBranch_entries horder x y
  rw [hpost, normalizeDensity_apply, Matrix.smul_apply, htrace, hentry]
  split
  · rw [halfAmplitude_norm, Complex.real_smul, ← Complex.ofReal_mul]
    have hpow : ((2 : ℝ) ^ b)⁻¹ ≠ 0 := by positivity
    rw [_root_.mul_inv_rev, mul_comm _ ((order : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hpow, mul_one,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  · rw [smul_zero]


theorem acceptedActorWord_read {b order : ℕ} [NeZero order] (horder : order ≤ 2 ^ b) (g : ZMod order) :
    (acceptedActorWord horder g) ∘ proposalWires b = groupEncoding horder g := by
  funext i
  exact dite_eq_left i.isLt

set_option backward.isDefEq.respectTransparency false in
/-- Every accepted branch is supported on canonically encoded actor words. -/
theorem actorAttempt_success_supported {b order width : ℕ} [NeZero order] (horder : order ≤ 2 ^ b)
    (ideal : Gate (b + width + width)) (schedule : G.FixedSchedule b width)
    (history record : List Bool)
    (result : List Bool × List Bool × Bool × Density (QWord (actorAttemptQubits b)))
    (hr : result ∈ (G.Program.runJointFrom ideal schedule (actorAttemptProgram b order width)
      (Density.basis (fun _ => false)) history record).support) (haccept : result.2.2.1 = true) :
    result.2.2.2.SupportedOn {x | x ∘ proposalWires b ∈ groupBasis horder} := by
  classical
  intro x y hxy
  rw [actorAttempt_success_entries horder ideal schedule history record result hr haccept,
    ite_eq_right]
  rintro ⟨⟨g, rfl⟩, ⟨g', rfl⟩⟩
  exact hxy.elim (fun hx => hx ⟨g, (acceptedActorWord_read horder g).symm⟩)
    (fun hy => hy ⟨g', (acceptedActorWord_read horder g').symm⟩)

end LevelledHE.Lib.GTransition

end
