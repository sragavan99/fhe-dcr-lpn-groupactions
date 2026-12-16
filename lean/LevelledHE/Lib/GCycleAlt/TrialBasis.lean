module

public import LevelledHE.Lib.GCycleAlt.TrialPrefix

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G P2 Cslib.Quantum Lib.GTransition Matrix

section Flat

variable {X R S : Type*} [Fintype X] [DecidableEq X] [Fintype R] [Fintype S]

private noncomputable def flatAmplitude (words : R ↪ X) (c : ℂ) (x : X) : ℂ :=
  if x ∈ Set.range words then c else 0

omit [Fintype X] in
private theorem flatState_entry (words : R ↪ X) (c : ℂ) (x y : X) :
    (pureState (WithLp.toLp 2 (flatAmplitude words c))) x y =
      if x ∈ Set.range words ∧ y ∈ Set.range words then c * star c else 0 := by
  rw [pureState_apply]
  change flatAmplitude words c x * star (flatAmplitude words c y) = _
  unfold flatAmplitude
  split_ifs <;> simp_all

omit [Fintype X] in
private theorem flatAmplitude_sum (words : R ↪ X) (c : ℂ) (x : X) :
    flatAmplitude words c x = ∑ r : R, if x = words r then c else 0 := by
  classical
  by_cases hx : x ∈ Set.range words
  · obtain ⟨r, rfl⟩ := hx
    rw [Finset.sum_eq_single r]
    · simp [flatAmplitude]
    · intro k _ hk
      simp [show words r ≠ words k from fun he => hk ((words.injective he).symm)]
    · simp
  · have h (r : R) : x ≠ words r := fun he => hx ⟨r, he.symm⟩
    simp [flatAmplitude, hx, h]

private theorem mulVec_flat (U : Matrix X X ℂ) (words : R ↪ X) (c : ℂ) (x : X) :
    (U *ᵥ flatAmplitude words c) x = ∑ r : R, U x (words r) * c := by
  classical
  simp only [Matrix.mulVec, dotProduct, flatAmplitude_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem mulVec_flat_permutation (U : Matrix X X ℂ) (before after : R ↪ X) (c : ℂ)
    (column : ∀ x r, U x (before r) = if x = after r then 1 else 0) :
    U *ᵥ flatAmplitude before c = flatAmplitude after c := by
  funext x
  rw [mulVec_flat, flatAmplitude_sum]
  simp only [column, ite_mul, one_mul, zero_mul]

private theorem applyUnitary_flat (ρ : Density X) (U : unitaryGroup X ℂ)
    (before : R ↪ X) (after : S ↪ X) (c d : ℂ)
    (hρ : ρ.val = pureState (WithLp.toLp 2 (flatAmplitude before c)))
    (hU : U.val *ᵥ flatAmplitude before c = flatAmplitude after d) :
    (ρ.applyUnitary U).val = pureState (WithLp.toLp 2 (flatAmplitude after d)) := by
  simp only [Density.applyUnitary, hρ, star_eq_conjTranspose, mul_pureState_mul_conjTranspose, hU]

end Flat

theorem trialPacked_control {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (point target : QWord D.pointBits) :
    trialPackedWord D bit actor point target (phaseRunWire b D.pointBits) = bit := by
  have h := Equiv.apply_symm_apply (splitWord 1 (b + D.pointBits + D.pointBits))
    ((fun _ => bit), (coherentBasisEquiv b D.pointBits).symm (D.groupEncoding actor, point, target))
  exact congrFun (congrArg Prod.fst h) 0

theorem trialPacked_data {b : ℕ} (D : G.GroupAction b) (bit : Bool) (actor : D.Group)
    (point target : QWord D.pointBits) :
    (coherentBasisEquiv b D.pointBits)
      ((trialPackedWord D bit actor point target) ∘ trialActionWires b D.pointBits) =
      (D.groupEncoding actor, point, target) := by
  have h := Equiv.apply_symm_apply (splitWord 1 (b + D.pointBits + D.pointBits))
    ((fun _ => bit), (coherentBasisEquiv b D.pointBits).symm (D.groupEncoding actor, point, target))
  exact (congrArg (fun x => (coherentBasisEquiv b D.pointBits) x.2) h).trans
    (Equiv.apply_symm_apply _ _)

private theorem trialPacked_update {b : ℕ} (D : G.GroupAction b) (bit bit' : Bool) (actor : D.Group)
    (point target : QWord D.pointBits) :
    Function.update (trialPackedWord D bit actor point target) (phaseRunWire b D.pointBits) bit' =
      trialPackedWord D bit' actor point target := by
  let w := phaseRunWire b D.pointBits
  apply (splitWord 1 (b + D.pointBits + D.pointBits)).injective
  apply Prod.ext
  · funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change Function.update (trialPackedWord D bit actor point target) w bit' w = _
    rw [Function.update_self]
    exact (trialPacked_control D bit' actor point target).symm
  · apply (coherentBasisEquiv b D.pointBits).injective
    change coherentBasisEquiv b D.pointBits
      (Function.update (trialPackedWord D bit actor point target) w bit' ∘ trialActionWires b D.pointBits) =
      coherentBasisEquiv b D.pointBits (trialPackedWord D bit' actor point target ∘ trialActionWires b D.pointBits)
    have he : Function.update (trialPackedWord D bit actor point target) w bit' ∘
        trialActionWires b D.pointBits = trialPackedWord D bit actor point target ∘ trialActionWires b D.pointBits := by
      funext j
      apply Function.update_of_ne
      intro h
      have hval := congrArg Fin.val h
      change 1 + j.val = 0 at hval
      omega
    rw [he, trialPacked_data, trialPacked_data]

private def zeroWord (w : ℕ) : QWord w := fun _ => false

private def trialActors {b : ℕ} (D : G.GroupAction b) :
    D.Group ↪ QWord (phaseRunQubits b D.pointBits) :=
  ⟨fun g => trialCoreWord D false g (zeroWord D.pointBits), by
    intro a c h
    have he := congrArg (fun w => (coherentBasisEquiv b D.pointBits)
      (w ∘ trialActionWires b D.pointBits)) h
    rw [trialPacked_data, trialPacked_data] at he
    exact D.groupEncoding.injective (congrArg Prod.fst he)⟩

private def trialMarked {b : ℕ} (D : G.GroupAction b)
    (point target : D.Group → Bool → QWord D.pointBits) :
    D.Group × Bool ↪ QWord (phaseRunQubits b D.pointBits) :=
  ⟨fun (g, bit) => trialPackedWord D bit g (point g bit) (target g bit), by
    rintro ⟨a, abit⟩ ⟨c, cbit⟩ h
    have hd := congrArg (fun w => (coherentBasisEquiv b D.pointBits)
      (w ∘ trialActionWires b D.pointBits)) h
    rw [trialPacked_data, trialPacked_data] at hd
    have hc := congrFun h (phaseRunWire b D.pointBits)
    change trialPackedWord D abit a (point a abit) (target a abit) (phaseRunWire b D.pointBits) =
      trialPackedWord D cbit c (point c cbit) (target c cbit) (phaseRunWire b D.pointBits) at hc
    rw [trialPacked_control, trialPacked_control] at hc
    exact Prod.ext (D.groupEncoding.injective (congrArg Prod.fst hd)) hc⟩

private noncomputable def hadamardScale : ℂ := ↑((Real.sqrt 2)⁻¹)

private theorem trialHadamard_column {b : ℕ} (D : G.GroupAction b) (g : D.Group)
    (y : QWord (phaseRunQubits b D.pointBits)) :
    let w := phaseRunWire b D.pointBits
    let after (bit : Bool) := trialCoreWord D bit g (zeroWord D.pointBits)
    ((PaperGate.h w.val).matrix w.isLt).val y (after false) =
      if y = after false ∨ y = after true then hadamardScale else 0 := by
  dsimp only
  let w := phaseRunWire b D.pointBits
  let after := fun bit => trialCoreWord D bit g (zeroWord D.pointBits)
  have hval : trialCoreWord D false g (zeroWord D.pointBits) (phaseRunWire b D.pointBits) = false :=
    trialPacked_control D false g _ _
  rw [Sanity.P2.Quantum.hadamard_place_entry, hval]
  simp only [Bool.and_false, Bool.false_eq_true, ite_false, one_mul, hadamardScale]
  apply if_congr _ rfl rfl
  change (∀ k, k ≠ w → y k = after false k) ↔ y = after false ∨ y = after true
  have hEq :
      (∀ k, k ≠ w → y k = after false k) ↔ y = Function.update (after false) w (y w) := by
    constructor
    · intro h
      funext k
      by_cases hk : k = w
      · subst k
        rw [Function.update_self]
      · rw [Function.update_of_ne hk]
        exact h k hk
    · intro h k hk
      rw [congrFun h k, Function.update_of_ne hk]
  have hup := trialPacked_update D false (y w) g (zeroWord D.pointBits) (zeroWord D.pointBits)
  rw [hEq, show Function.update (after false) w (y w) = after (y w) from hup]
  constructor
  · intro hy
    cases h : y w
    · exact Or.inl (by simpa only [h] using hy)
    · exact Or.inr (by simpa only [h] using hy)
  · rintro (rfl | rfl)
    · rw [show after false w = false from trialPacked_control D false g _ _]
    · rw [show after true w = true from trialPacked_control D true g _ _]

private theorem trialHadamard_mulVec {b : ℕ} (D : G.GroupAction b) (c : ℂ) :
    let w := phaseRunWire b D.pointBits
    let zero := zeroWord D.pointBits
    ((PaperGate.h w.val).matrix w.isLt).val *ᵥ flatAmplitude (trialActors D) c =
      flatAmplitude (trialMarked D (fun _ _ => zero) (fun _ _ => zero)) (hadamardScale * c) := by
  classical
  dsimp only
  funext x
  rw [mulVec_flat, flatAmplitude_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change ((PaperGate.h (phaseRunWire b D.pointBits).val).matrix
    (phaseRunWire b D.pointBits).isLt).val x (trialCoreWord D false g (zeroWord D.pointBits)) * c = _
  rw [trialHadamard_column]
  let before := trialMarked D (fun _ _ => zeroWord D.pointBits) (fun _ _ => zeroWord D.pointBits)
  let f := before (g, false)
  let t := before (g, true)
  have hne : f ≠ t := by
    intro h
    cases congrArg Prod.snd (before.injective h)
  change (if x = f ∨ x = t then hadamardScale else 0) * c =
    ∑ bit : Bool, if x = before (g, bit) then hadamardScale * c else 0
  rw [Fintype.sum_bool]
  change (if x = f ∨ x = t then hadamardScale else 0) * c =
    (if x = t then hadamardScale * c else 0) + (if x = f then hadamardScale * c else 0)
  by_cases hf : x = f
  · simp [hf, hne]
  · by_cases ht : x = t
    · simp [ht, Ne.symm hne]
    · simp [hf, ht]

private def controlledPoint {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (bit : Bool) : QWord D.pointBits :=
  D.pointEncoding (if bit then pair.2 else pair.1)

private theorem trialPacked_load {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (g : D.Group) (bit : Bool) (point target : QWord D.pointBits) :
    let raw := G.encodePointPair D pair
    (pointLoadGates b raw).foldl (fun w gate => gate.apply w) (trialPackedWord D bit g point target) =
      trialPackedWord D bit g (fun i => point i ^^ controlledPoint D pair bit i) target := by
  classical
  dsimp only
  let raw := G.encodePointPair D pair
  let input := trialPackedWord D bit g point target
  let out := (pointLoadGates b raw).foldl (fun w gate => gate.apply w) input
  let update : QWord D.pointBits := fun i => point i ^^ controlledPoint D pair bit i
  let control := phaseRunWire b D.pointBits
  let aw := trialActionWires b D.pointBits
  let header := splitWord 1 (b + D.pointBits + D.pointBits)
  have hbit : input control = bit := trialPacked_control D bit g point target
  have hfields : coherentBasisEquiv b D.pointBits (input ∘ aw) = (D.groupEncoding g, point, target) :=
    trialPacked_data D bit g point target
  have unchanged (j : Fin (phaseRunQubits b D.pointBits)) (h : ¬∃ i, pointWires b D.pointBits i = j) :
      out j = input j := by
    exact (pointLoadGates_entries raw input j).trans (dite_eq_right h)
  apply header.injective
  rw [show header (trialPackedWord D bit g update target) = _ from Equiv.apply_symm_apply _ _]
  apply Prod.ext
  · funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change out control = bit
    rw [unchanged control ?_, hbit]
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change 1 + (b + i.val) = 0 at he
    omega
  · apply (coherentBasisEquiv b D.pointBits).injective
    rw [Equiv.apply_symm_apply]
    change coherentBasisEquiv b D.pointBits (out ∘ aw) = _
    apply Prod.ext
    · rw [← show (coherentBasisEquiv b D.pointBits (input ∘ aw)).1 = _ from congrArg Prod.fst hfields]
      funext i
      let j := aw ((Fin.castAddEmb D.pointBits) ((Fin.castAddEmb D.pointBits) i))
      change out j = input j
      apply unchanged j
      rintro ⟨k, hk⟩
      have he := congrArg Fin.val hk
      change 1 + (b + k.val) = 1 + i.val at he
      have hi := i.isLt
      omega
    · apply Prod.ext
      · funext i
        change out (pointWires b D.pointBits i) = _
        have hh : ∃ j, pointWires b D.pointBits j = pointWires b D.pointBits i := ⟨i, rfl⟩
        have he := (pointWires b D.pointBits).injective hh.choose_spec
        have hpoint : input (pointWires b D.pointBits i) = point i :=
          congrFun (congrArg (fun f => f.2.1) hfields) i
        rw [show out (pointWires b D.pointBits i) =
          ((pointLoadGates b raw).foldl (fun w gate => gate.apply w) input) (pointWires b D.pointBits i) from rfl,
          pointLoadGates_entries, dite_eq_left hh, he, hbit, hpoint]
        cases bit <;> rfl
      · rw [← show (coherentBasisEquiv b D.pointBits (input ∘ aw)).2.2 = _ from congrArg (fun f => f.2.2) hfields]
        funext i
        let j := trialTargetWires b D.pointBits i
        change out j = input j
        apply unchanged j
        rintro ⟨k, hk⟩
        have he := congrArg Fin.val hk
        change 1 + (b + k.val) = 1 + (b + D.pointBits + i.val) at he
        have hk' := k.isLt
        omega

private theorem trialLoad_column {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (g : D.Group) (bit : Bool) (point target : QWord D.pointBits)
    (y : QWord (phaseRunQubits b D.pointBits)) :
    let load := reversibleProgramUnitary (phaseRunQubits b D.pointBits)
      (pointLoadGates b (G.encodePointPair D pair))
    load.val y (trialPackedWord D bit g point target) =
      if y = trialPackedWord D bit g (fun i => point i ^^ controlledPoint D pair bit i) target
      then 1 else 0 := by
  dsimp only
  have h := congrFun (reversibleProgramUnitary_mulVec_ket (pointLoadGates b (G.encodePointPair D pair))
    (pointLoadGates_wellFormed _) (trialPackedWord D bit g point target)) y
  rw [trialPacked_load] at h
  simpa only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

private theorem trialAction_local_column {b : ℕ} (D : G.GroupAction b) (g : D.Group)
    (p : D.Point) (target : QWord D.pointBits) (y : QWord (b + D.pointBits + D.pointBits)) :
    D.coherentGate.val y ((coherentBasisEquiv b D.pointBits).symm (D.groupEncoding g, D.pointEncoding p, target)) =
      if y = (coherentBasisEquiv b D.pointBits).symm
        (D.groupEncoding g, D.pointEncoding p, fun i => target i ^^ D.pointEncoding (D.act g p) i)
      then 1 else 0 := by
  classical
  unfold G.GroupAction.coherentGate P2.coherentActionGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  simp [P2.coherentActionBasis, P2.actionMask]

private theorem trialAction_column {b : ℕ} (D : G.GroupAction b) (g : D.Group) (bit : Bool)
    (p : D.Point) (target : QWord D.pointBits) (y : QWord (phaseRunQubits b D.pointBits)) :
    (place (trialActionWires b D.pointBits) D.coherentGate).val y
      (trialPackedWord D bit g (D.pointEncoding p) target) =
      if y = trialPackedWord D bit g (D.pointEncoding p) (fun i => target i ^^ D.pointEncoding (D.act g p) i)
      then 1 else 0 := by
  classical
  let aw := trialActionWires b D.pointBits
  let control := phaseRunWire b D.pointBits
  let afterTarget : QWord D.pointBits := fun i => target i ^^ D.pointEncoding (D.act g p) i
  let input := trialPackedWord D bit g (D.pointEncoding p) target
  let output := trialPackedWord D bit g (D.pointEncoding p) afterTarget
  change (place aw D.coherentGate).val y input = if y = output then 1 else 0
  have hcontrol : (∀ j, (¬∃ i, aw i = j) → y j = input j) ↔ y control = bit := by
    constructor
    · intro h
      rw [← trialPacked_control D bit g (D.pointEncoding p) target]
      apply h control
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      change 1 + i.val = 0 at hv
      omega
    · intro h j hj
      have hj0 : j.val = 0 := by
        by_contra hn
        have hix : j.val - 1 < b + D.pointBits + D.pointBits := by
          have hl := j.isLt
          change j.val < 1 + (b + D.pointBits + D.pointBits) at hl
          omega
        apply hj
        refine ⟨⟨j.val - 1, hix⟩, Fin.ext ?_⟩
        change 1 + (j.val - 1) = j.val
        omega
      have he : j = control := Fin.ext hj0
      subst j
      exact h.trans (trialPacked_control D bit g (D.pointEncoding p) target).symm
  have hin : input ∘ aw =
      (coherentBasisEquiv b D.pointBits).symm (D.groupEncoding g, D.pointEncoding p, target) := by
    apply (coherentBasisEquiv b D.pointBits).injective
    rw [Equiv.apply_symm_apply]
    exact trialPacked_data D bit g _ _
  have hout : output ∘ aw =
      (coherentBasisEquiv b D.pointBits).symm (D.groupEncoding g, D.pointEncoding p, afterTarget) := by
    apply (coherentBasisEquiv b D.pointBits).injective
    rw [Equiv.apply_symm_apply]
    exact trialPacked_data D bit g _ _
  simp only [place_apply, hcontrol, hin, trialAction_local_column D g p target, ← ite_and]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨hbit, hdata⟩
    apply (splitWord 1 (b + D.pointBits + D.pointBits)).injective
    apply Prod.ext
    · funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      change y control = output control
      exact hbit.trans (trialPacked_control D bit g _ _).symm
    · exact hdata.trans hout.symm
  · rintro rfl
    exact ⟨trialPacked_control D bit g _ _, hout⟩

/-- The exact trial point prefix distributes the canonical actor superposition between
the two controlled branches while retaining their coherence. -/
theorem trialPreReadout_flat {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits)))
    (incoming : ∀ x y, ρ.val x y =
      if (∃ g, x = trialCoreWord D false g (fun _ => false)) ∧
        (∃ g, y = trialCoreWord D false g (fun _ => false)) then (D.order : ℂ)⁻¹ else 0) :
    ∀ x y, (trialPreReadout D pair ρ).val x y =
      if x ∈ Set.range (trialPairWords D pair shift) ∧ y ∈ Set.range (trialPairWords D pair shift)
      then (2 * (D.order : ℂ))⁻¹ else 0 := by
  classical
  let zero := zeroWord D.pointBits
  let mark := trialMarked D (fun _ _ => zero) (fun _ _ => zero)
  let point (bit : Bool) := if bit then pair.2 else pair.1
  let encPoint (bit : Bool) := controlledPoint D pair bit
  let encTarget (g : D.Group) (bit : Bool) := D.pointEncoding (D.act g (point bit))
  let loaded := trialMarked D (fun _ => encPoint) (fun _ _ => zero)
  let acted := trialMarked D (fun _ => encPoint) encTarget
  let cleared := trialMarked D (fun _ _ => zero) encTarget
  let c : ℂ := ↑((Real.sqrt D.order)⁻¹)
  let d := hadamardScale * c
  let control := phaseRunWire b D.pointBits
  let load := reversibleProgramUnitary (phaseRunQubits b D.pointBits)
    (pointLoadGates b (G.encodePointPair D pair))
  let act := place (trialActionWires b D.pointBits) D.coherentGate
  let had := (PaperGate.h control.val).matrix control.isLt
  have hc : c * star c = (D.order : ℂ)⁻¹ := by
    simpa only [c, Complex.star_def, Complex.conj_ofReal] using sqrt_inv_mul_sqrt_inv D.order
  have hρ : ρ.val = pureState (WithLp.toLp 2 (flatAmplitude (trialActors D) c)) := by
    ext x y
    rw [incoming, flatState_entry, hc]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
      exact ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
    · rintro ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
      exact ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
  have hhad : (ρ.applyUnitary had).val = pureState (WithLp.toLp 2 (flatAmplitude mark d)) :=
    applyUnitary_flat ρ had (trialActors D) mark c d hρ (trialHadamard_mulVec D c)
  have hload : ((ρ.applyUnitary had).applyUnitary load).val =
      pureState (WithLp.toLp 2 (flatAmplitude loaded d)) := by
    apply applyUnitary_flat _ load mark loaded d d hhad
    apply mulVec_flat_permutation
    rintro y ⟨g, bit⟩
    have hzero : (fun i => zero i ^^ controlledPoint D pair bit i) = encPoint bit := by
      funext i
      exact Bool.false_xor _
    have h := trialLoad_column D pair g bit zero zero y
    rw [hzero] at h
    exact h
  have hact : (((ρ.applyUnitary had).applyUnitary load).applyUnitary act).val =
      pureState (WithLp.toLp 2 (flatAmplitude acted d)) := by
    apply applyUnitary_flat _ act loaded acted d d hload
    apply mulVec_flat_permutation
    rintro y ⟨g, bit⟩
    have hzero : (fun i => zero i ^^ D.pointEncoding (D.act g (point bit)) i) = encTarget g bit := by
      funext i
      exact Bool.false_xor _
    have h := trialAction_column D g bit (point bit) zero y
    rw [hzero] at h
    exact h
  have hend : (trialPreReadout D pair ρ).val =
      pureState (WithLp.toLp 2 (flatAmplitude cleared d)) := by
    change ((((ρ.applyUnitary had).applyUnitary load).applyUnitary act).applyUnitary load).val = _
    apply applyUnitary_flat _ load acted cleared d d hact
    apply mulVec_flat_permutation
    rintro y ⟨g, bit⟩
    have hzero : (fun i => encPoint bit i ^^ controlledPoint D pair bit i) = zero := by
      funext i
      exact Bool.xor_self _
    have h := trialLoad_column D pair g bit (encPoint bit) (encTarget g bit) y
    rw [hzero] at h
    exact h
  have hhalf : hadamardScale * star hadamardScale = (2 : ℂ)⁻¹ := by
    simpa only [hadamardScale, Complex.star_def, Complex.conj_ofReal, Nat.cast_ofNat] using sqrt_inv_mul_sqrt_inv 2
  have hd :
      d * star d = (2 * (D.order : ℂ))⁻¹ := by
    calc
      d * star d = (hadamardScale * star hadamardScale) * (c * star c) := by
        simp only [d, star_mul]
        ring
      _ = _ := by rw [hhalf, hc, _root_.mul_inv_rev, mul_comm]
  have hs (x : QWord (phaseRunQubits b D.pointBits)) :
      x ∈ Set.range cleared ↔ x ∈ Set.range (trialPairWords D pair shift) := by
    rw [trialPairWords_mem_iff D pair shift hidden]
    constructor
    · rintro ⟨⟨g, bit⟩, rfl⟩
      exact ⟨bit, g, rfl⟩
    · rintro ⟨bit, g, rfl⟩
      exact ⟨(g, bit), rfl⟩
  intro x y
  rw [hend, flatState_entry, hd]
  simp only [hs]

/-- The exact trial point program maps a canonical actor superposition to the
uniform target references and the two supported actor branches at each reference. -/
theorem trialPoint_recorded_law {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (shift : D.Group) (hidden : HasHiddenShift D pair shift)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits))) (history record : List Bool)
    (incoming : ∀ x y, ρ.val x y =
      if (∃ g, x = trialCoreWord D false g (fun _ => false)) ∧
        (∃ g, y = trialCoreWord D false g (fun _ => false)) then (D.order : ℂ)⁻¹ else 0) :
    ∃ post : D.Group → Density (QWord (phaseRunQubits b D.pointBits)),
      G.Program.runJointFrom D.coherentGate .exact
        (trialPointProgram b D.pointBits (G.encodePointPair D pair)) ρ history record =
        (Cslib.Probability.PMF.uniformOfFintype D.Group).map (fun g =>
          let bits := List.ofFn (pointTarget D pair.1 g)
          (history ++ bits, record ++ bits, (), post g)) ∧
      ∀ ref x y, let t := pointTarget D pair.1 ref
        (post ref).val x y =
          if (x = trialCoreWord D false ref t ∨ x = trialCoreWord D true (ref - shift) t) ∧
            (y = trialCoreWord D false ref t ∨ y = trialCoreWord D true (ref - shift) t)
          then 1 / 2 else 0 :=
  trialPoint_runJointFrom_of_flat D pair shift ρ history record (trialPreReadout_flat D pair shift hidden ρ incoming)

end LevelledHE.Lib.GCycleAlt

end
