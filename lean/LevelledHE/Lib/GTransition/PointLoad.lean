module

public import LevelledHE.Lib.GTransition.Comparison
public import LevelledHE.Lib.GTransition.Supports
public import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum
open G.TransitionArithmetic (applyReversible)

/-- Point wires after the phase-control and actor registers. -/
def pointWires (b width : ℕ) : Fin width ↪ Fin (phaseRunQubits b width) :=
  (Fin.natAddEmb b).trans ((Fin.castAddEmb width).trans (Fin.natAddEmb 1))

def pointLoadStep {b width : ℕ} (pair : RawPointPair width) (i : Fin width) :
    List ReversibleGate :=
  let target := (pointWires b width i).val
  (if pair.1 i then [.flip target] else []) ++
    (if pair.1 i ^^ pair.2 i then [.cnot 0 target] else [])

def pointLoadGates (b : ℕ) {width : ℕ} (pair : RawPointPair width) : List ReversibleGate :=
  (List.finRange width).flatMap (pointLoadStep (b := b) pair)

private theorem pointWires_val (b width : ℕ) (i : Fin width) :
    (pointWires b width i).val = 1 + (b + i.val) := rfl

private theorem pointLoadStep_wellFormed {b width : ℕ} (pair : RawPointPair width) (i : Fin width) :
    ∀ g ∈ pointLoadStep (b := b) pair i, g.WellFormed (phaseRunQubits b width) := by
  intro g hg
  have hi := (pointWires b width i).isLt
  have hc := (phaseRunWire b width).isLt
  have hn : 0 ≠ (pointWires b width i).val := by rw [pointWires_val]; omega
  unfold pointLoadStep at hg
  rw [List.mem_append] at hg
  rcases hg with h | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h
  · subst g
    exact hi
  · subst g
    exact ⟨hc, hi, hn⟩

private theorem applyReversible_append {b width n : ℕ} (left right : List ReversibleGate) :
    (applyReversible (b := b) (width := width) (n := n) (left ++ right)) =
      (applyReversible left >>= fun _ => applyReversible right) := by
  induction left with
  | nil => rfl
  | cons g left ih =>
    let one : Program b width n Unit :=
      if h : g.WellFormed n then
        g.expand.attach.forM (fun a => Program.applyGate a.val (g.expand_wellFormed h a.property))
      else pure ()
    change (one >>= fun _ => (applyReversible (left ++ right))) =
      ((one >>= fun _ => applyReversible left) >>= fun _ => applyReversible right)
    rw [bind_assoc, ih]

private theorem pointLoadStep_eq {b width : ℕ} (pair : RawPointPair width) (i : Fin width) :
    applyReversible (b := b) (width := width) (n := phaseRunQubits b width) (pointLoadStep (b := b) pair i) =
      (do
        let target := pointWires b width i
        if pair.1 i then Program.flip target
        if pair.1 i ^^ pair.2 i then
          Program.applyGate (.cnot (phaseRunWire b width).val target.val)
            ⟨(phaseRunWire b width).isLt, target.isLt, by
              change 0 ≠ (pointWires b width i).val
              rw [pointWires_val]
              omega⟩) := by
  have hi := (pointWires b width i).isLt
  have hn : (ReversibleGate.cnot 0 (pointWires b width i).val).WellFormed (phaseRunQubits b width) :=
    ⟨(phaseRunWire b width).isLt, hi, by rw [pointWires_val]; omega⟩
  have hf : (ReversibleGate.flip (pointWires b width i).val).WellFormed (phaseRunQubits b width) := hi
  let t := pointWires b width i
  let c := phaseRunWire b width
  have hc : c.val ≠ t.val := hn.2.2
  have hCnot : applyReversible (b := b) (width := width) (n := phaseRunQubits b width)
      [.cnot 0 t.val] = Program.applyGate (.cnot c.val t.val) ⟨c.isLt, t.isLt, hc⟩ := by
    change ((if h : (ReversibleGate.cnot 0 t.val).WellFormed (phaseRunQubits b width) then
      (ReversibleGate.cnot 0 t.val).expand.attach.forM (fun a =>
        Program.applyGate a.val (ReversibleGate.expand_wellFormed h a.property)) else pure ()) >>=
          fun _ => pure ()) = _
    rw [dite_eq_left hn]
    rfl
  have hFlip : applyReversible (b := b) (width := width) (n := phaseRunQubits b width)
      [.flip t.val] = Program.flip t := by
    change ((if h : (ReversibleGate.flip t.val).WellFormed (phaseRunQubits b width) then
      (ReversibleGate.flip t.val).expand.attach.forM (fun a =>
        Program.applyGate a.val (ReversibleGate.expand_wellFormed h a.property)) else pure ()) >>=
          fun _ => pure ()) = _
    rw [dite_eq_left hf]
    rfl
  have hNil : applyReversible (b := b) (width := width) (n := phaseRunQubits b width) [] = pure () := rfl
  rw [pointLoadStep, applyReversible_append]
  change (applyReversible (if pair.1 i then [.flip t.val] else []) >>= fun _ =>
      applyReversible (if pair.1 i ^^ pair.2 i then [.cnot 0 t.val] else [])) =
    if pair.1 i then (Program.flip t >>= fun _ =>
      if pair.1 i ^^ pair.2 i then Program.applyGate (.cnot c.val t.val) ⟨c.isLt, t.isLt, hc⟩
      else pure ())
    else if pair.1 i ^^ pair.2 i then Program.applyGate (.cnot c.val t.val) ⟨c.isLt, t.isLt, hc⟩
      else pure ()
  cases h1 : pair.1 i <;> cases h2 : pair.2 i <;> simp_all

theorem pointLoadGates_program {b width : ℕ} (pair : RawPointPair width) :
    (writeControlledPoint pair : Program b width (phaseRunQubits b width) Unit) =
      applyReversible (pointLoadGates b pair) := by
  let step (i : Fin width) : Program b width (phaseRunQubits b width) Unit := do
    let target := pointWires b width i
    if pair.1 i then Program.flip target
    if pair.1 i ^^ pair.2 i then
      Program.applyGate (.cnot (phaseRunWire b width).val target.val)
        ⟨(phaseRunWire b width).isLt, target.isLt, by
          change 0 ≠ (pointWires b width i).val
          rw [pointWires_val]
          omega⟩
  let wires := List.finRange width
  change wires.forM step = applyReversible (wires.flatMap (pointLoadStep (b := b) pair))
  induction wires with
  | nil => rfl
  | cons i wires ih =>
    change (step i >>= fun _ => wires.forM step) = _
    rw [List.flatMap_cons, applyReversible_append, ← ih]
    exact congrArg (fun p => p >>= fun _ => wires.forM step) (pointLoadStep_eq pair i).symm

private theorem pointLoadStep_entries {b width : ℕ} (pair : RawPointPair width) (i : Fin width)
    (w : QWord (phaseRunQubits b width)) (j : Fin (phaseRunQubits b width)) :
    ((pointLoadStep (b := b) pair i).foldl (fun w g => g.apply w) w) j =
      if j = pointWires b width i then
        w j ^^ (if w (phaseRunWire b width) then pair.2 i else pair.1 i)
      else w j := by
  let t := pointWires b width i
  have hz : 0 < phaseRunQubits b width := (phaseRunWire b width).isLt
  have ht := t.isLt
  have hn : 0 ≠ t.val := by change 0 ≠ (pointWires b width i).val; rw [pointWires_val]; omega
  have hj : j.val = t.val ↔ j = t := Fin.val_inj
  have hread : readWire w t.val = w t := by simp [readWire, ht]
  have hread0 : readWire w 0 = w (phaseRunWire b width) := by simp [readWire, hz]; rfl
  change ((pointLoadStep (b := b) pair i).foldl (fun w g => g.apply w) w) j =
    if j = t then w j ^^ (if w (phaseRunWire b width) then pair.2 i else pair.1 i) else w j
  cases h1 : pair.1 i <;> cases h2 : pair.2 i <;> cases h3 : w (phaseRunWire b width) <;>
    by_cases heq : j = t <;>
      simp [pointLoadStep, ← show t = pointWires b width i from rfl, h1, h2, h3, heq, hj,
        flip_apply, cnot_apply, hread, hread0, setWire, hn, ht]

theorem pointLoadGates_entries {b width : ℕ} (pair : RawPointPair width)
    (w : QWord (phaseRunQubits b width)) (j : Fin (phaseRunQubits b width)) :
    ((pointLoadGates b pair).foldl (fun w g => g.apply w) w) j =
      if h : ∃ i, pointWires b width i = j then
        w j ^^ (if w (phaseRunWire b width) then pair.2 h.choose else pair.1 h.choose)
      else w j := by
  classical
  let wires := List.finRange width
  have hu : ∀ i : Fin width, i ∈ wires := fun i => List.mem_finRange i
  have hnodup : wires.Nodup := List.nodup_finRange width
  change ((wires.flatMap (pointLoadStep (b := b) pair)).foldl (fun w g => g.apply w) w) j = _
  have aux (l : List (Fin width)) (nd : l.Nodup) (w : QWord (phaseRunQubits b width))
      (j : Fin (phaseRunQubits b width)) :
      ((l.flatMap (pointLoadStep (b := b) pair)).foldl (fun w g => g.apply w) w) j =
      if h : ∃ i ∈ l, pointWires b width i = j then
        w j ^^ (if w (phaseRunWire b width) then pair.2 h.choose else pair.1 h.choose)
      else w j := by
    induction l generalizing w j with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.foldl_append, ih (List.nodup_cons.mp nd).2]
      rw [pointLoadStep_entries _ _ _ (phaseRunWire b width), ite_eq_right
        (show phaseRunWire b width ≠ pointWires b width i by
          intro h
          have hv := congrArg Fin.val h
          change 0 = _ at hv
          rw [pointWires_val] at hv
          omega), pointLoadStep_entries _ _ _ j]
      by_cases h : ∃ k ∈ l, pointWires b width k = j
      · have hc : ∃ k ∈ i :: l, pointWires b width k = j :=
          ⟨h.choose, List.mem_cons_of_mem _ h.choose_spec.1, h.choose_spec.2⟩
        have hw : h.choose = hc.choose :=
          (pointWires b width).injective (h.choose_spec.2.trans hc.choose_spec.2.symm)
        have hj : j ≠ pointWires b width i := by
          intro hj
          have hi : h.choose = i := (pointWires b width).injective (h.choose_spec.2.trans hj)
          exact (List.nodup_cons.mp nd).1 (hi ▸ h.choose_spec.1)
        rw [dite_eq_left h, dite_eq_left hc, ite_eq_right hj, hw]
      · rw [dite_eq_right h]
        by_cases hj : j = pointWires b width i
        · have hc : ∃ k ∈ i :: l, pointWires b width k = j := ⟨i, List.mem_cons_self .., hj.symm⟩
          have hi : hc.choose = i := (pointWires b width).injective (hc.choose_spec.2.trans hj)
          rw [ite_eq_left hj, dite_eq_left hc, hi]
        · rw [ite_eq_right hj, dite_eq_right]
          rintro ⟨k, hk, hkj⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hj hkj.symm
          · exact h ⟨k, hk, hkj⟩
  rw [aux wires hnodup w j]
  by_cases h : ∃ i, pointWires b width i = j
  · have hl : ∃ i ∈ wires, pointWires b width i = j := ⟨h.choose, hu _, h.choose_spec⟩
    have he : hl.choose = h.choose := (pointWires b width).injective (hl.choose_spec.2.trans h.choose_spec.symm)
    rw [dite_eq_left hl, dite_eq_left h, he]
  · have hl : ¬∃ i ∈ wires, pointWires b width i = j := fun ⟨i, _, hi⟩ => h ⟨i, hi⟩
    rw [dite_eq_right hl, dite_eq_right h]

theorem pointLoadGates_wellFormed {b width : ℕ} (pair : RawPointPair width) :
    ∀ g ∈ pointLoadGates b pair, g.WellFormed (phaseRunQubits b width) := by
  intro g hg
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  exact pointLoadStep_wellFormed pair i g hi

/-- The controlled point load sends a canonical actor and a blank point register
into the allowed coherent-action subspace. -/
theorem writeControlledPoint_supported {b : ℕ} (D : G.GroupAction b) (pair : PointPair D.Point)
    (ρ : Density (QWord (phaseRunQubits b D.pointBits)))
    (hρ : ρ.SupportedOn {x |
      (coherentBasisEquiv b D.pointBits (x ∘ Fin.natAddEmb 1)).1 ∈ groupBasis D.orderUpper.le ∧
      x ∘ pointWires b D.pointBits = fun _ => false})
    (h r : List Bool)
    (result : List Bool × List Bool × Unit × Density (QWord (phaseRunQubits b D.pointBits)))
    (hr : result ∈ (G.Program.runJointFrom D.coherentGate .exact
      (writeControlledPoint (G.encodePointPair D pair)) ρ h r).support) :
    result.2.2.2.SupportedOn {x | x ∘ Fin.natAddEmb 1 ∈ D.coherentBasis} := by
  classical
  let raw := G.encodePointPair D pair
  have hraw : (writeControlledPoint raw : Program b D.pointBits (phaseRunQubits b D.pointBits) Unit) =
      applyReversible (pointLoadGates b raw) := pointLoadGates_program raw
  change result ∈ (G.Program.runJointFrom D.coherentGate .exact (writeControlledPoint raw) ρ h r).support at hr
  rw [hraw, runJointFrom_applyReversible] at hr
  have hx := (PMF.mem_support_pure_iff _ _).mp hr
  rw [hx]
  apply supportedOn_reversible _ _ ?_ hρ
  · intro w hw
    let out := (pointLoadGates b raw).foldl (fun w g => g.apply w) w
    have hg : (coherentBasisEquiv b D.pointBits (out ∘ Fin.natAddEmb 1)).1 =
        (coherentBasisEquiv b D.pointBits (w ∘ Fin.natAddEmb 1)).1 := by
      funext i
      let j : Fin (phaseRunQubits b D.pointBits) :=
        (Fin.natAddEmb 1) ((Fin.castAddEmb D.pointBits) ((Fin.castAddEmb D.pointBits) i))
      change out j = w j
      unfold out
      rw [pointLoadGates_entries raw w j, dite_eq_right]
      rintro ⟨k, hj⟩
      have hv := congrArg Fin.val hj
      change 1 + (b + k.val) = 1 + i.val at hv
      have hi := i.isLt
      omega
    have hp : (coherentBasisEquiv b D.pointBits (out ∘ Fin.natAddEmb 1)).2.1 =
        if w (phaseRunWire b D.pointBits) then raw.2 else raw.1 := by
      funext i
      change out (pointWires b D.pointBits i) = _
      have ht : ∃ j, pointWires b D.pointBits j = pointWires b D.pointBits i := ⟨i, rfl⟩
      have hwz := congrFun hw.2 i
      change w (pointWires b D.pointBits i) = false at hwz
      have hi := (pointWires b D.pointBits).injective ht.choose_spec
      unfold out
      rw [pointLoadGates_entries, dite_eq_left ht, hwz, Bool.false_xor, hi]
      split <;> rfl
    change (coherentBasisEquiv b D.pointBits (out ∘ Fin.natAddEmb 1)).1 ∈ groupBasis D.orderUpper.le ∧
      (coherentBasisEquiv b D.pointBits (out ∘ Fin.natAddEmb 1)).2.1 ∈ pointBasis D.pointEncoding
    rw [hg, hp]
    refine ⟨hw.1, ?_⟩
    split
    · exact ⟨pair.2, rfl⟩
    · exact ⟨pair.1, rfl⟩
  · exact pointLoadGates_wellFormed raw

end LevelledHE.Lib.GTransition

end
