module

public import LevelledHE.Lib.GLevelled.ProgramFacts
public import LevelledHE.Lib.GInfra.Placement
public import LevelledHE.Sanity.P2.Quantum

/-! Independent physical fair bits and their computational-basis poststates. -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib.Probability Cslib.Quantum
open P2 (QWord Density PaperGate)
open LevelledHE.Sanity.P2.Quantum
open scoped ENNReal

/-- Measuring a Hadamard on a fresh zero wire produces a fair bit and sets only that wire. -/
theorem measure_hadamard_zero {n : ℕ} (wire : Fin n) (x : QWord n) (zero : x wire = false) :
    ((Density.basis x).applyUnitary ((PaperGate.h wire.val).matrix wire.isLt)).measure
      (fun z => z wire) =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, Density.basis (Function.update x wire bit))) := by
  classical
  let U := (PaperGate.h wire.val).matrix wire.isLt
  let post (b : Bool) : QWord n := Function.update x wire b
  have column (z : QWord n) (b : Bool) (hb : z wire = b) :
      U.val z x = if z = post b then (↑((Real.sqrt 2)⁻¹) : ℂ) else 0 := by
    have agrees : (∀ k, k ≠ wire → z k = x k) ↔ z = post b := by
      constructor
      · intro ho
        funext k
        by_cases hk : k = wire
        · subst k
          simpa [post] using hb
        · simpa [post, Function.update_of_ne hk] using ho k hk
      · rintro rfl k hk
        simp [post, Function.update_of_ne hk]
    simp [U, hadamard_place_entry, agrees, zero]
  have half : (↑((Real.sqrt 2)⁻¹) : ℂ) * star (↑((Real.sqrt 2)⁻¹) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have mass (b : Bool) : ((PMF.uniformOfFintype Bool) b).toReal = 1 / 2 := by
    norm_num [PMF.uniformOfFintype_apply]
  apply measure_of_branches
  intro b
  ext i j
  change classicalDensityBranch (fun z : QWord n => z wire) b ((Density.basis x).applyUnitary U).val i j =
    (((PMF.uniformOfFintype Bool) b).toReal • (Density.basis (post b)).val) i j
  rw [classicalDensityBranch_apply, Matrix.smul_apply, basis_entry]
  by_cases hread : i wire = b ∧ j wire = b
  · rw [ite_eq_left hread, apply_basis_entry, column i b hread.1, column j b hread.2, mass]
    by_cases hi : i = post b
    · by_cases hj : j = post b
      · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, half]
        norm_num [Complex.real_smul]
      · simp [hi, hj]
    · simp [hi]
  · have hpost : ¬ (i = post b ∧ j = post b) := by
      rintro ⟨rfl, rfl⟩
      exact hread (by simp [post])
    simp [hread, hpost]

/-- Replace the measured wires in a computational-basis word, in measurement order. -/
def writeMeasuredWord {n : ℕ} :
    {m : ℕ} → (Fin m → Fin n) → QWord n → QWord m → QWord n
  | 0, _, base, _ => base
  | _ + 1, wires, base, bits =>
    writeMeasuredWord (wires ∘ Fin.succ) (Function.update base (wires 0) (bits 0))
      (bits ∘ Fin.succ)

theorem writeMeasuredWord_eq_outside {n m : ℕ} (wires : Fin m → Fin n) (base : QWord n)
    (bits : QWord m) {i : Fin n} (hi : i ∉ Set.range wires) :
    writeMeasuredWord wires base bits i = base i := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih =>
    rw [writeMeasuredWord, ih (wires ∘ Fin.succ) _ (bits ∘ Fin.succ)]
    · exact Function.update_of_ne (fun heq => hi ⟨0, heq.symm⟩) _ _
    · rintro ⟨j, hj⟩
      exact hi ⟨j.succ, hj⟩

private theorem uniformQWord_succ (m : ℕ) :
    PMF.uniformOfFintype (QWord (m + 1)) = (PMF.uniformOfFintype Bool).bind
      (fun bit => (PMF.uniformOfFintype (QWord m)).map (Fin.cons bit)) := by
  rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)),
    ← PMF.uniformOfFintype_prod]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.consEquiv]

/-- A physical word draw on distinct fresh wires is uniform. Every measured bit is
appended to both records, and untouched wires retain the input basis word. -/
theorem runJointFrom_fairWord {b width n m : ℕ} (ideal : Gate (b + width + width))
    (schedule : FixedSchedule b width) (wires : Fin m → Fin n) (hw : Function.Injective wires)
    (base : QWord n) (hzero : ∀ i, base (wires i) = false) (history record : List Bool) :
    Program.runJointFrom ideal schedule (P2.fairWord wires) (Density.basis base) history record =
      (PMF.uniformOfFintype (QWord m)).map fun bits =>
        (history ++ List.ofFn bits, record ++ List.ofFn bits, bits,
          Density.basis (writeMeasuredWord wires base bits)) := by
  classical
  induction m generalizing base history record with
  | zero =>
    have hu : PMF.uniformOfFintype (QWord 0) = PMF.pure Fin.elim0 := by
      ext bits
      have h : bits = Fin.elim0 := Subsingleton.elim _ _
      simp [PMF.uniformOfFintype_apply, PMF.pure_apply, h, P2.QWord]
    change Program.runJointFrom ideal schedule (.done Fin.elim0) (Density.basis base) history record = _
    simp only [Program.runJointFrom, hu, PMF.pure_map,
      writeMeasuredWord, List.ofFn_zero, List.append_nil]
  | succ m ih =>
    have hd (j : Fin m) : wires j.succ ≠ wires 0 := fun h => Fin.succ_ne_zero j (hw h)
    have hz (bit : Bool) (j : Fin m) :
        Function.update base (wires 0) bit ((wires ∘ Fin.succ) j) = false := by
      rw [Function.comp_apply, Function.update_of_ne (hd j), hzero]
    change Program.runJointFrom ideal schedule ((P2.Program.fairBit (wires 0)).bind
      (fun bit => (@Fin.cons m (fun _ => Bool) bit) <$> P2.fairWord (wires ∘ Fin.succ))) (Density.basis base)
      history record = _
    rw [Lib.GInfra.runJointFrom_bind]
    have hfirst :
        Program.runJointFrom ideal schedule (P2.Program.fairBit (wires 0)) (Density.basis base)
          history record = (PMF.uniformOfFintype Bool).map fun bit =>
            (history ++ [bit], record ++ [bit], bit, Density.basis (Function.update base (wires 0) bit)) := by
      simp only [P2.Program.fairBit, P2.Program.applyGate, P2.Program.measureBit,
        Bind.bind, P2.Program.bind, Program.runJointFrom, measure_hadamard_zero _ _ (hzero 0),
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hfirst, PMF.bind_map, uniformQWord_succ, PMF.map_bind]
    apply congrArg ((PMF.uniformOfFintype Bool).bind)
    funext bit
    simp only [Function.comp_apply]
    rw [Lib.GLevelled.runJointFrom_map, ih _ (hw.comp (Fin.succ_injective m))
      _ (hz bit) _ _, PMF.map_comp, PMF.map_comp]
    congr 1
    funext tail
    simp only [Function.comp_apply, List.ofFn_succ, List.append_assoc, List.singleton_append,
      writeMeasuredWord, Fin.cons_zero, Fin.cons_succ, Function.comp_def]

/-- Only the continuation can contain an action after a word of ordinary fair bits. -/
theorem onlyAction_fairWord_bind {b width n m : ℕ} {α : Type} (wires : Fin m → Fin n)
    (next : QWord m → P2.Program b width n α)
    (hn : ∀ bits, Program.OnlyAction (next bits)) :
    Program.OnlyAction ((P2.fairWord wires).bind next) := by
  induction m with
  | zero => exact hn _
  | succ m ih =>
    change Program.OnlyAction ((P2.Program.gate (.h (wires 0)) (wires 0).isLt <|
      .measure (wires 0) fun bit =>
        (P2.fairWord (wires ∘ Fin.succ)).bind (fun tail => .done (Fin.cons bit tail))).bind next)
    simp only [P2.Program.bind, Program.OnlyAction]
    intro bit
    rw [show ((P2.fairWord (wires ∘ Fin.succ)).bind
      (fun tail => .done (Fin.cons bit tail))).bind next =
        (P2.fairWord (wires ∘ Fin.succ)).bind (fun tail => next (Fin.cons bit tail)) from
      bind_assoc (m := P2.Program b width n) _ _ _]
    exact ih _ _ fun tail => hn (Fin.cons bit tail)

/-- On every supported outcome of the exact word draw, the continuation starts at
the basis state with the measured bits written and the other wires unchanged. -/
theorem supportedCalls_fairWord_bind {b n m : ℕ} {α : Type} (D : GroupAction b)
    (wires : Fin m → Fin n) (hw : Function.Injective wires) (base : QWord n)
    (hzero : ∀ i, base (wires i) = false)
    (next : QWord m → P2.Program b D.pointBits n α)
    (hn : ∀ bits, (next bits).SupportedCalls D.toGroupAction
      (Density.basis (writeMeasuredWord wires base bits))) :
    ((P2.fairWord wires).bind next).SupportedCalls D.toGroupAction (Density.basis base) := by
  classical
  induction m generalizing base with
  | zero => exact hn _
  | succ m ih =>
    change ((P2.Program.gate (.h (wires 0)) (wires 0).isLt <|
      P2.Program.measure (wires 0) fun bit =>
        (P2.fairWord (wires ∘ Fin.succ)).bind (fun tail => .done (Fin.cons bit tail))).bind next
      ).SupportedCalls D.toGroupAction (Density.basis base)
    simp only [P2.Program.bind, P2.Program.SupportedCalls, measure_hadamard_zero _ _ (hzero 0)]
    intro res hrs
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hrs
    change (((P2.fairWord (wires ∘ Fin.succ)).bind
      (fun tail => .done (Fin.cons bit tail))).bind next).SupportedCalls D.toGroupAction _
    rw [show ((P2.fairWord (wires ∘ Fin.succ)).bind
      (fun tail => .done (Fin.cons bit tail))).bind next =
        (P2.fairWord (wires ∘ Fin.succ)).bind (fun tail => next (Fin.cons bit tail)) from
      bind_assoc (m := P2.Program b D.pointBits n) _ _ _]
    have hz (j : Fin m) :
        Function.update base (wires 0) bit ((wires ∘ Fin.succ) j) = false := by
      rw [Function.comp_apply, Function.update_of_ne (fun h => Fin.succ_ne_zero j (hw h)), hzero]
    exact ih _ (hw.comp (Fin.succ_injective m)) _ hz _ fun tail => hn (Fin.cons bit tail)

/-- The register of a placed procedure still starts at zero when all selection wires
are outside that placement. -/
theorem splitEquiv_writeMeasuredWord_fst {n m k : ℕ} (wires : Fin k → Fin m)
    (outer : Fin n ↪ Fin m) (hdisj : ∀ i j, wires i ≠ outer j) (bits : QWord k) :
    (splitEquiv outer (writeMeasuredWord wires (fun _ => false) bits)).1 = fun _ => false := by
  funext j
  exact writeMeasuredWord_eq_outside wires _ bits (fun ⟨i, h⟩ => hdisj i j h)

theorem supportedCalls_fairWord_then_rewire {b n k : ℕ} {α : Type} (D : GroupAction b)
    (wires : Fin k ↪ Fin n) (localProc : QWord k → P2.Procedure b D.pointBits α)
    (outer : ∀ bits, Fin (localProc bits).qubits ↪ Fin n)
    (hdisj : ∀ bits i j, wires i ≠ outer bits j)
    (hlocal : ∀ bits, (localProc bits).program.SupportedCalls D.toGroupAction (localProc bits).initialState) :
    ((P2.fairWord wires).bind (fun bits => (localProc bits).program.rewire (outer bits))).SupportedCalls
      D.toGroupAction (Density.basis (fun _ => false)) := by
  apply supportedCalls_fairWord_bind D wires wires.injective (fun _ => false) (fun _ => rfl)
  intro bits
  rw [← Lib.GInfra.density_basis_split (outer bits), Lib.GInfra.supportedCalls_rewire,
    splitEquiv_writeMeasuredWord_fst wires (outer bits) (hdisj bits)]
  exact hlocal bits

/-- The controller law of a fair word followed by a procedure on disjoint fresh wires
is a mixture of the standalone law of that procedure indexed by the uniform word. -/
theorem runWithSchedule_fairWord_then_rewire {b n k : ℕ} {α : Type} (D : GroupAction b)
    (schedule : FixedSchedule b D.pointBits) (wires : Fin k ↪ Fin n)
    (localProc : QWord k → P2.Procedure b D.pointBits α)
    (outer : ∀ bits, Fin (localProc bits).qubits ↪ Fin n)
    (hdisj : ∀ bits i j, wires i ≠ outer bits j) :
    Procedure.runWithSchedule D schedule
      ⟨n, (P2.fairWord wires).bind (fun bits => (localProc bits).program.rewire (outer bits))⟩ =
    (PMF.uniformOfFintype (QWord k)).bind fun bits =>
      (Procedure.runWithSchedule D schedule (localProc bits)).map
        (fun (history, a) => (List.ofFn bits ++ history, a)) := by
  unfold Procedure.runWithSchedule Program.runJoint P2.Procedure.initialState
  rw [Lib.GInfra.runJointFrom_bind, runJointFrom_fairWord _ _ _ wires.injective _ (fun _ => rfl),
    PMF.bind_map, PMF.map_bind]
  congr 1
  funext bits
  simp only [Function.comp_apply, List.nil_append]
  rw [← Lib.GInfra.density_basis_split (outer bits), Lib.GInfra.runJointFrom_rewire,
    splitEquiv_writeMeasuredWord_fst wires (outer bits) (hdisj bits), PMF.map_comp]
  have hp := Lib.GInfra.runJointFrom_prefix D.coherentGate schedule (localProc bits).program
    (Density.basis (fun _ => false)) [] [] (List.ofFn bits) (List.ofFn bits)
  simp only [List.append_nil] at hp
  rw [hp, PMF.map_comp, PMF.map_comp]
  rfl

end LevelledHE.Lib.GClosed
end
