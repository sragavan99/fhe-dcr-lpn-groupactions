module

public import LevelledHE.Defs.AppCircuit

/-!
# Converting NAND circuits to consecutive levels

Each intermediate layer provides one position per source wire. Level one introduces
the constants and seeds gate positions with zero. Later transitions preserve the inputs
and recompute every NAND from the preceding layer. A wire has its correct value once
the number of NAND rounds reaches its depth. The final layer exposes just the output.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits

/-- The serialized gate of a NAND circuit. -/
abbrev NandCode := NandOp × List ℕ

/-- Translate one serialized NAND gate without changing its wire positions. -/
def roundGate (g : NandCode) : LevelGate :=
  .nand (g.2.getD 0 0) (g.2.getD 1 0)

/-- Make one copy of every ordinary input. -/
def inputCopies (m : ℕ) : List LevelGate :=
  (List.range m).map LevelGate.id

/-- Implement the two extra input wires and initialize the gate positions. -/
def initialLayer (m : ℕ) (gates : List NandCode) : List LevelGate :=
  inputCopies m ++ (.const false :: .const true :: gates.map (fun _ => .const false))

/-- One round of simultaneous NAND updates in the source circuit's wire namespace. -/
def roundLayer (n : ℕ) (gates : List NandCode) : List LevelGate :=
  inputCopies n ++ gates.map roundGate

/-- Levelize using the circuit's serialized gates and its designated output wire. -/
def levelizeCode (D n : ℕ) (code : List NandCode × List ℕ) : LeveledCircuit where
  inputs := n - 2
  layers :=
    initialLayer (n - 2) code.1 ::
      (List.replicate (D - 2) (roundLayer n code.1) ++
        [[(roundLayer n code.1).getD (code.2.getD 0 0) (.const false)]])

/-- The levelizer is defined even for depths outside the statement's promise. -/
def levelize (p : ℕ × (Σ n, Circuit nandSignature n 1)) : LeveledCircuit :=
  levelizeCode p.1 p.2.1 p.2.2.code

private theorem length_inputCopies (m : ℕ) : (inputCopies m).length = m := by
  simp [inputCopies]

private theorem getD_inputCopies {m : ℕ} {i : ℕ} (hi : i < m) (d : LevelGate) :
    (inputCopies m).getD i d = .id i := by
  rw [inputCopies, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

private theorem length_initialLayer {m : ℕ} {gates : List NandCode} :
    (initialLayer m gates).length = m + 2 + gates.length := by
  simp [initialLayer, length_inputCopies, Nat.add_comm, Nat.add_left_comm]

private theorem length_roundLayer {n : ℕ} {gates : List NandCode} :
    (roundLayer n gates).length = n + gates.length := by
  simp [roundLayer, length_inputCopies]

private theorem getD_roundLayer_input {n i : ℕ} {gates : List NandCode} (hi : i < n) :
    (roundLayer n gates).getD i (.const false) = .id i := by
  rw [roundLayer, List.getD_append _ _ _ _ (by simpa [length_inputCopies] using hi)]
  exact getD_inputCopies hi _

private theorem getD_roundLayer_gate {n g : ℕ} (p : Program nandSignature n g) (j : Fin g) :
    (roundLayer n p.code).getD (n + j) (.const false) = roundGate (p.lines j).code := by
  have hj : (j : ℕ) < p.code.length := p.length_code.symm ▸ j.isLt
  rw [roundLayer, List.getD_append_right _ _ _ _ (by simp [length_inputCopies]), length_inputCopies,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj),
    List.getElem_map, ← List.getD_eq_getElem _ (NandOp.nand, []) hj, Program.getD_code]

private theorem roundGate_code {n g : ℕ} (line : Line nandSignature n g) :
    roundGate line.code = .nand (line.wires 0).toNat (line.wires 1).toNat := by
  rfl

private theorem roundLayer_read {n g : ℕ} (p : Program nandSignature n g) {gate : LevelGate}
    (hgate : gate ∈ roundLayer n p.code) {i : ℕ} (hi : i ∈ gate.reads) : i < n + g := by
  simp only [roundLayer, inputCopies, List.mem_append, List.mem_map] at hgate
  rcases hgate with ⟨j, hj, rfl⟩ | ⟨line, hline, rfl⟩
  · simp only [LevelGate.reads, List.mem_singleton] at hi
    subst i
    exact (List.mem_range.1 hj).trans_le (Nat.le_add_right ..)
  · rw [Program.code_eq_ofFn_lines] at hline
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hline
    simp only [roundGate_code, LevelGate.reads, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact Wire.toNat_lt _
    · exact Wire.toNat_lt _

private theorem initialLayer_read {m : ℕ} {gates : List NandCode} {gate : LevelGate}
    (hgate : gate ∈ initialLayer m gates) {i : ℕ} (hi : i ∈ gate.reads) : i < m := by
  simp only [initialLayer, inputCopies, List.mem_append, List.mem_map] at hgate
  rcases hgate with ⟨j, hj, rfl⟩ | hj
  · simp only [LevelGate.reads, List.mem_singleton] at hi
    simpa [hi] using List.mem_range.1 hj
  · simp only [List.mem_cons, List.mem_map] at hj
    rcases hj with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [LevelGate.reads] at hi

private theorem trace_gate_eq {n g : ℕ} (p : Program nandSignature n g)
    (x : Fin n → Bool) (j : Fin g) :
    p.trace nandInterpretation x (.gate j) =
      !(p.trace nandInterpretation x ((p.lines j).wires 0) &&
        p.trace nandInterpretation x ((p.lines j).wires 1)) := by
  exact (p.lines_eval nandInterpretation x j).symm

private theorem line_depth_le_of_wire_depth_le {n g : ℕ} (p : Program nandSignature n g)
    (j : Fin g) {h : ℕ} (hj : p.wireDepths (.gate j) ≤ h + 1) (r : Fin 2) :
    p.wireDepths ((p.lines j).wires r) ≤ h := by
  have he := p.lines_eval (depthInterpretation (fun _ => 1)) (fun _ => 0) j
  change (p.lines j).depth p.wireDepths = p.wireDepths (.gate j) at he
  exact ((p.lines j).depth_le_add_one_iff p.wireDepths).1 (he.symm ▸ hj) r

private theorem gate_wire_depth_pos {n g : ℕ} (p : Program nandSignature n g)
    (j : Fin g) : 0 < p.wireDepths (.gate j) := by
  have he := p.lines_eval (depthInterpretation (fun _ => 1)) (fun _ => 0) j
  change (p.lines j).depth p.wireDepths = p.wireDepths (.gate j) at he
  rw [← he]
  exact Line.depth_pos ..

private theorem getD_map_eval (gates : List LevelGate) (x : List Bool) (i : ℕ) :
    (gates.map (LevelGate.eval x)).getD i false =
      LevelGate.eval x (gates.getD i (.const false)) :=
  List.getD_map gates (.const false) (LevelGate.eval x)

private def inputValues {m : ℕ} (x : List Bool) : Fin (m + 2) → Bool :=
  Fin.append (fun i : Fin m => x.getD i false) ![false, true]

private theorem getD_initialLayer_input {m : ℕ} {gates : List NandCode} {x : List Bool}
    (i : Fin (m + 2)) :
    ((initialLayer m gates).map (LevelGate.eval x)).getD i false = inputValues x i := by
  rw [getD_map_eval]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : (j : ℕ) < (inputCopies m).length := by simp [length_inputCopies]
    rw [initialLayer, Fin.val_castAdd, List.getD_append _ _ _ _ hj, getD_inputCopies j.isLt]
    simp [LevelGate.eval, inputValues]
  · rw [initialLayer, Fin.val_natAdd,
      List.getD_append_right _ _ _ _ (by simp [length_inputCopies]), length_inputCopies,
      Nat.add_sub_cancel_left]
    fin_cases j <;> simp [inputValues, LevelGate.eval]

private theorem eval_roundLayer_input {n : ℕ} {gates : List NandCode} {ys : List Bool}
    (i : Fin n) :
    ((roundLayer n gates).map (LevelGate.eval ys)).getD i false = ys.getD i false := by
  rw [getD_map_eval]
  rw [getD_roundLayer_input i.isLt]
  rfl

private theorem eval_roundLayer_gate {n g : ℕ} (p : Program nandSignature n g)
    (ys : List Bool) (j : Fin g) :
    ((roundLayer n p.code).map (LevelGate.eval ys)).getD (n + j) false =
      !(ys.getD ((p.lines j).wires 0).toNat false &&
        ys.getD ((p.lines j).wires 1).toNat false) := by
  rw [getD_map_eval]
  rw [getD_roundLayer_gate, roundGate_code]
  rfl

private def roundValues (m : ℕ) (gates : List NandCode) (x : List Bool) : ℕ → List Bool
  | 0 => (initialLayer m gates).map (LevelGate.eval x)
  | r + 1 => (roundLayer (m + 2) gates).map (LevelGate.eval (roundValues m gates x r))

private theorem getD_roundValues_eq_trace {m g : ℕ}
    (p : Program nandSignature (m + 2) g) (x : List Bool) (r : ℕ)
    (w : Wire (m + 2) g) (hw : p.wireDepths w ≤ r) :
    (roundValues m p.code x r).getD w.toNat false =
      p.trace nandInterpretation (inputValues x) w := by
  induction r generalizing w with
  | zero =>
    cases w with
    | input i => exact getD_initialLayer_input i
    | gate j => exact (Nat.not_lt_of_ge hw (gate_wire_depth_pos p j)).elim
  | succ r ih =>
    cases w with
    | input i => rw [Wire.toNat_input, roundValues, eval_roundLayer_input]; exact ih (.input i) (Nat.zero_le r)
    | gate j =>
      rw [Wire.toNat_gate, roundValues, eval_roundLayer_gate, trace_gate_eq]
      rw [ih _ (line_depth_le_of_wire_depth_le p j hw 0),
        ih _ (line_depth_le_of_wire_depth_le p j hw 1)]

private theorem levelize_layers {m D : ℕ} (C : NandCircuit m 1) :
    (levelize (D, ⟨m + 2, C⟩)).layers =
      initialLayer m C.program.code ::
        (List.replicate (D - 2) (roundLayer (m + 2) C.program.code) ++
          [[(roundLayer (m + 2) C.program.code).getD (C.outputs 0).toNat (.const false)]]) := by
  simp [levelize, levelizeCode, Circuit.code]

private theorem levelize_levels {m D : ℕ} (C : NandCircuit m 1) (hD : 2 ≤ D) :
    (levelize (D, ⟨m + 2, C⟩)).levels = D := by
  rw [LeveledCircuit.levels, levelize_layers]
  simp
  omega

private theorem getD_levelize_layers_round {m D r : ℕ} (C : NandCircuit m 1)
    (hr : r < D - 2) :
    (levelize (D, ⟨m + 2, C⟩)).layers.getD (r + 1) [] =
      roundLayer (m + 2) C.program.code := by
  rw [levelize_layers, List.getD_cons_succ, List.getD_append _ _ _ _ (by simpa using hr)]
  simpa only [Nat.sub_zero] using
    (List.getD_replicate (roundLayer (m + 2) C.program.code) hr (y := ([] : List LevelGate)))

private theorem getD_levelize_layers_last {m D : ℕ} (C : NandCircuit m 1) :
    (levelize (D, ⟨m + 2, C⟩)).layers.getD (D - 2 + 1) [] =
      [(roundLayer (m + 2) C.program.code).getD (C.outputs 0).toNat (.const false)] := by
  rw [levelize_layers, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem valuesAt_levelize_round {m D r : ℕ} (C : NandCircuit m 1)
    (x : List Bool) (hr : r ≤ D - 2) :
    (levelize (D, ⟨m + 2, C⟩)).valuesAt x (r + 1) = roundValues m C.program.code x r := by
  induction r with
  | zero => simp [LeveledCircuit.valuesAt, levelize_layers, roundValues]
  | succ r ih =>
    rw [LeveledCircuit.valuesAt, getD_levelize_layers_round C (by omega), ih (by omega)]
    rfl

private theorem levelize_width_intermediate {m D r : ℕ} (C : NandCircuit m 1)
    (hr : r ≤ D - 2) :
    (levelize (D, ⟨m + 2, C⟩)).width (r + 1) = m + 2 + C.size := by
  cases r with
  | zero =>
    rw [LeveledCircuit.width, levelize_layers, List.getD_cons_zero, length_initialLayer,
      Program.length_code]
  | succ r =>
    rw [LeveledCircuit.width, getD_levelize_layers_round C (by omega : r < D - 2),
      length_roundLayer, Program.length_code]

/-- The levelling construction satisfies the promised depth, size and semantics. -/
theorem levelize_spec {m D : ℕ} (C : NandCircuit m 1) (hD : 2 ≤ D)
    (hdepth : C.depth ≤ D - 1) :
    (levelize (D, ⟨m + 2, C⟩)).levels = D ∧ (levelize (D, ⟨m + 2, C⟩)).inputs = m ∧
      (levelize (D, ⟨m + 2, C⟩)).size ≤ (C.size + m + 2) * D ∧
      (levelize (D, ⟨m + 2, C⟩)).Computes fun x => C.eval (fun i => x.getD i false) 0 := by
  have hlevels := levelize_levels C hD
  have hinputs : (levelize (D, ⟨m + 2, C⟩)).inputs = m := by
    simp [levelize, levelizeCode]
  have hdecomp : D = D - 2 + 1 + 1 := by omega
  refine ⟨hlevels, hinputs, ?_, ?_, ?_, ?_⟩
  · rw [LeveledCircuit.size, levelize_layers]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, List.length_cons, List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add,
      Nat.add_zero, length_initialLayer, length_roundLayer, nsmul_eq_mul]
    rw [show C.program.code.length = C.size from Program.length_code _]
    change m + 2 + C.size + ((D - 2) * (m + 2 + C.size) + 1) ≤ (C.size + m + 2) * D
    have hn : C.size + m + 2 = m + 2 + C.size := by omega
    rw [hn, Nat.mul_comm (m + 2 + C.size), show D * (m + 2 + C.size) =
      (D - 2 + 1 + 1) * (m + 2 + C.size) from congrArg (· * (m + 2 + C.size)) hdecomp]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · intro h hh gate hg i hi
    rw [hlevels] at hh
    cases h with
    | zero =>
      rw [LeveledCircuit.width, hinputs]
      apply initialLayer_read (gates := C.program.code) _ hi
      simpa [levelize_layers] using hg
    | succ r =>
      have hr : r ≤ D - 2 := by omega
      rw [levelize_width_intermediate C hr]
      apply roundLayer_read C.program _ hi
      by_cases hlt : r < D - 2
      · exact getD_levelize_layers_round C hlt ▸ hg
      · have he : r = D - 2 := by omega
        rw [he, getD_levelize_layers_last C, List.mem_singleton] at hg
        rw [hg]
        rw [List.getD_eq_getElem _ _ (by rw [length_roundLayer, Program.length_code]; exact Wire.toNat_lt _)]
        exact List.getElem_mem _
  · rw [hlevels]
    refine (congrArg (levelize (D, ⟨m + 2, C⟩)).width hdecomp).trans ?_
    rw [LeveledCircuit.width, getD_levelize_layers_last C]
    rfl
  · intro x _
    rw [hlevels]
    refine (congrArg ((levelize (D, ⟨m + 2, C⟩)).valuesAt x) hdecomp).trans ?_
    rw [LeveledCircuit.valuesAt, getD_levelize_layers_last C, valuesAt_levelize_round C x le_rfl]
    change [LevelGate.eval (roundValues m C.program.code x (D - 2))
        ((roundLayer (m + 2) C.program.code).getD (C.outputs 0).toNat (.const false))] =
      [C.program.trace nandInterpretation (inputValues x) (C.outputs 0)]
    have hw : C.program.wireDepths (C.outputs 0) ≤ D - 2 + 1 := by
      exact (C.program.wireDepths_le_depth _).trans (hdepth.trans (by omega))
    apply congrArg (fun b => [b])
    simpa only [roundValues, getD_map_eval] using
      getD_roundValues_eq_trace C.program x (D - 2 + 1) _ hw

end LevelledHE.Lib.Decoder

end
