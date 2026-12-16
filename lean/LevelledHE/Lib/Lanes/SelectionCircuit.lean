module

public import LevelledHE.Lib.Lanes.Selection
public import LevelledHE.Lib.Lanes.KeyEncryption
public import LevelledHE.Statements.lem_dec_circuit
import CslibFrontier.Foundations.Data.List.GetD

/-! A lane circuit computes the requested node value when its operands have successful selections. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits

/-- The bit word of the boundary modulus's decryption exponent. -/
def exponentWord (t N : ℕ) : List Bool :=
  writeBits (4 * t) (decExpOne N)

theorem exponentWord_length (t N : ℕ) : (exponentWord t N).length = 4 * t :=
  Sanity.Levelled.length_writeBits _ _

theorem exponentWord_getD (t N : ℕ) (i : ℕ) (hi : i < 4 * t) :
    (exponentWord t N).getD i false = (decExpOne N).testBit i := by
  rw [List.getD_eq_getElem _ _ (by rwa [exponentWord_length])]
  simp only [exponentWord, writeBits, List.getElem_ofFn]

/-- The squaring list passed to the decryption circuit for a selected ciphertext. -/
def decoderList (t N c : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (4 * t) => squarings N (c : ZMod (N ^ 2)) i

private theorem isDecList_of_decoderList {t N : ℕ} (hN : IsModulus t N) (c : ℕ) :
    IsDecList t N (decoderList t N c) := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ (modulus_pos hN).ne'⟩
  refine ⟨List.length_ofFn, fun ci hci => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hci
  exact ZMod.val_lt _

/-- The generated lane circuit for a fixed set of selections. -/
def selectedCircuit (S : LevelledSetup) (t N : ℕ) (ty : NodeType) (sel : List (List ℕ)) :
    LeveledCircuit :=
  let lists := sel.flatten.map (decoderList t N)
  match ty with
  | .nand => S.nandGen (t, N, lists)
  | .ident => S.identGen (t, N, lists)

private theorem majority_33_eq_majorityBit (f : Fin 33 → Bool) :
    majority 33 f = majorityBit (List.ofFn f) := by
  apply Bool.eq_iff_iff.mpr
  rw [majority_eq_true_iff, majorityBit, decide_eq_true_eq, List.length_ofFn, List.count_ofFn]
  unfold BitString.weight
  omega

private theorem majority_selection (decCircuit : Statements.lem_dec_circuit)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (b : Bool) (ys : List ℕ)
    (hg : SelectionGood N b ys) :
    majority 33 (fun i : Fin 33 => dec t N (decoderList t N (ys.getD i 0))
      (fun j => (exponentWord t N).getD j false)) = b := by
  let vote := fun c => dec t N (decoderList t N c) (fun j => (exponentWord t N).getD j false)
  have hmap : (List.ofFn fun i : Fin 33 => vote (ys.getD i 0)) = ys.map vote := by
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hg.1])
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hg.1 ▸ hi)]
  rw [majority_33_eq_majorityBit]
  change majorityBit (List.ofFn fun i : Fin 33 => vote (ys.getD i 0)) = b
  rw [hmap]
  apply majorityBit_eq_of_filter ys vote (certifiedVote N b) b
  · intro c hc
    obtain ⟨hunit, hbit⟩ := (certifiedVote_spec N b c).mp hc
    have hx : (fun j : Fin (4 * t) => (exponentWord t N).getD j false) =
        fun j : Fin (4 * t) => (decExpOne N).testBit j := funext fun j => exponentWord_getD t N j j.isLt
    exact (congrArg (dec t N (decoderList t N c)) hx).trans
      ((decCircuit.1 t N ht hN c hunit).trans hbit)
  · have hlen := hg.1
    have hcount := hg.2
    omega

private theorem identFn_of_selection (decCircuit : Statements.lem_dec_circuit)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (b : Bool) (ys : List ℕ)
    (hg : SelectionGood N b ys) :
    laneIdentFn t N (ys.map (decoderList t N)) (exponentWord t N) = b := by
  unfold laneIdentFn
  have he (i : Fin 33) :
      (ys.map (decoderList t N)).getD i [] = decoderList t N (ys.getD i 0) :=
    List.getD_map_of_lt _ _ _ _ (by rw [hg.1]; exact i.isLt)
  simp only [he]
  exact majority_selection decCircuit ht hN b ys hg

private theorem nandFn_of_selections (decCircuit : Statements.lem_dec_circuit)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (a b : Bool) (ys zs : List ℕ)
    (hy : SelectionGood N a ys) (hz : SelectionGood N b zs) :
    laneNandFn t N ((ys ++ zs).map (decoderList t N)) (exponentWord t N) = !(a && b) := by
  unfold laneNandFn
  rw [List.map_append]
  have he (i : Fin 33) :
      ((ys.map (decoderList t N)) ++ zs.map (decoderList t N)).getD i [] =
        decoderList t N (ys.getD i 0) := by
    have hi : (i : ℕ) < ys.length := hy.1.symm ▸ i.isLt
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_map] using hi)]
    exact List.getD_map_of_lt _ _ _ _ hi
  have hf (i : Fin 33) :
      ((ys.map (decoderList t N)) ++ zs.map (decoderList t N)).getD (33 + (i : ℕ)) [] =
        decoderList t N (zs.getD i 0) := by
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hy.1]; omega),
      List.length_map, hy.1, Nat.add_sub_cancel_left]
    exact List.getD_map_of_lt _ _ _ _ (by rw [hz.1]; exact i.isLt)
  simp only [he, hf, majority_selection decCircuit ht hN a ys hy, majority_selection decCircuit ht hN b zs hz]

private theorem selectedCircuit_result_of_computes
    {t N : ℕ} {b : Bool} {C : LeveledCircuit} {f : List Bool → Bool}
    (hs : C.levels = paramΓ t ∧ C.inputs = 4 * t ∧ C.size ≤ paramH t ∧ C.Computes f)
    (hv : f (exponentWord t N) = b) :
    C.WellFormed ∧ C.levels = paramΓ t ∧ C.inputs = 4 * t ∧ C.width (paramΓ t) = 1 ∧
      C.size ≤ paramH t ∧ (C.valuesAt (exponentWord t N) (paramΓ t)).getD 0 false = b := by
  obtain ⟨hd, hi, hs, hw, hwidth, hcomp⟩ := hs
  refine ⟨hw, hd, hi, hd ▸ hwidth, hs, ?_⟩
  rw [← hd, hcomp _ ((exponentWord_length t N).trans hi.symm), hv]
  rfl

private theorem selectedCircuit_ident (decCircuit : Statements.lem_dec_circuit)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) {α : Type} (b : α → Bool) (w : α)
    (sel : List (List ℕ)) (hg : OperandSelectionsGood N b [w] sel) :
    let C := selectedCircuit S t N .ident sel
    C.WellFormed ∧ C.levels = paramΓ t ∧ C.inputs = 4 * t ∧ C.width (paramΓ t) = 1 ∧
      C.size ≤ paramH t ∧ (C.valuesAt (exponentWord t N) (paramΓ t)).getD 0 false = b w := by
  obtain ⟨ys, rfl⟩ := List.length_eq_one_iff.mp hg.1
  have hy : SelectionGood N (b w) ys := hg.2 0
  let cs := ys.map (decoderList t N)
  have hsp := hgen.ident_spec t N ht hN cs (by simp only [cs, List.length_map, hy.1])
    (fun c hc => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      exact isDecList_of_decoderList hN z)
  simpa only [selectedCircuit, List.flatten_cons, List.flatten_nil, List.append_nil] using
    selectedCircuit_result_of_computes hsp (identFn_of_selection decCircuit ht hN (b w) ys hy)

private theorem selectedCircuit_nand (decCircuit : Statements.lem_dec_circuit)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) {α : Type} (b : α → Bool) (u v : α)
    (sel : List (List ℕ)) (hg : OperandSelectionsGood N b [u, v] sel) :
    let C := selectedCircuit S t N .nand sel
    C.WellFormed ∧ C.levels = paramΓ t ∧ C.inputs = 4 * t ∧ C.width (paramΓ t) = 1 ∧ C.size ≤ paramH t ∧
      (C.valuesAt (exponentWord t N) (paramΓ t)).getD 0 false = !(b u && b v) := by
  obtain ⟨ys, zs, rfl⟩ := List.length_eq_two.mp hg.1
  have hy : SelectionGood N (b u) ys := hg.2 0
  have hz : SelectionGood N (b v) zs := hg.2 1
  let cs := (ys ++ zs).map (decoderList t N)
  have hsp := hgen.nand_spec t N ht hN cs (by simp only [cs, List.length_map, List.length_append, hy.1, hz.1])
    (fun c hc => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
      exact isDecList_of_decoderList hN z)
  simpa only [selectedCircuit, List.flatten_cons, List.flatten_nil, List.append_nil] using
    selectedCircuit_result_of_computes hsp (nandFn_of_selections decCircuit ht hN (b u) (b v) ys zs hy hz)

/-- If each operand has enough certified selections, the generated circuit has the required
dimensions and computes the node's intended value on the boundary exponent bits. -/
theorem selectedCircuit_spec (decCircuit : Statements.lem_dec_circuit)
    (S : LevelledSetup) (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ)
    (ht : S.Tests lam) {N : ℕ} (hN : IsModulus (S.prm lam).t N)
    {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (μ : Fin ℓ → Bool) (k : ℕ) (w : Wire ℓ C.size)
    (sel : List (List ℕ)) (hg : OperandSelectionsGood N (wireValue C μ) (operandWires C w (k + 1)) sel) :
    let P := S.prm lam
    let circuit := selectedCircuit S P.t N (nodeType C w (k + 1)) sel
    circuit.WellFormed ∧ circuit.levels = P.Gamma ∧ circuit.inputs = 4 * P.t ∧ circuit.width P.Gamma = 1 ∧
      circuit.size ≤ P.H ∧ (circuit.valuesAt (exponentWord P.t N) P.Gamma).getD 0 false = wireValue C μ w := by
  let t := (S.prm lam).t
  have ht' : 64 ≤ t := ht.t_ge
  cases w with
  | input i =>
    have hg' : OperandSelectionsGood N (wireValue C μ) [.input i] sel := hg
    exact selectedCircuit_ident decCircuit S hgen ht' hN (wireValue C μ) (.input i) sel hg'
  | gate g =>
    by_cases h : layerOf C (.gate g) = k + 1
    · simp only [operandWires, h, ite_true] at hg
      simp only [nodeType, h, ite_true, wireValue_gate]
      exact selectedCircuit_nand decCircuit S hgen ht' hN (wireValue C μ)
        ((C.program.lines g).wires 0) ((C.program.lines g).wires 1) sel hg
    · simp only [operandWires, h, ite_false] at hg
      simp only [nodeType, h, ite_false]
      exact selectedCircuit_ident decCircuit S hgen ht' hN (wireValue C μ) (.gate g) sel hg

end LevelledHE.Lib.Lanes

end
