module

public import LevelledHE.Defs.G.Reversible
public import LevelledHE.Sanity.P2.Primitives
public import LevelledHE.Sanity.P2.Transition

/-! The two-element translation action with distinct group and point encodings. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Action

open LevelledHE.G Cslib Cslib.Encoding Cslib.Probability
open LevelledHE.P2 (PaperGate QWord oneWire)
open Cslib.Quantum (Gate place place_apply)

abbrev two : GroupAction 2 := ⟨LevelledHE.Sanity.P2.Family.two, by decide⟩

/-- Point words and actor words have different tags and use the public field order. -/
theorem canonical_words :
    two.order = 2 ∧ two.order.Prime ∧ two.groupEncoding 1 = ![true, false] ∧
    two.groupWord 1 = [true, false] ∧ two.pointWord 1 = [true, true] ∧
    two.pp = encProd encNat (encProd encNat (encProd encBits encBits))
      (2, 2, [false, true], [true, false, true]) := by decide

/-- The semantic inverse checks canonical points, not arbitrary words of the right width. -/
theorem semantic_inverse : two.pointOfWord [true, true] = some 1 ∧
    two.pointOfWord [true, false] = none :=
  ⟨LevelledHE.Sanity.P2.Family.two_decode_point, LevelledHE.Sanity.P2.Family.two_reject_group_word⟩

/-- Two-bit actors have four attempts. The least excluded word is the order itself. -/
theorem sampler_edge : two.groupSampler.cap = 4 ∧
    two.groupSampler.good 1 ∧ ¬ two.groupSampler.good 2 := by
  change 4 = 4 ∧ 1 < 2 ∧ ¬ 2 < 2
  decide

/-- In the zero-attempt helper experiment exhaustion returns actor zero. -/
theorem actor_exhaustion : ProbComp.eval (drawActor 0 1) = PMF.pure 0 := by
  simp [drawActor, cappedActorSampler, CappedSampler.run]

/-- The typed draw keeps the actor returned by the same capped raw sampler. -/
theorem typed_actor_draw : ProbComp.eval two.drawGroup =
    (ProbComp.eval (drawActor 2 2)).map (fun n : ℕ => (n : ZMod 2)) := by
  rw [GroupAction.drawGroup, ProbComp.eval_map]

/-- The empty monomial is true. A missing factor makes a nonempty monomial false. -/
theorem digits_and_shift : monomialBit 0 (∅ : Finset (Fin 3)) = true ∧
    monomialBit 5 ({0, 2} : Finset (Fin 3)) = true ∧
    monomialBit 4 ({0, 2} : Finset (Fin 3)) = false ∧
    two.HasShift 1 0 1 ∧ ¬ two.HasShift 0 0 1 := by
  unfold monomialBit GroupAction.HasShift
  decide

/-- In the three-element action, a unit shift distinguishes the ordered pair from its reversal. -/
theorem shift_orientation :
    let three : GroupAction 2 := ⟨LevelledHE.Sanity.P2.Transition.three, Nat.prime_three⟩
    three.HasShift 1 0 1 ∧ ¬ three.HasShift 1 1 0 := by
  unfold GroupAction.HasShift
  decide

/-- The canonical basis includes an arbitrary target. A raw point with a zero tag is invalid. -/
theorem basis_support : ![true, false, false, true, true, false] ∈ two.coherentBasis ∧
    ![true, false, true, false, false, true] ∉ two.coherentBasis := by
  refine ⟨LevelledHE.Sanity.P2.Primitives.coherent_word_supported, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h.2
  have hh := congrFun hx 1
  change true = false at hh
  cases hh

/-- A nonzero target is XORed with the answer. For this matrix column, the output target
is `[false, true]` after acting by one on point zero. -/
theorem gate_xor_entry :
    two.coherentGate.val ![true, false, false, true, false, true]
      ![true, false, false, true, true, false] = 1 :=
  LevelledHE.Sanity.P2.Primitives.coherent_gate_entry

/-- Simultaneous translation at the two-element action. The low target bit receives the
sum of the two inputs, and the high target bit receives the canonical point tag. -/
def tapeCircuit : ReversibleCircuit :=
  ⟨0, [.cnot 0 4, .cnot 2 4, .flip 5]⟩

/-- This variant gives the right target, but dirties one new work wire. -/
def dirtyTapeCircuit : ReversibleCircuit :=
  ⟨1, tapeCircuit.gates ++ [.flip 6]⟩

/-- The gate-level inputs use distinct in-range wires. A repeated control is rejected. -/
theorem gate_shape : (ReversibleGate.flip 1).WellFormed 2 ∧
    (ReversibleGate.toffoli 0 1 2).WellFormed 3 ∧
    ¬ (ReversibleGate.cnot 1 1).WellFormed 2 ∧
    ¬ (ReversibleGate.toffoli 0 0 2).WellFormed 3 ∧
    tapeCircuit.WellFormed 6 := by decide

/-- Toffoli toggles iff both controls are set. An incorrect OR-controlled gate fails. -/
theorem basis_toffoli :
    (ReversibleGate.toffoli 0 1 2).apply ![true, true, true] = ![true, true, false] ∧
    (ReversibleGate.toffoli 0 1 2).apply ![true, false, true] = ![true, false, true] := by decide

/-- A reversible tape must work on all targets and restore even work wires that are discarded. -/
theorem tape_quality : tapeCircuit.GoodFor two ∧ ¬ dirtyTapeCircuit.GoodFor two := by
  constructor
  · unfold ReversibleCircuit.GoodFor
    decide +kernel
  · intro h
    have dirty := congrFun (h 0 0 (fun _ => false)) ⟨6, by decide⟩
    change true = false at dirty
    cases dirty

/-- Classical tape replay reads the target and ignores the other registers. -/
theorem classical_target :
    tapeCircuit.readTarget 2 2 [true, false] [true, true] = [false, true] ∧
    tapeCircuit.readTarget 2 2 [true, false] [false, true] = [true, true] := by decide

/-- Encodings retain gate tags and order, and charge all declared work wires. -/
theorem circuit_encoding : ReversibleCircuit.enc tapeCircuit =
    encProd Turing.MultiTapeTM.encUnary (encList ReversibleGate.enc)
      (0, [.cnot 0 4, .cnot 2 4, .flip 5]) ∧
    ReversibleCircuit.enc dirtyTapeCircuit ≠ ReversibleCircuit.enc tapeCircuit := by
  decide

/-- The NOT sequence uses four T gates, and the expanded Toffoli has the three inverse-T
blocks required by its decomposition. -/
theorem expanded_gates : (ReversibleGate.flip 1).expand =
    [.h 1, .t 1, .t 1, .t 1, .t 1, .h 1] ∧
    (ReversibleGate.toffoli 0 1 2).expand.length = 33 := by decide

private noncomputable def hadamardScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
private noncomputable def tPhase : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

private theorem placed_one_apply {n : ℕ} (q : Fin n) (U : Gate 1) (y x : QWord n) :
    (place (oneWire q) U).val y x =
      if ∀ j, j ≠ q → y j = x j then U.val (fun _ => y q) (fun _ => x q) else 0 := by
  rw [place_apply]
  change (if ∀ j, (¬∃ _ : Fin 1, q = j) → y j = x j then
    U.val (fun _ => y q) (fun _ => x q) else 0) = _
  simp only [exists_const, ne_comm]

private theorem hadamard_mul_apply {n t : ℕ} (ht : (PaperGate.h t).WellFormed n)
    (M : Matrix (QWord n) (QWord n) ℂ) (y x : QWord n) :
    (((PaperGate.h t).matrix ht).val * M) y x =
      hadamardScale * (M (Function.update y ⟨t, ht⟩ false) x +
        (if y ⟨t, ht⟩ then -1 else 1) * M (Function.update y ⟨t, ht⟩ true) x) := by
  let q : Fin n := ⟨t, ht⟩
  let S : Finset (QWord n) := {Function.update y q false, Function.update y q true}
  simp only [PaperGate.matrix, Matrix.mul_apply, placed_one_apply, Gate.hadamard_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hne : Function.update y q false ≠ Function.update y q true := fun h => by
      simpa using congrFun h q
    have hsame (b : Bool) : ∀ j, j ≠ q → y j = Function.update y q b j := by
      intro j hj
      simp [Function.update_of_ne hj]
    rw [Finset.sum_pair hne, ite_eq_left (hsame false), ite_eq_left (hsame true)]
    simp only [q, Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, one_mul, hadamardScale]
    ring
  · intro z _ hz
    have hbad : ¬ ∀ j, j ≠ q → y j = z j := fun hsame => hz <| by
      have heq : z = Function.update y q (z q) := by
        funext j
        by_cases hj : j = q
        · simp [hj]
        · simp [Function.update_of_ne hj, (hsame j hj).symm]
      rw [heq]
      cases z q <;> simp [S]
    rw [ite_eq_right hbad, zero_mul]

private theorem phase_mul_apply {n t : ℕ} (ht : (PaperGate.t t).WellFormed n)
    (M : Matrix (QWord n) (QWord n) ℂ) (y x : QWord n) :
    (((PaperGate.t t).matrix ht).val * M) y x =
      (if y ⟨t, ht⟩ then tPhase else 1) * M y x := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single y]
  · simp [PaperGate.matrix, placed_one_apply, Gate.phaseT_apply, tPhase]
  · intro z hz
    simp only [PaperGate.matrix, placed_one_apply, Gate.phaseT_apply]
    by_cases hsame : ∀ j : Fin n, j ≠ ⟨t, ht⟩ → y j = z j
    · have hdiff : y ⟨t, ht⟩ ≠ z ⟨t, ht⟩ := fun heq => hz <| by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · exact (hj ▸ heq).symm
        · exact (hsame j hj).symm
      rw [ite_eq_left hsame, ite_eq_right hdiff, zero_mul]
    · rw [ite_eq_right hsame, zero_mul]

private theorem cnot_mul_apply {n s t : ℕ} (h : (PaperGate.cnot s t).WellFormed n)
    (M : Matrix (QWord n) (QWord n) ℂ) (y x : QWord n) :
    (((PaperGate.cnot s t).matrix h).val * M) y x =
      M (Function.update y ⟨t, h.2.1⟩ (y ⟨t, h.2.1⟩ ^^ y ⟨s, h.1⟩)) x := by
  let c : Fin n := ⟨s, h.1⟩
  let q : Fin n := ⟨t, h.2.1⟩
  have hcq : c ≠ q := fun heq => h.2.2 (congrArg Fin.val heq)
  let z' : QWord n := Function.update y q (y q ^^ y c)
  have entry (z : QWord n) :
      ((PaperGate.cnot s t).matrix h).val y z = if z = z' then 1 else 0 := by
    rcases h with ⟨hs, ht, hne⟩
    simp only [PaperGate.matrix, place_apply, Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply,
      Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply,
      Function.Embedding.coeFn_mk, Fin.exists_fin_two, Fin.forall_fin_two, funext_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), not_or,
      ← ite_and]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hout, hcontrol, htarget⟩ j
      by_cases hj : j = q
      · subst j
        change z q = Function.update y q (y q ^^ y c) q
        rw [Function.update_self]
        change y q = (z q ^^ z c) at htarget
        change y c = z c at hcontrol
        rw [htarget, hcontrol]
        simp
      · rw [show z' j = y j by exact Function.update_of_ne hj _ _]
        by_cases hjc : j = c
        · subst j
          exact hcontrol.symm
        · exact (hout j ⟨Ne.symm hjc, Ne.symm hj⟩).symm
    · intro hz
      have hz' : z = z' := funext hz
      rw [hz']
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        exact (Function.update_of_ne (Ne.symm hj.2) _ _).symm
      · exact (Function.update_of_ne hcq _ _).symm
      · change y q = (z' q ^^ z' c)
        simp [z', Function.update_of_ne hcq]
  simp only [Matrix.mul_apply, entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, z']
  rfl


private theorem tPhase_four : tPhase ^ 4 = -1 := by
  rw [tPhase, ← Complex.exp_natCast_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The phase reduces modulo eight. The lower bound lets the simplifier stop at a residue. -/
private theorem tPhase_reduce (k : ℕ) (_ : 8 ≤ k) : tPhase ^ k = tPhase ^ (k % 8) := by
  have h8 : tPhase ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, tPhase_four]
    norm_num
  conv_lhs => rw [← Nat.mod_add_div k 8, pow_add, pow_mul, h8, one_pow, mul_one]

private theorem hadamardScale_sq : hadamardScale ^ 2 = 1 / 2 := by
  rw [hadamardScale, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem word3 (x : QWord 3) : ∃ x₀ x₁ x₂ : Bool, ![x₀, x₁, x₂] = x := by
  refine ⟨x 0, x 1, x 2, funext ?_⟩
  intro i
  fin_cases i <;> rfl

/-- The three-wire expansion equals the exact Toffoli permutation matrix. -/
theorem toffoli_permutation :
    (⟨0, [.toffoli 0 1 2]⟩ : ReversibleCircuit).unitary (n := 3) (by decide) = Gate.toffoli := by
  apply Subtype.ext
  apply Matrix.ext
  intro y x
  simp only [ReversibleCircuit.unitary, ReversibleCircuit.paperGates, ReversibleGate.expand,
    List.attach_cons, List.attach_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    List.append_nil, List.foldl_cons, List.foldl_nil, Submonoid.coe_mul, Submonoid.coe_one,
    hadamard_mul_apply, phase_mul_apply, cnot_mul_apply, Gate.toffoli, Gate.ofInvolutive,
    Gate.ofPerm_apply, Function.Involutive.toPerm, Equiv.coe_fn_mk]
  obtain ⟨a, b, c, rfl⟩ := word3 y
  obtain ⟨d, e, f, rfl⟩ := word3 x
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [Function.update_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_succ, -mul_eq_zero] <;>
    ring_nf <;>
    simp (disch := decide) only [tPhase_reduce, Nat.reduceMod, pow_zero, tPhase_four,
      hadamardScale_sq] <;>
    norm_num

theorem tape_formed : tapeCircuit.WellFormed 6 := gate_shape.2.2.2.2

/-- The quantum implementation uses the same expanded sequence, retaining all data wires. -/
theorem quantum_tape_layout :
    (tapeCircuit.paperGates tape_formed).length = 8 ∧
    (tapeCircuit.quantumCircuit tape_formed).steps.length = 8 ∧
    (tapeCircuit.implementation tape_formed).ancillas = 0 ∧
    (tapeCircuit.implementation tape_formed).kept 5 = 5 := by decide

/-- An empty reversible sequence is the identity unitary. -/
theorem empty_unitary : (ReversibleCircuit.mk 0 []).unitary
    (n := 1) (by simp [ReversibleCircuit.WellFormed]) = 1 := rfl

end LevelledHE.Sanity.G.Action
