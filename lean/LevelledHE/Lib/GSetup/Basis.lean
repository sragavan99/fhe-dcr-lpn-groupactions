module

public import LevelledHE.Defs.G.Family
public import LevelledHE.Sanity.G.Action
public import LevelledHE.Lib.GInfra.Density

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G P2 Cslib.Quantum Matrix

private def twoWires {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro i j h'
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

private def threeWires {n : ℕ} (a b c : Fin n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n :=
  ⟨![a, b, c], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

private theorem oneWire_trans {m n : ℕ} (a : Fin m) (e : Fin m ↪ Fin n) :
    (oneWire a).trans e = oneWire (e a) := rfl

private theorem twoWires_trans {m n : ℕ} (a b : Fin m) (h : a ≠ b) (e : Fin m ↪ Fin n) :
    (twoWires a b h).trans e = twoWires (e a) (e b) (e.injective.ne h) := by
  ext i
  fin_cases i <;> rfl

abbrev BoundedPaperGate (n : ℕ) := {g : PaperGate // g.WellFormed n}

private def remapPaperGate {m n : ℕ} (e : Fin m ↪ Fin n) :
    BoundedPaperGate m → BoundedPaperGate n
  | ⟨.h i, hi⟩ => ⟨.h (e ⟨i, hi⟩).val, (e ⟨i, hi⟩).isLt⟩
  | ⟨.t i, hi⟩ => ⟨.t (e ⟨i, hi⟩).val, (e ⟨i, hi⟩).isLt⟩
  | ⟨.cnot i j, ⟨hi, hj, hne⟩⟩ =>
    let a := e ⟨i, hi⟩
    let b := e ⟨j, hj⟩
    ⟨.cnot a.val b.val, a.isLt, b.isLt, fun h => hne <|
      congrArg Fin.val (e.injective (Fin.ext h))⟩

private theorem matrix_remapPaperGate {m n : ℕ} (e : Fin m ↪ Fin n) (g : BoundedPaperGate m) :
    (remapPaperGate e g).val.matrix (remapPaperGate e g).property = place e (g.val.matrix g.property) := by
  rcases g with ⟨g, h⟩
  cases g with
  | h i =>
    change place (oneWire (e ⟨i, h⟩)) Gate.hadamard =
      place e (place (oneWire ⟨i, h⟩) Gate.hadamard)
    rw [GInfra.place_trans, oneWire_trans]
  | t i =>
    change place (oneWire (e ⟨i, h⟩)) Gate.phaseT =
      place e (place (oneWire ⟨i, h⟩) Gate.phaseT)
    rw [GInfra.place_trans, oneWire_trans]
  | cnot i j =>
    rcases h with ⟨hi, hj, hne⟩
    let a : Fin m := ⟨i, hi⟩
    let b : Fin m := ⟨j, hj⟩
    have h : a ≠ b := fun h' => hne (congrArg Fin.val h')
    change place (twoWires (e a) (e b) (e.injective.ne h)) Gate.cnot =
      place e (place (twoWires a b h) Gate.cnot)
    rw [GInfra.place_trans, twoWires_trans]

/-- The matrix of a chronological list of gates whose wires are in bounds. -/
noncomputable def paperUnitary {n : ℕ} (gates : List (BoundedPaperGate n)) : Gate n :=
  gates.foldl (fun U g => g.val.matrix g.property * U) 1

private theorem paperUnitary_remap {m n : ℕ} (e : Fin m ↪ Fin n) (L : List (BoundedPaperGate m)) :
    paperUnitary (L.map (remapPaperGate e)) = place e (paperUnitary L) := by
  unfold paperUnitary
  rw [List.foldl_map, ← map_one (place e), List.foldl_hom]
  intro U g
  rw [map_mul, matrix_remapPaperGate]

/-- The well-formed elementary gates in the expansion of one reversible command. -/
def expandedGate {n : ℕ} (g : ReversibleGate) (h : g.WellFormed n) : List (BoundedPaperGate n) :=
  g.expand.attach.map fun a => ⟨a.val, g.expand_wellFormed h a.property⟩

private theorem paperGates_single (n : ℕ) (g : ReversibleGate) (h : g.WellFormed n) :
    (ReversibleCircuit.mk 0 [g]).paperGates (n := n)
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact h) = expandedGate g h := by
  simp [ReversibleCircuit.paperGates, expandedGate]

private theorem phaseT_four : Gate.phaseT ^ 4 = Gate.pauliZ := by
  classical
  let ζ := Complex.exp (Complex.I * (Real.pi / 4))
  have hζ : ζ ^ 4 = -1 := by
    rw [show ζ = Complex.exp (Complex.I * (Real.pi / 4)) from rfl, ← Complex.exp_natCast_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  have phase_diagonal :
      (Gate.phaseT : Matrix (QWord 1) (QWord 1) ℂ) = Matrix.diagonal (fun x =>
        if x 0 then ζ else 1) := by
    ext a b
    have hab : (a = b) ↔ a 0 = b 0 := ⟨fun h => congrFun h 0, fun h => funext fun i => by
      rw [Fin.eq_zero i, h]⟩
    rw [Gate.phaseT_apply, Matrix.diagonal_apply]
    simp only [hab, ζ]
    split_ifs <;> simp_all
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, phase_diagonal, Matrix.diagonal_pow]
  ext a b
  have hab : (a = b) ↔ a 0 = b 0 := ⟨fun h => congrFun h 0, fun h => funext fun i => by
      rw [Fin.eq_zero i, h]⟩
  rw [Matrix.diagonal_apply, Gate.pauliZ_apply]
  simp only [hab]
  split_ifs <;> simp_all

private theorem hadamard_phaseT_four :
    Gate.hadamard * Gate.phaseT ^ 4 * Gate.hadamard = Gate.not := by
  have h : Gate.hadamard * Gate.not * Gate.hadamard = Gate.pauliZ :=
    Subtype.ext (by
      have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hext {x y : QWord 1} : x = y ↔ x 0 = y 0 :=
        ⟨fun h => h ▸ rfl, fun h => funext fun i => by rwa [Fin.eq_zero i]⟩
      have hsum (f : QWord 1 → ℂ) : ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
        rfl
      ext y x
      simp only [Submonoid.coe_mul, Matrix.mul_apply, hsum, Gate.hadamard_apply,
        Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.toPerm,
        Equiv.coe_fn_mk, hext, Gate.pauliZ_apply]
      cases y 0 <;> cases x 0 <;> norm_num [h2])
  rw [phaseT_four, ← h]
  calc
    Gate.hadamard * (Gate.hadamard * Gate.not * Gate.hadamard) * Gate.hadamard =
        (Gate.hadamard * Gate.hadamard) * Gate.not * (Gate.hadamard * Gate.hadamard) := by
          simp only [mul_assoc]
    _ = Gate.not := by simp [Gate.hadamard_mul_self]

private theorem flip_unitary {n i : ℕ} (h : (ReversibleGate.flip i).WellFormed n) :
    paperUnitary (expandedGate (.flip i) h) = place (oneWire ⟨i, h⟩) Gate.not := by
  change (place (oneWire ⟨i, h⟩) Gate.hadamard) *
    ((place (oneWire ⟨i, h⟩) Gate.phaseT) *
      ((place (oneWire ⟨i, h⟩) Gate.phaseT) *
        ((place (oneWire ⟨i, h⟩) Gate.phaseT) *
          ((place (oneWire ⟨i, h⟩) Gate.phaseT) *
            ((place (oneWire ⟨i, h⟩) Gate.hadamard) * 1))))) = _
  simp only [← map_one (place (oneWire ⟨i, h⟩)), ← map_mul]
  congr 1
  rw [← hadamard_phaseT_four]
  simp only [one_mul, mul_one, pow_zero, pow_succ, mul_assoc]

private theorem toffoli_unitary {n i j k : ℕ} (h : (ReversibleGate.toffoli i j k).WellFormed n) :
    paperUnitary (expandedGate (.toffoli i j k) h) =
      place (threeWires ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2.1⟩
        (fun e => h.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.2 (congrArg Fin.val e))) Gate.toffoli := by
  let e := threeWires (⟨i, h.1⟩ : Fin n) ⟨j, h.2.1⟩ ⟨k, h.2.2.1⟩
        (fun e => h.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.2 (congrArg Fin.val e))
  have h₃ : (ReversibleGate.toffoli 0 1 2).WellFormed 3 := by decide
  change paperUnitary (expandedGate (.toffoli i j k) h) = place e Gate.toffoli
  have hex : expandedGate (.toffoli i j k) h =
      (expandedGate (.toffoli 0 1 2) h₃).map (remapPaperGate e) := by rfl
  rw [hex, paperUnitary_remap]
  congr 1
  rw [← paperGates_single]
  exact LevelledHE.Sanity.G.Action.toffoli_permutation

private theorem ofPerm_place_mulVec {n m : ℕ} (e : Fin m ↪ Fin n)
    (σ : Equiv.Perm (QWord m)) {x y : QWord n}
    (h₁ : y ∘ e = σ (x ∘ e)) (h₂ : ∀ i, (¬∃ j, e j = i) → y i = x i) :
    (place e (Gate.ofPerm σ)).val.mulVec (ket x).ofLp = (ket y).ofLp := by
  have h : (splitEquiv e).symm (σ (x ∘ e), (splitEquiv e x).2) = y := by
    apply (splitEquiv e).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext h₁.symm (funext fun i => (h₂ i i.property).symm)
  have hk := PlacedGate.eval_ofPerm_ket σ e x
  rw [h] at hk
  exact congrArg WithLp.ofLp hk

/-- Each exact H, T and CNOT expansion applies the corresponding reversible gate on a ket. -/
theorem mulVec_expandedGate_ket {n : ℕ} (g : ReversibleGate) (h : g.WellFormed n) (x : QWord n) :
    (paperUnitary (expandedGate g h)).val.mulVec (ket x).ofLp = (ket (g.apply x)).ofLp := by
  cases g with
  | flip i =>
    rw [flip_unitary]
    unfold Gate.not Gate.ofInvolutive
    apply ofPerm_place_mulVec
    · funext j
      change (ReversibleGate.flip i).apply x ⟨i, h⟩ = !x ⟨i, h⟩
      simp [ReversibleGate.apply]
    · intro j hj
      have hne : j.val ≠ i := fun heq => hj ⟨0, Fin.ext heq.symm⟩
      simp [ReversibleGate.apply, hne]
  | cnot i j =>
    let a : Fin n := ⟨i, h.1⟩
    let b : Fin n := ⟨j, h.2.1⟩
    have hne : a ≠ b := fun heq => h.2.2 (congrArg Fin.val heq)
    have hm : paperUnitary (expandedGate (.cnot i j) h) = place (twoWires a b hne) Gate.cnot := by
      simp only [paperUnitary, expandedGate, ReversibleGate.expand, List.attach_cons, List.attach_nil,
        List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, mul_one]
      rfl
    rw [hm]
    unfold Gate.cnot Gate.ofInvolutive
    apply ofPerm_place_mulVec
    · funext k
      fin_cases k
      · change (ReversibleGate.cnot i j).apply x a = x a
        simp [ReversibleGate.apply, a, h.2.2]
      · change (ReversibleGate.cnot i j).apply x b = (x b ^^ x a)
        simp [ReversibleGate.apply, a, b, h.1]
    · intro k hk
      have hkne : k.val ≠ j := fun heq => hk ⟨1, Fin.ext heq.symm⟩
      simp [ReversibleGate.apply, hkne]
  | toffoli i j k =>
    let a : Fin n := ⟨i, h.1⟩
    let b : Fin n := ⟨j, h.2.1⟩
    let c : Fin n := ⟨k, h.2.2.1⟩
    rw [toffoli_unitary]
    unfold Gate.toffoli Gate.ofInvolutive
    apply ofPerm_place_mulVec
    · funext l
      fin_cases l
      · change (ReversibleGate.toffoli i j k).apply x a = x a
        simp [ReversibleGate.apply, a, h.2.2.2.2.1]
      · change (ReversibleGate.toffoli i j k).apply x b = x b
        simp [ReversibleGate.apply, b, h.2.2.2.2.2]
      · change (ReversibleGate.toffoli i j k).apply x c = (x c ^^ (x a && x b))
        simp [ReversibleGate.apply, a, b, c, h.1, h.2.1]
    · intro l hl
      have hlne : l.val ≠ k := fun heq => hl ⟨2, Fin.ext heq.symm⟩
      simp [ReversibleGate.apply, hlne]

private theorem foldl_paper_mul (n : ℕ) (L : List (BoundedPaperGate n)) (U : Gate n) :
    L.foldl (fun V g => g.val.matrix g.property * V) U = paperUnitary L * U := by
  change L.foldl (fun V g => g.val.matrix g.property * V) U =
    L.foldl (fun V g => g.val.matrix g.property * V) 1 * U
  simpa only [one_mul] using
    (List.foldl_hom (· * U) (l := L) (init := 1)
      (fun a g => (mul_assoc (g.val.matrix g.property) a U).symm))

private theorem foldl_mulVec_reversible {n : ℕ} (L : List {g : ReversibleGate // g.WellFormed n})
    (x : QWord n) (U : Gate n) (v : QWord n → ℂ) (hU : U.val.mulVec v = (ket x).ofLp) :
    (L.foldl (fun V g => paperUnitary (expandedGate g.val g.property) * V) U).val.mulVec v =
      (ket (L.foldl (fun w g => g.val.apply w) x)).ofLp := by
  induction L generalizing U x with
  | nil => exact hU
  | cons g L ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hU, mulVec_expandedGate_ket]

/-- The expanded circuit sends every computational basis vector to the circuit's classical run. -/
theorem mulVec_reversibleCircuit_ket {n : ℕ} (c : ReversibleCircuit) (h : c.WellFormed n)
    (x : QWord (n + c.workBits)) :
    (c.unitary h).val.mulVec (ket x).ofLp = (ket (c.run x)).ofLp := by
  rw [ReversibleCircuit.unitary, ReversibleCircuit.paperGates, List.foldl_flatMap]
  change (c.gates.attach.foldl (fun (V : Gate (n + c.workBits)) (g : {g // g ∈ c.gates}) =>
    (expandedGate g.val (h _ g.property)).foldl (fun M gate => gate.val.matrix gate.property * M) V) 1).val.mulVec (ket x).ofLp =
      (ket (c.gates.foldl (fun w g => g.apply w) x)).ofLp
  simp_rw [foldl_paper_mul]
  have hL := foldl_mulVec_reversible
    (c.gates.attach.map fun g => ⟨g.val, h g.val g.property⟩)
    x 1 (ket x).ofLp (by simp)
  simp only [List.foldl_map] at hL
  rw [List.foldl_attach (f := fun w (g : ReversibleGate) => g.apply w)] at hL
  exact hL

/-- A good tape has the exact action on every valid actor, point and target, with clean work. -/
theorem goodTape_basis (F : G.ActionFamily) (b : ℕ) (D : G.GroupAction b)
    (validDescription : F.ValidDescription D) (tape : List Bool) (good : F.GoodTape D tape)
    (g : D.Group) (x : D.Point) (w : QWord D.pointBits) :
    let circuit := F.coh (D.pp, tape)
    let formed := F.cohWellFormed b D.pp D tape validDescription good.1
    (circuit.unitary formed).val.mulVec
      (ket (circuit.initial (D.groupEncoding g) (D.pointEncoding x) w)).ofLp =
    (ket (circuit.initial (D.groupEncoding g) (D.pointEncoding x)
      (fun i => w i ^^ D.pointEncoding (D.act g x) i))).ofLp := by
  dsimp only
  rw [mulVec_reversibleCircuit_ket, good.2 g x w]

end LevelledHE.Lib.GSetup
end
