module

public import LevelledHE.Lib.GCycle.Circuit
public import LevelledHE.Lib.GSetup.Basis
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Parallel

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G P2 Cslib Cslib.Probability Cslib.Quantum Matrix
open LevelledHE.Lib.GSetup (BoundedPaperGate paperUnitary expandedGate)
open LevelledHE.Sanity.P2.Quantum (measure_of_branches apply_basis_entry basis_entry hadamard_place_entry)
open scoped ENNReal Kronecker

abbrev BoundedElementaryOp (n : ℕ) := {op : ElementaryOp // op.WellFormed n}

def unconditionalCircuit {n : ℕ} (ops : List (BoundedElementaryOp n)) : QuantumCircuit n where
  steps := ops.map (fun op => (none, op.val))
  valid_op i := by
    have h : i.val < ops.length := by simpa only [List.length_map] using i.isLt
    simp only [Fin.getElem_fin, List.getElem_map]
    exact ops[i.val].property
  valid_control i k b h := by
    simp only [Fin.getElem_fin, List.getElem_map] at h
    cases h

noncomputable def runUnconditional {n : ℕ} (ops : List (BoundedElementaryOp n))
    (law : PMF (CircuitState n)) : PMF (CircuitState n) :=
  ops.foldl (fun μ op => μ.bind fun state =>
    (QuantumCircuit.runOp op.val op.property state.2).map fun (outcome, post) =>
      (state.1 ++ [outcome], post)) law

theorem unconditionalCircuit_run {n : ℕ} (ops : List (BoundedElementaryOp n))
    (ρ : Density (QWord n × Unit)) :
    (unconditionalCircuit ops).run ρ = runUnconditional ops (PMF.pure ([], ρ)) := by
  unfold QuantumCircuit.run runUnconditional
  let indexToOp (i : Fin (unconditionalCircuit ops).steps.length) : BoundedElementaryOp n :=
    ops[i.val]'(by simpa only [unconditionalCircuit, List.length_map] using i.isLt)
  have hList : (List.finRange (unconditionalCircuit ops).steps.length).map indexToOp = ops := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange]
      exact List.length_map _
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_finRange, indexToOp, Fin.val_cast]
  conv_rhs => rw [← hList, List.foldl_map]
  congr 1
  funext law i
  congr 1
  funext state
  rcases state with ⟨history, state⟩
  have hstep : (unconditionalCircuit ops).steps[i] = (none, (indexToOp i).val) := by
    change (ops.map (fun op => ((none, op.val) : QuantumStep)))[i.val] = _
    rw [List.getElem_map]
  have hb : ∀ (step : QuantumStep) (hd : step.2.WellFormed n),
      step = (none, (indexToOp i).val) →
      (if step.enabled history = true then
        (QuantumCircuit.runOp step.2 hd state).map
          (fun (outcome, post) => (history ++ [outcome], post))
      else PMF.pure (history ++ [none], state)) =
      (QuantumCircuit.runOp (indexToOp i).val (indexToOp i).property state).map
        (fun (outcome, post) => (history ++ [outcome], post)) := by
    rintro _ _ rfl
    rfl
  exact hb _ _ hstep

theorem runUnconditional_append {n : ℕ} (ops next : List (BoundedElementaryOp n))
    (law : PMF (CircuitState n)) :
    runUnconditional (ops ++ next) law = runUnconditional next (runUnconditional ops law) :=
  List.foldl_append

theorem runUnconditional_cons {n : ℕ} (op : BoundedElementaryOp n)
    (ops : List (BoundedElementaryOp n)) (law : PMF (CircuitState n)) :
    runUnconditional (op :: ops) law =
      runUnconditional ops (law.bind fun state =>
        (QuantumCircuit.runOp op.val op.property state.2).map fun (outcome, post) =>
          (state.1 ++ [outcome], post)) := rfl

theorem runUnconditional_bind {n : ℕ} {X : Type} (ops : List (BoundedElementaryOp n))
    (law : PMF X) (init : X → PMF (CircuitState n)) :
    runUnconditional ops (law.bind init) = law.bind (fun x => runUnconditional ops (init x)) := by
  induction ops generalizing init with
  | nil => rfl
  | cons op ops ih =>
    simp only [runUnconditional_cons, PMF.bind_bind]
    apply ih

def paperOps {n : ℕ} (gates : List (BoundedPaperGate n)) : List (BoundedElementaryOp n) :=
  gates.map fun g => ⟨.gate g.val, g.property⟩

private theorem applyUnitary_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Density ι) (U V : unitaryGroup ι ℂ) :
    (ρ.applyUnitary U).applyUnitary V = ρ.applyUnitary (V * U) := by
  apply Subtype.ext
  change V.val * (U.val * ρ.val * star U.val) * star V.val =
    (V.val * U.val) * ρ.val * star (V.val * U.val)
  simp only [star_mul, Matrix.mul_assoc]

private theorem paperUnitary_cons {n : ℕ} (g : BoundedPaperGate n)
    (gates : List (BoundedPaperGate n)) :
    paperUnitary (g :: gates) = paperUnitary gates * g.val.matrix g.property := by
  unfold paperUnitary
  simp only [List.foldl_cons, mul_one]
  suffices ∀ (acc : Gate n), gates.foldl (fun U g => g.val.matrix g.property * U) acc =
      gates.foldl (fun U g => g.val.matrix g.property * U) 1 * acc from this _
  intro acc
  induction gates generalizing acc with
  | nil => simp
  | cons g gates ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (g.val.matrix g.property * acc), ih (g.val.matrix g.property), mul_assoc]

set_option maxHeartbeats 500000 in
theorem runUnconditional_paperOps {n : ℕ} (gates : List (BoundedPaperGate n))
    (history : List (Option Bool)) (ρ : Density (QWord n × Unit)) :
    runUnconditional (paperOps gates) (PMF.pure (history, ρ)) =
      PMF.pure (history ++ List.replicate gates.length none,
        ρ.applyUnitary (onFirst (paperUnitary gates))) := by
  induction gates generalizing history ρ with
  | nil =>
    simp only [paperOps, List.map_nil, runUnconditional, List.foldl_nil, List.length_nil,
      List.replicate_zero, List.append_nil, paperUnitary]
    refine congrArg (fun state => PMF.pure (history, state)) ?_
    have h : onFirst (κ := Unit) (1 : Gate n) = 1 := by
      apply Subtype.ext
      rw [coe_onFirst]
      exact one_kronecker_one
    rw [h]
    apply Subtype.ext
    simp [Density.applyUnitary]
  | cons g gs ih =>
    simp only [paperOps, List.map_cons, runUnconditional_cons, PMF.pure_bind,
      QuantumCircuit.runOp, PMF.pure_map]
    change runUnconditional (paperOps gs) _ = _
    have hm : onFirst (κ := Unit) (paperUnitary gs * g.val.matrix g.property) =
        onFirst (κ := Unit) (paperUnitary gs) * onFirst (κ := Unit) (g.val.matrix g.property) := by
      apply Subtype.ext
      change (onFirst (paperUnitary gs * g.val.matrix g.property)).val =
        (onFirst (paperUnitary gs)).val * (onFirst (g.val.matrix g.property)).val
      rw [coe_onFirst, coe_onFirst, coe_onFirst]
      change ((paperUnitary gs).val * (g.val.matrix g.property).val) ⊗ₖ
          (1 : Matrix Unit Unit ℂ) =
        ((paperUnitary gs).val ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          ((g.val.matrix g.property).val ⊗ₖ (1 : Matrix Unit Unit ℂ))
      rw [← mul_kronecker_mul, one_mul]
    have heq : (ρ.applyUnitary (onFirst (g.val.matrix g.property))).applyUnitary
        (onFirst (paperUnitary gs)) = ρ.applyUnitary
          (onFirst (paperUnitary (g :: gs))) := by
      rw [paperUnitary_cons, hm, applyUnitary_mul]
    erw [ih]
    change PMF.pure (_, (ρ.applyUnitary (onFirst (g.val.matrix g.property))).applyUnitary
      (onFirst (paperUnitary gs))) = _
    rw [heq]
    simp only [List.length_cons, List.replicate_succ, List.append_assoc, List.singleton_append]

private theorem expandedGate_column {n : ℕ} (g : ReversibleGate) (valid : g.WellFormed n)
    (x y : QWord n) :
    (paperUnitary (expandedGate g valid)).val y x = if y = g.apply x then 1 else 0 := by
  have hh := congrFun (Lib.GSetup.mulVec_expandedGate_ket g valid x) y
  simpa only [ket, PiLp.single_apply, Matrix.mulVec_single_one, PiLp.ofLp_single, Matrix.col_apply] using hh

theorem runUnconditional_reversible {n : ℕ} (g : ReversibleGate) (valid : g.WellFormed n)
    (history : List (Option Bool)) (x : QWord n) :
    runUnconditional (paperOps (expandedGate g valid)) (PMF.pure (history, Density.basis (x, ()))) =
      PMF.pure (history ++ List.replicate (expandedGate g valid).length none,
        Density.basis (g.apply x, ())) := by
  rw [runUnconditional_paperOps]
  refine congrArg (fun state => PMF.pure (history ++ List.replicate (expandedGate g valid).length none,
    state)) ?_
  apply LevelledHE.Sanity.P2.Quantum.apply_basis
  intro z
  rcases z with ⟨word, ⟨⟩⟩
  simp only [onFirst_apply, Prod.mk.injEq, and_true, expandedGate_column, ite_true, mul_one]

private theorem fairBit_toReal (b : Bool) : (PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
  norm_num [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]

set_option backward.isDefEq.respectTransparency false in
theorem hadamard_zero_measurement {n : ℕ} (wire : Fin n) (x : QWord n) (zero : x wire = false) :
    ((Density.basis (x, ())).applyUnitary (onFirst ((PaperGate.h wire.val).matrix wire.isLt))).measure
      (fun z => z.1 wire) =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, Density.basis (Function.update x wire bit, ()))) := by
  classical
  let U := onFirst (κ := Unit) ((PaperGate.h wire.val).matrix wire.isLt)
  let post (b : Bool) : QWord n × Unit := (Function.update x wire b, ())
  have column (z : QWord n × Unit) (b : Bool) (hb : z.1 wire = b) :
      U.val z (x, ()) = if z = post b then (↑((Real.sqrt 2)⁻¹) : ℂ) else 0 := by
    have agrees : (∀ k, k ≠ wire → z.1 k = x k) ↔ z = post b := by
      constructor
      · intro ho
        apply Prod.ext ?_ (Subsingleton.elim _ _)
        funext k
        by_cases hk : k = wire
        · subst k
          simpa [post] using hb
        · simpa [post, Function.update_of_ne hk] using ho k hk
      · rintro rfl k hk
        simp [post, Function.update_of_ne hk]
    have hr : z.2 = () := Subsingleton.elim _ _
    simp [U, onFirst_apply, hadamard_place_entry, agrees, hr, zero]
  have half : (↑((Real.sqrt 2)⁻¹) : ℂ) * star (↑((Real.sqrt 2)⁻¹) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply measure_of_branches
  intro b
  ext i j
  change classicalDensityBranch (fun z : QWord n × Unit => z.1 wire) b
    ((Density.basis (x, ())).applyUnitary U).val i j =
      (((PMF.uniformOfFintype Bool) b).toReal • (Density.basis (post b)).val) i j
  rw [classicalDensityBranch_apply, Matrix.smul_apply, basis_entry]
  by_cases hread : i.1 wire = b ∧ j.1 wire = b
  · rw [ite_eq_left hread, apply_basis_entry, column i b hread.1, column j b hread.2, fairBit_toReal]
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

/-- Prepare and measure a fresh fair bit on the given wire. -/
def fairCoinOps {n : ℕ} (wire : Fin n) : List (BoundedElementaryOp n) :=
  [⟨.gate (.h wire.val), wire.isLt⟩, ⟨.measure wire.val, wire.isLt⟩]

theorem runUnconditional_fairCoin {n : ℕ} (wire : Fin n)
    (history : List (Option Bool)) (x : QWord n) (hzero : x wire = false) :
    runUnconditional (fairCoinOps wire) (PMF.pure (history, Density.basis (x, ()))) =
      (PMF.uniformOfFintype Bool).map (fun b =>
        (history ++ [none, some b], Density.basis (Function.update x wire b, ()))) := by
  simp only [fairCoinOps, runUnconditional_cons, PMF.pure_bind, QuantumCircuit.runOp,
    PMF.pure_map]
  simp only [runUnconditional, List.foldl_nil]
  rw [hadamard_zero_measurement wire x hzero]
  simp only [PMF.map_comp, List.append_assoc, List.singleton_append]
  rfl

def tailWires {n k : ℕ} (wires : Fin (k + 1) ↪ Fin n) : Fin k ↪ Fin n :=
  ⟨fun j => wires j.succ, fun _ _ h => Fin.succ_inj.mp (wires.injective h)⟩

/-- Prepare independent fair bits on distinct wires specified by an embedding. -/
def fairCoinsOps {n : ℕ} : {k : ℕ} → (Fin k ↪ Fin n) → List (BoundedElementaryOp n)
  | 0, _ => []
  | _ + 1, wires => fairCoinOps (wires 0) ++ fairCoinsOps (tailWires wires)

theorem fairCoinsOps_length {n k : ℕ} (wires : Fin k ↪ Fin n) :
    (fairCoinsOps wires).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fairCoinsOps, fairCoinOps, ih]; omega

private theorem glue_tail {n k : ℕ} (wires : Fin (k + 1) ↪ Fin n)
    (b : Bool) (r : Fin k → Bool) (x : QWord n) :
    glue (tailWires wires) r (Function.update x (wires 0) b) = glue wires (Fin.cons b r) x := by
  funext j
  by_cases h : ∃ i, wires i = j
  · obtain ⟨i, rfl⟩ := h
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [glue_apply_emb, Fin.cons_zero, glue_of_not]
      · simp
      · intro i h
        exact Fin.succ_ne_zero i (wires.injective h)
    · change glue (tailWires wires) r _ (tailWires wires i) = _
      rw [glue_apply_emb, glue_apply_emb, Fin.cons_succ]
  · have hnot := forall_not_of_not_exists h
    rw [glue_of_not _ _ _ (fun i => hnot i.succ), glue_of_not _ _ _ hnot,
      Function.update_of_ne (Ne.symm (hnot 0))]

private theorem uniformFinSuccMap {k : ℕ} {Y : Type} (f : (Fin (k + 1) → Bool) → Y) :
    (PMF.uniformOfFintype (Fin (k + 1) → Bool)).map f =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin k → Bool)).map fun r => f (Fin.cons b r) := by
  rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)),
    PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp [PMF.map_comp, Function.comp_def, Fin.consEquiv]

theorem runUnconditional_fairCoins {n k : ℕ} (wires : Fin k ↪ Fin n)
    (history : List (Option Bool)) (x : QWord n)
    (hzero : ∀ i, x (wires i) = false) :
    runUnconditional (fairCoinsOps wires) (PMF.pure (history, Density.basis (x, ()))) =
      (PMF.uniformOfFintype (Fin k → Bool)).map (fun r =>
        (history ++ (List.ofFn r).flatMap (fun b => [none, some b]),
          Density.basis (glue wires r x, ()))) := by
  induction k generalizing history x with
  | zero =>
    have hglue (r : Fin 0 → Bool) : glue wires r x = x := by
      funext j
      exact glue_of_not _ _ _ fun i => i.elim0
    simp [fairCoinsOps, runUnconditional, hglue, PMF.map, Function.comp_def]
  | succ k ih =>
    rw [fairCoinsOps, runUnconditional_append, runUnconditional_fairCoin _ _ _ (hzero 0)]
    rw [PMF.map, runUnconditional_bind, uniformFinSuccMap]
    congr 1
    funext b
    have hzero' (i : Fin k) : Function.update x (wires 0) b (tailWires wires i) = false := by
      rw [Function.update_of_ne]
      · exact hzero i.succ
      · exact fun h => Fin.succ_ne_zero i (wires.injective h)
    simp only [Function.comp_apply]
    rw [ih _ _ _ hzero']
    congr 1
    funext r
    simp [glue_tail, List.ofFn_succ, List.append_assoc]

/-- The fair-coin circuit leaves an arbitrary independent outside register unchanged. -/
theorem placeCircuit_fairCoins_run {n m k : ℕ} (place : Fin n ↪ Fin m)
    (coins : Fin k ↪ Fin n) (x : QWord n) (hzero : ∀ i, x (coins i) = false)
    (outside : Density (OutsideWires place)) :
    (placeCircuit (unconditionalCircuit (fairCoinsOps coins)) place).run
        (liftDensity place (Density.basis (x, ())) outside) =
      (PMF.uniformOfFintype (Fin k → Bool)).map (fun r =>
        ((List.ofFn r).flatMap (fun b => [none, some b]),
          liftDensity place (Density.basis (glue coins r x, ())) outside)) := by
  rw [placeCircuit_run, unconditionalCircuit_run, runUnconditional_fairCoins _ _ _ hzero,
    PMF.map_comp]
  rfl

end LevelledHE.Lib.GCycle

end
