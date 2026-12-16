module

public import LevelledHE.Lib.GInfra.Density
public import LevelledHE.Lib.GSetup.Basis
public import LevelledHE.Sanity.P2.Primitives

@[expose] public section

namespace LevelledHE.Lib.GInfra

open G Cslib.Quantum Matrix
open P2 (Density QWord splitWord coherentBasisEquiv)
open scoped Kronecker

private theorem applyUnitary_one {X : Type*} [Fintype X] [DecidableEq X] (ρ : Density X) :
    ρ.applyUnitary 1 = ρ := by
  apply Subtype.ext
  simp [P2.Density.applyUnitary]

private theorem applyUnitary_mul {X : Type*} [Fintype X] [DecidableEq X] (ρ : Density X)
    (U V : unitaryGroup X ℂ) :
    (ρ.applyUnitary U).applyUnitary V = ρ.applyUnitary (V * U) := by
  apply Subtype.ext
  simp only [P2.Density.applyUnitary, Submonoid.coe_mul, star_mul, mul_assoc]

private theorem onFirst_mul {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (U V : unitaryGroup X ℂ) : onFirst (κ := R) (U * V) = onFirst U * onFirst V := by
  apply Subtype.ext
  simp only [coe_onFirst, Submonoid.coe_mul, ← mul_kronecker_mul, mul_one]

private theorem onFirst_one {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] :
    onFirst (κ := R) (1 : unitaryGroup X ℂ) = 1 := by
  apply Subtype.ext
  simp only [coe_onFirst, Submonoid.coe_one, one_kronecker_one]

set_option backward.isDefEq.respectTransparency false in
private theorem reversibleQuantumCircuit_run {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (c : ReversibleCircuit) (valid : c.WellFormed n)
    (ρ : Density (QWord (n + c.workBits) × R)) :
    (c.quantumCircuit valid).run ρ =
      PMF.pure (List.replicate (c.paperGates valid).length none, ρ.applyUnitary (onFirst (c.unitary valid))) := by
  let gates := c.paperGates valid
  let run := c.quantumCircuit valid
  let g (i : Fin run.steps.length) : {g : P2.PaperGate // g.WellFormed (n + c.workBits)} :=
    gates[i.val]'(by simpa only [run, gates, ReversibleCircuit.quantumCircuit, List.length_map] using i.isLt)
  have hsteps (i : Fin run.steps.length) : run.steps[i] = (none, .gate (g i).val) := by
    change ((gates.map fun x => (none, P2.ElementaryOp.gate x.val))[i.val]'i.isLt) = _
    rw [List.getElem_map]
  have hlist : (List.finRange run.steps.length).map g = gates := by
    apply List.ext_getElem
    · simp [run, gates, ReversibleCircuit.quantumCircuit]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  change run.run ρ = _
  unfold P2.QuantumCircuit.run ReversibleCircuit.unitary
  simp only [hsteps, P2.QuantumStep.enabled, ite_true]
  let step := fun (law : PMF (List (Option Bool) × Density (QWord (n + c.workBits) × R)))
    (gate : {g : P2.PaperGate // g.WellFormed (n + c.workBits)}) =>
      law.bind fun (record, state) => PMF.pure
        (record ++ [none], state.applyUnitary (onFirst (gate.val.matrix gate.property)))
  simp only [P2.QuantumCircuit.runOp, PMF.pure_map]
  change (List.finRange run.steps.length).foldl (fun law i => step law (g i)) (PMF.pure ([], ρ)) = _
  rw [← List.foldl_map, hlist]
  have foldLaw (L : List {g : P2.PaperGate // g.WellFormed (n + c.workBits)})
      (record : List (Option Bool)) (U : Gate (n + c.workBits)) :
      L.foldl step (PMF.pure (record, ρ.applyUnitary (onFirst U))) =
        PMF.pure (record ++ List.replicate L.length none,
          ρ.applyUnitary (onFirst (L.foldl (fun V gate => gate.val.matrix gate.property * V) U))) := by
    induction L generalizing record U with
    | nil => simp
    | cons gate rest ih =>
      simp only [List.foldl_cons, step, PMF.pure_bind, applyUnitary_mul, ← onFirst_mul, ih]
      simp [List.replicate_succ, List.append_assoc]
  simpa only [onFirst_one, applyUnitary_one, List.nil_append] using foldLaw gates [] 1

def workLayout (n work : ℕ) (R : Type*) :
    QWord (n + work) × R ≃ (QWord n × R) × QWord work :=
  (Equiv.prodCongr (splitWord n work) (Equiv.refl R)).trans (P2.swapLastRegisters _ _ _)

private theorem coherentGate_column {b : ℕ} (D : GroupAction b)
    (g : D.Group) (x : D.Point) (w : QWord D.pointBits) (y : QWord (b + D.pointBits + D.pointBits)) :
    D.coherentGate.val y ((coherentBasisEquiv b D.pointBits).symm (D.groupEncoding g, D.pointEncoding x, w)) =
      if y = (coherentBasisEquiv b D.pointBits).symm
        (D.groupEncoding g, D.pointEncoding x, fun i => w i ^^ D.pointEncoding (D.act g x) i)
      then 1 else 0 := by
  classical
  unfold GroupAction.coherentGate P2.coherentActionGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  simp [P2.coherentActionBasis, P2.actionMask]

private theorem supportedTensorZero {X W : Type*} [Fintype X] [DecidableEq X]
    [Fintype W] [DecidableEq W]
    (ρ : Density X) (S : Set X) (supported : ρ.SupportedOn S) (zero : W) :
    (ρ.tensor (Density.basis zero)).SupportedOn {v | v.1 ∈ S ∧ v.2 = zero} := by
  intro i j h
  change ρ.val i.1 j.1 * (Density.basis zero).val i.2 j.2 = 0
  rw [Sanity.P2.Quantum.basis_entry]
  by_cases hz : i.2 = zero ∧ j.2 = zero
  · rw [ite_eq_left hz, mul_one]
    apply supported
    simpa only [Set.mem_ofPred_eq, hz.1, hz.2, and_true] using h
  · simp [hz]

set_option backward.isDefEq.respectTransparency false in
private theorem cleanWorkEvolution {b : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (D : GroupAction b) (c : ReversibleCircuit) (valid : c.WellFormed (b + D.pointBits + D.pointBits))
    (good : c.GoodFor D) (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R))
    (supported : ρ.SupportedOn {x | x.1 ∈ D.coherentBasis}) :
    let layout := workLayout (b + D.pointBits + D.pointBits) c.workBits R
    let σ := Density.basis (fun _ : Fin c.workBits => false)
    ((ρ.tensor σ).reindex layout).applyUnitary (onFirst (c.unitary valid)) =
      ((ρ.applyUnitary (onFirst D.coherentGate)).tensor σ).reindex layout := by
  classical
  dsimp only
  let layout := workLayout (b + D.pointBits + D.pointBits) c.workBits R
  let zero : QWord c.workBits := fun _ => false
  let σ := Density.basis zero
  let V := onFirst (κ := QWord c.workBits) (onFirst (κ := R) D.coherentGate)
  have hv : (((ρ.tensor σ).reindex layout).applyUnitary (reindexUnitary layout.symm V)) =
      ((ρ.applyUnitary (onFirst D.coherentGate)).tensor σ).reindex layout := by
    rw [applyUnitary_reindex, show V = onFirst (onFirst D.coherentGate) from rfl, applyUnitary_tensor]
  rw [← hv]
  let allowed : Set (QWord (b + D.pointBits + D.pointBits + c.workBits) × R) :=
    {j | (layout j).1.1 ∈ D.coherentBasis ∧ (layout j).2 = zero}
  have hs : ((ρ.tensor σ).reindex layout).SupportedOn allowed := by
    intro i j h
    exact supportedTensorZero ρ _ supported zero (layout i) (layout j) h
  apply Sanity.P2.Primitives.apply_eq_on_supported_columns _ allowed hs
  intro i j hj
  have hx : (layout j).1.1 ∈ D.coherentBasis := hj.1
  obtain ⟨⟨g, hg⟩, ⟨x, hx⟩⟩ := hx
  let w := (coherentBasisEquiv b D.pointBits (layout j).1.1).2.2
  have hword : (layout j).1.1 = (coherentBasisEquiv b D.pointBits).symm
      (D.groupEncoding g, D.pointEncoding x, w) := by
    apply (coherentBasisEquiv b D.pointBits).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hg.symm (Prod.ext hx.symm rfl)
  have hzero : (layout j).2 = zero := hj.2
  have hinit : j.1 = c.initial (D.groupEncoding g) (D.pointEncoding x) w := by
    apply (splitWord (b + D.pointBits + D.pointBits) c.workBits).injective
    rw [show (splitWord (b + D.pointBits + D.pointBits) c.workBits)
          (c.initial (D.groupEncoding g) (D.pointEncoding x) w) = (_, zero) from
      Equiv.apply_symm_apply _ _]
    exact Prod.ext hword hzero
  let target := fun z => w z ^^ D.pointEncoding (D.act g x) z
  have hcol : (c.unitary valid).val i.1 j.1 =
      if i.1 = c.initial (D.groupEncoding g) (D.pointEncoding x) target then 1 else 0 := by
    have hU := congrFun (GSetup.mulVec_reversibleCircuit_ket c valid j.1) i.1
    rw [hinit, good g x w] at hU
    calc
      _ = (c.unitary valid).val i.1 (c.initial (D.groupEncoding g) (D.pointEncoding x) w) :=
        congrArg ((c.unitary valid).val i.1) hinit
      _ = _ := by
        simpa only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true] using hU
  rw [onFirst_apply, hcol, reindexUnitary_coe, Equiv.symm_symm, submatrix_apply]
  change _ = (onFirst (κ := QWord c.workBits)
    (onFirst (κ := R) D.coherentGate)).val (layout i) (layout j)
  rw [onFirst_apply, onFirst_apply]
  rw [hword, coherentGate_column, hzero]
  have hinitial : i.1 = c.initial (D.groupEncoding g) (D.pointEncoding x) target ↔
      (layout i).1.1 = (coherentBasisEquiv b D.pointBits).symm
        (D.groupEncoding g, D.pointEncoding x, target) ∧ (layout i).2 = zero := by
    change _ ↔ (splitWord (b + D.pointBits + D.pointBits) c.workBits i.1).1 = _ ∧
      (splitWord (b + D.pointBits + D.pointBits) c.workBits i.1).2 = zero
    unfold ReversibleCircuit.initial
    rw [Equiv.eq_symm_apply, Prod.ext_iff]
  have href (u : QWord (b + D.pointBits + D.pointBits + c.workBits) × R) :
      (layout u).1.2 = u.2 := rfl
  simp only [href, hinitial]
  rw [ite_and]
  split_ifs <;> simp only [mul_one, mul_zero]

private theorem splitWord_fst_castAdd {n work : ℕ} (x : QWord (n + work)) (i : Fin n) :
    (splitWord n work x).1 i = x (Fin.castAdd work i) := rfl

private theorem splitWord_snd_natAdd {n work : ℕ} (x : QWord (n + work)) (i : Fin work) :
    (splitWord n work x).2 i = x (Fin.natAdd n i) := rfl

private theorem splitWord_splitEquiv_castAdd {n work : ℕ} (x : QWord n)
    (v : P2.OutsideWires (Fin.castAddEmb work : Fin n ↪ Fin (n + work))) :
    (splitWord n work ((splitEquiv (Fin.castAddEmb work)).symm (x, v))).1 = x := by
  funext j
  rw [splitWord_fst_castAdd]
  exact splitEquiv_symm_apply_wire (Fin.castAddEmb work) x v j

private theorem splitWord_splitEquiv_clean {n work : ℕ} (x : QWord n)
    (v : P2.OutsideWires (Fin.castAddEmb work : Fin n ↪ Fin (n + work))) :
    (splitWord n work ((splitEquiv (Fin.castAddEmb work)).symm (x, v))).2 = (fun _ => false) ↔
      v = (fun _ => false) := by
  let f : Fin n ↪ Fin (n + work) := Fin.castAddEmb work
  constructor
  · intro h
    have ho (j : Fin (n + work)) (hj : ¬ ∃ i, f i = j) : v ⟨j, hj⟩ = false := by
      induction j using Fin.addCases with
      | left i => exact (hj ⟨i, rfl⟩).elim
      | right i =>
        simpa only [splitWord_snd_natAdd, splitEquiv_symm_apply_of_not _ x v _ hj] using congrFun h i
    exact funext fun j => ho j.val j.property
  · rintro rfl
    funext i
    rw [splitWord_snd_natAdd, splitEquiv_symm_apply_of_not f _ _]
    rintro ⟨j, hj⟩
    have hj' : j.val = n + i.val := congrArg Fin.val hj
    omega

private theorem cleanWork_discard {n work : ℕ} {R : Type*} [Fintype R]
    (ρ : Density (QWord n × R)) :
    let layout := (Equiv.prodCongr (splitEquiv (Fin.castAddEmb work : Fin n ↪ Fin (n + work)))
      (Equiv.refl R)).trans (P2.swapLastRegisters _ _ _)
    (((ρ.tensor (Density.basis (fun _ : Fin work => false))).reindex (workLayout n work R)).reindex
      layout.symm).discardSecond = ρ := by
  classical
  dsimp only
  apply Subtype.ext
  ext i j
  change partialTraceRight _ i j = ρ.val i j
  rw [partialTraceRight_apply]
  let f : Fin n ↪ Fin (n + work) := Fin.castAddEmb work
  let read (x : QWord n) (v : P2.OutsideWires f) := splitWord n work ((splitEquiv f).symm (x, v))
  change (∑ v : P2.OutsideWires f, ρ.val ((read i.1 v).1, i.2) ((read j.1 v).1, j.2) *
    (Density.basis (fun _ : Fin work => false)).val (read i.1 v).2 (read j.1 v).2) = _
  have hread (x : QWord n) (v : P2.OutsideWires f) : (read x v).1 = x :=
    splitWord_splitEquiv_castAdd x v
  have hzero (x : QWord n) (v : P2.OutsideWires f) :
      (read x v).2 = (fun _ => false) ↔ v = (fun _ => false) := splitWord_splitEquiv_clean x v
  simp only [hread, Sanity.P2.Quantum.basis_entry, hzero, and_self, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The output of the expanded reversible circuit after allocating and discarding work. -/
noncomputable def reversiblePost {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (c : ReversibleCircuit) (valid : c.WellFormed n) (ρ : Density (QWord n × R)) :
    Density (QWord n × R) :=
  let kept := (Equiv.prodCongr (splitEquiv (Fin.castAddEmb c.workBits :
    Fin n ↪ Fin (n + c.workBits))) (Equiv.refl R)).trans (P2.swapLastRegisters _ _ _)
  let initial := (ρ.tensor (Density.basis (fun _ : Fin c.workBits => false))).reindex (workLayout n c.workBits R)
  ((initial.applyUnitary (onFirst (c.unitary valid))).reindex kept.symm).discardSecond

set_option backward.isDefEq.respectTransparency false in
/-- The reversible expansion has one output state and performs no measurements, for every
well-formed gate list. -/
theorem implementation_runWithRecord_eq_pure {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (c : ReversibleCircuit) (valid : c.WellFormed n) (ρ : Density (QWord n × R)) :
    (c.implementation valid).runWithRecord ρ = PMF.pure (([], Fin.elim0), reversiblePost c valid ρ) := by
  unfold P2.CircuitImplementation.runWithRecord
  change ((c.quantumCircuit valid).run
    ((ρ.tensor (Density.basis (fun _ : Fin c.workBits => false))).reindex (workLayout _ _ _))).map _ = _
  rw [reversibleQuantumCircuit_run, PMF.pure_map]
  congr 1
  apply Prod.ext
  · apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- A good reversible circuit returns the ideal density matrix and no internal measurement
records, even with an entangled reference. -/
theorem implementation_runWithRecord_good {b : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (D : GroupAction b) (c : ReversibleCircuit) (valid : c.WellFormed (b + D.pointBits + D.pointBits))
    (good : c.GoodFor D) (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R))
    (supported : ρ.SupportedOn {x | x.1 ∈ D.coherentBasis}) :
    (c.implementation valid).runWithRecord ρ =
      PMF.pure (([], Fin.elim0), ρ.applyUnitary (onFirst D.coherentGate)) := by
  rw [implementation_runWithRecord_eq_pure, reversiblePost]
  dsimp only
  rw [cleanWorkEvolution D c valid good ρ supported,
    cleanWork_discard]

/-- Selecting a good Coh tape in the installed implementation performs the exact action. -/
theorem ofCoh_goodTape_exact {b : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (F : ActionFamily) (D : GroupAction b) (validDescription : F.ValidDescription D)
    (tape : List Bool) (good : F.GoodTape D tape)
    (ρ : Density (QWord (b + D.pointBits + D.pointBits) × R))
    (supported : ρ.SupportedOn {x | x.1 ∈ D.coherentBasis}) :
    let circuit := F.coh (D.pp, tape)
    let impl := if h : circuit.WellFormed (b + D.pointBits + D.pointBits) then circuit.implementation h
      else (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed])
    impl.runWithRecord ρ = PMF.pure (([], Fin.elim0), ρ.applyUnitary (onFirst D.coherentGate)) := by
  dsimp only
  rw [dite_eq_left (F.cohWellFormed b D.pp D tape validDescription good.1)]
  exact implementation_runWithRecord_good D _ _ good.2 ρ supported

end LevelledHE.Lib.GInfra
end
