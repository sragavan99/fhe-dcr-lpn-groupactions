module

public import LevelledHE.Lib.GTransition.Reversible
public import LevelledHE.Lib.GInfra.Placement
public import LevelledHE.Lib.GRead.Marginal
public import LevelledHE.Lib.GTransition.Fresh

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum Matrix
open scoped ComplexOrder
open LevelledHE.Sanity.P2.Quantum (hadamard_place_entry)

/-- A unitary transports support if every column indexed by a supported word
vanishes outside the new set of words. -/
theorem supportedOn_applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Density ι) (U : unitaryGroup ι ℂ) {allowed finished : Set ι}
    (hρ : ρ.SupportedOn allowed)
    (h : ∀ x ∈ allowed, ∀ y ∉ finished, U.val y x = 0) :
    (ρ.applyUnitary U).SupportedOn finished := by
  classical
  intro x y hxy
  change (U.val * ρ.val * star U.val) x y = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro c _
  rw [star_eq_conjTranspose, conjTranspose_apply]
  by_cases hc : c ∈ allowed
  · by_cases ha : a ∈ allowed
    · rcases hxy with hx | hy
      · rw [h c hc x hx, zero_mul, zero_mul]
      · rw [h a ha y hy, star_zero, mul_zero]
    · rw [hρ c a (Or.inr ha), mul_zero, zero_mul]
  · rw [hρ c a (Or.inl hc), mul_zero, zero_mul]

/-- Support along a reindexed register is tested on the corresponding placed wires. -/
theorem supportedOn_reindex_iff {ι τ : Type*} [Fintype ι] [Fintype τ]
    (ρ : Density ι) (equiv : τ ≃ ι) (allowed : Set ι) :
    (ρ.reindex equiv).SupportedOn (equiv ⁻¹' allowed) ↔ ρ.SupportedOn allowed := by
  constructor
  · intro h x y hxy
    simpa only [Set.mem_preimage, Equiv.apply_symm_apply, Density.reindex, submatrix_apply] using
      h (equiv.symm x) (equiv.symm y) (by simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hxy)
  · intro h x y hxy
    exact h (equiv x) (equiv y) hxy

/-- Along a well-formed reversible list, a basis support predicate follows
the same Boolean computation as a basis vector. -/
theorem supportedOn_reversible {n : ℕ} (gates : List ReversibleGate) (ρ : Density (QWord n))
    (valid : ∀ g ∈ gates, g.WellFormed n) {allowed finished : Set (QWord n)}
    (hρ : ρ.SupportedOn allowed)
    (h : ∀ x ∈ allowed, gates.foldl (fun w g => g.apply w) x ∈ finished) :
    (ρ.applyUnitary (reversibleProgramUnitary n gates)).SupportedOn finished := by
  classical
  apply supportedOn_applyUnitary _ _ hρ
  intro x hx y hy
  have hxy : y ≠ gates.foldl (fun w g => g.apply w) x := fun heq => hy (heq ▸ h x hx)
  have he := congrFun (reversibleProgramUnitary_mulVec_ket gates valid x) y
  simpa only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hxy, ite_false] using he

/-- A Hadamard preserves support predicates independent of its addressed wire. -/
theorem supportedOn_hadamard {n : ℕ} (ρ : Density (QWord n)) (wire : Fin n)
    {allowed : Set (QWord n)} (hρ : ρ.SupportedOn allowed)
    (h : ∀ x ∈ allowed, ∀ y, (∀ i, i ≠ wire → y i = x i) → y ∈ allowed) :
    (ρ.applyUnitary ((PaperGate.h wire.val).matrix wire.isLt)).SupportedOn allowed := by
  classical
  apply supportedOn_applyUnitary _ _ hρ
  intro x hx y hy
  exact (hadamard_place_entry wire y x).trans (ite_eq_right (fun hxy => hy (h x hx y hxy)))

/-- Supported calls compose when each exact supported output of the first program
satisfies the support requirement of its corresponding continuation. -/
theorem supportedCalls_bind_of_run {b n : ℕ} {α β : Type}
    (D : G.GroupAction b) (p : P2.Program b D.pointBits n α)
    (next : α → P2.Program b D.pointBits n β) (ρ : Density (QWord n))
    (hp : p.SupportedCalls D.toGroupAction ρ) (honly : G.Program.OnlyAction p)
    (history record : List Bool)
    (hn : ∀ output ∈ (G.Program.runJointFrom D.coherentGate .exact p ρ history record).support,
      (next output.2.2.1).SupportedCalls D.toGroupAction output.2.2.2) :
    (p.bind next).SupportedCalls D.toGroupAction ρ := by
  classical
  induction p generalizing ρ history record with
  | done a =>
    exact hn (history, record, a, ρ) ((PMF.mem_support_pure_iff _ _).mpr rfl)
  | gate g valid body ih => exact ih _ hp honly _ _ hn
  | measure wire body ih =>
    intro output ho
    apply ih output.1 output.2 (hp output ho) (honly output.1)
      (history ++ [output.1]) (record ++ [output.1])
    intro result hr
    exact hn result ((PMF.mem_support_bind_iff _ _ _).mpr ⟨output, ho, hr⟩)
  | primitive code wires body ih =>
    cases code with
    | fourier => exact honly.elim
    | rotated => exact honly.elim
    | action =>
      simp only [P2.Program.bind, P2.Program.SupportedCalls] at hp ⊢
      refine ⟨hp.1, fun output ho => ?_⟩
      have hoOnly : G.Program.OnlyAction (body output.1) := by
        rw [Subsingleton.elim output.1 Fin.elim0]
        exact honly
      apply ih output.1 output.2 (hp.2 output ho) hoOnly history record
      intro result hr
      apply hn
      simp only [G.Program.runJointFrom, P2.PrimitiveCode.placeRun, P2.PrimitiveCode.restore,
        G.FixedSchedule.runLocal, PMF.pure_map, PMF.pure_bind]
      simp only [P2.PrimitiveCode.placeExact, P2.PrimitiveCode.placeRun, P2.PrimitiveCode.exact,
        P2.PrimitiveCode.restore, PMF.pure_map, PMF.mem_support_pure_iff] at ho
      rw [ho] at hr
      simpa only [List.append_nil] using hr

/-- Positivity forces the row and column of a zero diagonal entry to vanish. -/
theorem supportedOn_iff_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Density ι) (allowed : Set ι) :
    ρ.SupportedOn allowed ↔ ∀ x ∉ allowed, ρ.val x x = 0 := by
  classical
  refine ⟨fun h x hx => h x x (Or.inl hx), fun h x y hxy => ?_⟩
  have hColumn (j k : ι) (hk : k ∉ allowed) : ρ.val j k = 0 := by
    let e : ι → ℂ := fun i => if i = k then 1 else 0
    have hcol (i : ι) : ρ.val.mulVec e i = ρ.val i k := by
      simp [mulVec, dotProduct, e, mul_ite]
    have hdp : star e ⬝ᵥ (ρ.val.mulVec e) = 0 := by
      simp [dotProduct, e, ite_mul, hcol, h k hk]
    have hv := ρ.property.posSemidef.dotProduct_mulVec_zero_iff.mp hdp
    exact (hcol j).symm.trans (congrFun hv j)
  rcases hxy with hx | hy
  · have hherm := congrFun (congrFun ρ.property.posSemidef.isHermitian.eq x) y
    rw [conjTranspose_apply, hColumn y x hx, star_zero] at hherm
    exact hherm.symm
  · exact hColumn x y hy

/-- Support on a placed subspace is equivalent to support of the corresponding marginal,
including when the remaining registers are entangled with it. -/
theorem supportedOn_placedMarginal_iff {n total : ℕ} (wires : Fin n ↪ Fin total)
    (ρ : Density (QWord total)) (allowed : Set (QWord n)) :
    (GRead.placedMarginal wires ρ).SupportedOn allowed ↔
      ρ.SupportedOn {x | x ∘ wires ∈ allowed} := by
  classical
  rw [supportedOn_iff_diag, supportedOn_iff_diag]
  let σ := ρ.reindex (splitEquiv wires).symm
  have entry (x : QWord n) :
      (GRead.placedMarginal wires ρ).val x x = ∑ y : OutsideWires wires, σ.val (x, y) (x, y) :=
    partialTraceRight_apply _ _ _
  constructor
  · intro h w hw
    let p := splitEquiv wires w
    have hz := h p.1 hw
    rw [entry] at hz
    have hn (y : OutsideWires wires) : 0 ≤ (σ.val (p.1, y) (p.1, y)).re :=
      (Complex.nonneg_iff.mp (σ.property.posSemidef.diag_nonneg)).1
    have hs : (∑ y : OutsideWires wires, (σ.val (p.1, y) (p.1, y)).re) = 0 := by
      simpa only [map_sum, map_zero, Complex.reCLM_apply] using congrArg Complex.reCLM hz
    have hRe := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hn y)).mp hs p.2 (Finset.mem_univ _)
    have hIm := (Complex.nonneg_iff.mp ((σ.property.posSemidef).diag_nonneg (i := (p.1, p.2)))).2
    have he := Complex.ext hRe (by simpa only [Complex.zero_im, eq_comm] using hIm) (z := σ.val p p) (w := 0)
    simpa only [σ, p, Density.reindex, submatrix_apply, Equiv.symm_apply_apply] using he
  · intro h x hx
    rw [entry]
    apply Finset.sum_eq_zero
    intro y _
    let w := (splitEquiv wires).symm (x, y)
    have hw : w ∘ wires = x := congrArg Prod.fst ((splitEquiv wires).apply_symm_apply (x, y))
    exact h w (by simpa only [Set.mem_ofPred_eq, hw] using hx)

/-- A computational measurement preserves each support restriction that held before it. -/
theorem supportedOn_measure_of_mem {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (ρ : Density ι) (readout : ι → A) {allowed : Set ι} (hρ : ρ.SupportedOn allowed)
    (result : A × Density ι) (hr : result ∈ (ρ.measure readout).support) :
    result.2.SupportedOn allowed := by
  unfold Density.measure at hr
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp hr
  rw [(PMF.mem_support_pure_iff _ _).mp ha]
  intro x y hxy
  change normalizeDensity (classicalDensityBranch readout a ρ.val) x y = 0
  rw [normalizeDensity_apply, Matrix.smul_apply, classicalDensityBranch_apply, hρ _ _ hxy]
  simp

/-- A unitary placed disjointly from fresh wires leaves those wires fresh. -/
theorem FreshOn.place {k m n : ℕ} {wires : Fin k ↪ Fin n} (ρ : Density (QWord n))
    (hρ : FreshOn wires ρ) (gates : Fin m ↪ Fin n) (U : Gate m)
    (hdisj : ∀ i j, gates i ≠ wires j) :
    FreshOn wires (ρ.applyUnitary (Cslib.Quantum.place gates U)) := by
  classical
  apply supportedOn_applyUnitary _ _ hρ
  intro x hx y hy
  rw [place_apply, ite_eq_right]
  intro heq
  apply hy
  change y ∘ wires = fun _ => false
  funext j
  exact (heq (wires j) (fun ⟨i, hi⟩ => hdisj i j hi)).trans (congrFun hx j)

end LevelledHE.Lib.GTransition

end
