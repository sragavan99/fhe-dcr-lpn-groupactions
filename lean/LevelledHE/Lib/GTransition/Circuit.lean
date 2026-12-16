module

public import LevelledHE.Lib.GTransition.Product
public import LevelledHE.Lib.GInfra.Density

@[expose] public section

namespace LevelledHE.Lib.GTransition

open Cslib Cslib.Quantum LevelledHE.P2 Matrix
open scoped BigOperators Kronecker

private theorem qubitEntry_singleton (ρ : Density (QWord 1)) (x y : QWord 1) :
    qubitEntry ρ (x 0) (y 0) = ρ.val x y := by
  have const (u : QWord 1) : (fun _ : Fin 1 => u 0) = u := by
    funext i
    rw [Fin.eq_zero i]
  rw [qubitEntry, const x, const y]

private theorem pair_density_entries (d e : Density (QWord 1)) (x y : QWord 2) :
    ((d.tensor e).reindex (splitWord 1 1)).val x y =
      qubitEntry d (x 0) (y 0) * qubitEntry e (x 1) (y 1) := by
  simp only [Density.reindex, Density.tensor, submatrix_apply]
  rw [kronecker_apply, ← qubitEntry_singleton d, ← qubitEntry_singleton e]
  rfl

/-- The initial factors of `fusionInput`, in wire order. -/
private noncomputable def initialFactor {fusions : ℕ} (phases : Fin fusions → ℝ)
    (i : Fin (1 + fusions)) : Density (QWord 1) :=
  if h : i.val = 0 then Density.basis (fun _ => false)
  else equatorialDensity (phases ⟨i.val - 1, by have := i.isLt; omega⟩)

private theorem initialFactor_castSucc {fusions : ℕ} (phases : Fin (fusions + 1) → ℝ)
    (i : Fin (1 + fusions)) : initialFactor phases i.castSucc =
      initialFactor (fun j : Fin fusions => phases j.castSucc) i := by
  unfold initialFactor
  split <;> split <;> first | rfl | (simp only [Fin.val_castSucc] at *; contradiction)

private theorem initialFactor_last {fusions : ℕ} (phases : Fin (fusions + 1) → ℝ) :
    initialFactor phases (Fin.last (1 + fusions)) = equatorialDensity (phases (Fin.last fusions)) := by
  unfold initialFactor
  have hs : (Fin.last (1 + fusions)).val ≠ 0 := by simp
  rw [dite_eq_right hs]
  congr 2
  apply Fin.ext
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem fusionInput_entries {fusions : ℕ} (phases : Fin fusions → ℝ) (x y : QWord (1 + fusions)) :
    (fusionInput phases).val x y = ∏ i, qubitEntry (initialFactor phases i) (x i) (y i) := by
  induction fusions with
  | zero => rw [Fin.prod_univ_one]; exact (qubitEntry_singleton _ _ _).symm
  | succ fusions ih =>
    let g : Fin ((1 + fusions) + 1) → ℂ := fun i => qubitEntry (initialFactor phases i) (x i) (y i)
    calc
      _ = (∏ i : Fin (1 + fusions), g i.castSucc) * g (Fin.last (1 + fusions)) := by
        change (fusionInput (fun i : Fin fusions => phases i.castSucc)).val
          (fun i => x i.castSucc) (fun i => y i.castSucc) *
            (equatorialDensity (phases (Fin.last fusions))).val
              (fun i => x (Fin.natAdd (1 + fusions) i)) (fun i => y (Fin.natAdd (1 + fusions) i)) = _
        rw [ih, ← qubitEntry_singleton]
        simp only [g, initialFactor_castSucc, initialFactor_last]
        rfl
      _ = _ := (Fin.prod_univ_castSucc g).symm

private theorem fusionInput_hasFactors {fusions n : ℕ} (phases : Fin fusions → ℝ)
    (wires : Fin (1 + fusions) ↪ Fin n) (outside : Density (OutsideWires wires)) :
    HasQubitFactors wires (initialFactor phases) outside
      (((fusionInput phases).tensor outside).reindex (splitEquiv wires)) := by
  intro x y
  change (fusionInput phases).val (x ∘ wires) (y ∘ wires) * _ = _
  rw [fusionInput_entries]
  rfl

private theorem hadamard_zero_phase :
    (Density.basis (fun _ : Fin 1 => false)).applyUnitary Gate.hadamard = equatorialDensity 0 := by
  have hphase : turnPhaseGate 0 = 1 := by
    apply Subtype.ext
    change diagonal (fun x : QWord 1 => if x 0 then turnPhase 0 else 1) = 1
    simp [turnPhase, ← diagonal_one]
  apply Subtype.ext
  simp only [equatorialDensity, equatorial, hphase, one_mul,
    Density.applyUnitary, Density.basis, star_eq_conjTranspose, mul_pureState_mul_conjTranspose]
  rfl

theorem prepare_accumulator {m n : ℕ} (wires : Fin m ↪ Fin n)
    (factor : Fin m → Density (QWord 1)) (outside : Density (OutsideWires wires))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors wires factor outside ρ)
    (acc : Fin m) (hzero : factor acc = Density.basis (fun _ => false)) :
    HasQubitFactors wires (Function.update factor acc (equatorialDensity 0)) outside
      (ρ.applyUnitary (place (oneWire (wires acc)) Gate.hadamard)) := by
  classical
  let sel := oneWire acc
  obtain ⟨rest, hr, update⟩ := split_qubitFactors wires sel factor outside ρ hρ (factor acc) (by
    intro x y
    rw [Fin.prod_univ_one]
    exact (qubitEntry_singleton _ _ _).symm)
  change HasQubitFactors _ _ _ (ρ.applyUnitary (place (sel.trans wires) Gate.hadamard))
  rw [hr, GInfra.applyUnitary_place_tensor, hzero, hadamard_zero_phase]
  apply update
  · intro i hi
    have hne : i ≠ acc := fun h => hi ⟨0, h.symm⟩
    exact Function.update_of_ne hne ..
  · intro x y
    rw [Fin.prod_univ_one]
    change (equatorialDensity 0).val x y = qubitEntry
      (Function.update factor acc (equatorialDensity 0) acc) (x 0) (y 0)
    rw [Function.update_self, qubitEntry_singleton]

def selectPair {m : ℕ} (i j : Fin m) (hne : i ≠ j) : Fin 2 ↪ Fin m :=
  ⟨![i, j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

theorem replace_fusion_factors {m n : ℕ} (wires : Fin m ↪ Fin n)
    (factor : Fin m → Density (QWord 1)) (outside : Density (OutsideWires wires))
    (ρ : Density (QWord n)) (hρ : HasQubitFactors wires factor outside ρ)
    (acc target : Fin m) (hne : acc ≠ target) (φ ψ : ℝ)
    (hφ : factor acc = equatorialDensity φ) (hψ : factor target = equatorialDensity ψ) :
    let selector := selectPair acc target hne
    let pair := selector.trans wires
    ∃ rest : Density (OutsideWires pair),
      ρ = fusionPlacement pair rest (equatorialDensity φ) (equatorialDensity ψ) ∧
      ∀ z : Bool,
        let control := equatorialDensity (φ + fusionSign z ψ)
        let measured := Density.basis (fun _ : Fin 1 => z)
        HasQubitFactors wires (Function.update (Function.update factor acc control) target measured) outside
          (fusionPlacement pair rest control measured) := by
  classical
  dsimp only
  let sel := selectPair acc target hne
  obtain ⟨rest, hr, update⟩ := split_qubitFactors wires sel factor outside ρ hρ
    (((factor acc).tensor (factor target)).reindex (splitWord 1 1)) (by
      intro x y
      rw [pair_density_entries, Fin.prod_univ_two]
      rfl)
  refine ⟨rest, ?_, ?_⟩
  · simpa only [fusionPlacement, hφ, hψ] using hr
  · intro z
    apply update
    · intro i hi
      have hiA : i ≠ acc := fun h => hi ⟨0, h.symm⟩
      have hiT : i ≠ target := fun h => hi ⟨1, h.symm⟩
      simp only [Function.update_of_ne hiT, Function.update_of_ne hiA]
    · intro x y
      rw [pair_density_entries, Fin.prod_univ_two]
      change _ = qubitEntry
        (Function.update (Function.update factor acc (equatorialDensity (φ + fusionSign z ψ))) target
          (Density.basis (fun _ => z)) acc) (x 0) (y 0) *
        qubitEntry (Function.update (Function.update factor acc (equatorialDensity (φ + fusionSign z ψ))) target
          (Density.basis (fun _ => z)) target) (x 1) (y 1)
      rw [Function.update_of_ne hne, Function.update_self, Function.update_self]

private structure FusionJob (order : ℕ) {m : ℕ} (accumulator : Fin m) where
  label : ZMod order
  target : {i : Fin m // accumulator ≠ i}
  phase : ℝ

private def jobInput {order m n : ℕ} {acc : Fin m} (wires : Fin m ↪ Fin n)
    (job : FusionJob order acc) : ZMod order × {q : Fin n // wires acc ≠ q} :=
  (job.label, ⟨wires job.target.val, fun h => job.target.property (wires.injective h)⟩)

private def fusionJobs {b width order m n : ℕ} {acc : Fin m} (wires : Fin m ↪ Fin n)
    (jobs : List (FusionJob order acc)) (header : ZMod order) : Program b width n (ZMod order) :=
  (jobs.map (jobInput wires)).foldlM (fun frequency (ξ, q) => do
    let z ← fusionStep (wires acc) q.val q.property
    pure (frequency + fusionSign z ξ)) header

set_option backward.isDefEq.respectTransparency false in
private theorem fusionJobs_support {b width order m n : ℕ} {acc : Fin m}
    (execute : RunPrimitive b width n) (wires : Fin m ↪ Fin n)
    (outside : Density (OutsideWires wires)) (jobs : List (FusionJob order acc))
    (hjobs : (jobs.map fun j => j.target.val).Nodup)
    (factor : Fin m → Density (QWord 1)) (ρ : Density (QWord n))
    (hρ : HasQubitFactors wires factor outside ρ) (φ : ℝ) (hφ : factor acc = equatorialDensity φ)
    (targets : ∀ j ∈ jobs, factor j.target.val = equatorialDensity j.phase)
    (header : ZMod order) (step : ℕ) (history : List Bool)
    (result : List Bool × ZMod order × Density (QWord n))
    (hresult : result ∈ ((fusionJobs wires jobs header).runWith execute ρ step history).support) :
    ∃ signs : List Bool, result.1 = history ++ signs ∧ signs.length = jobs.length ∧
      result.2.1 = header + (jobs.zipWith (fun j z => fusionSign z j.label) signs).sum ∧
      WireHasPhase (wires acc) (φ + (jobs.zipWith (fun j z => fusionSign z j.phase) signs).sum)
        result.2.2 := by
  induction jobs generalizing factor ρ φ header step history with
  | nil =>
    change result ∈ (PMF.pure (history, header, ρ)).support at hresult
    rw [PMF.mem_support_pure_iff] at hresult
    subst result
    exact ⟨[], by simp, rfl, by simp, by simpa using wireHasPhase_of_factor wires factor outside ρ hρ acc φ hφ⟩
  | cons job jobs ih =>
    let target := job.target.val
    have hne : acc ≠ target := job.target.property
    let pair := (selectPair acc target hne).trans wires
    obtain ⟨rest, hstate, hreplace⟩ := replace_fusion_factors wires factor outside ρ hρ acc target hne
      φ job.phase hφ (targets job (List.mem_cons_self ..))
    change ρ = fusionPlacement pair rest (equatorialDensity φ) (equatorialDensity job.phase) at hstate
    have matrixEq : (PaperGate.cnot (wires acc) (wires target)).matrix (by
        exact ⟨(wires acc).isLt, (wires target).isLt, fun h => hne (wires.injective (Fin.ext h))⟩) =
        place pair Gate.cnot := cnot_matrix_eq pair _
    have lawEq : ((fusionJobs wires (job :: jobs) header).runWith execute ρ step history) =
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind (fun z =>
          (fusionJobs wires jobs (header + fusionSign z job.label)).runWith execute
            (fusionPlacement pair rest (equatorialDensity (φ + fusionSign z job.phase))
              (Density.basis (fun _ => z))) (step + 2) (history ++ [z])) := by
      change ((ρ.applyUnitary ((PaperGate.cnot (wires acc) (wires target)).matrix _)).measure
        (fun w => w (pair 1))).bind (fun (z, post) =>
          (fusionJobs wires jobs (header + fusionSign z job.label)).runWith execute
            post (step + 2) (history ++ [z])) = _
      rw [matrixEq, hstate, measure_placedFusion pair rest, PMF.bind_map]
      rfl
    rw [lawEq, PMF.mem_support_bind_iff] at hresult
    obtain ⟨z, -, hz⟩ := hresult
    let updated := Function.update (Function.update factor acc (equatorialDensity (φ + fusionSign z job.phase)))
      target (Density.basis (fun _ => z))
    have hacc : updated acc = equatorialDensity (φ + fusionSign z job.phase) := by
      simp only [updated, Function.update_of_ne hne, Function.update_self]
    have hnodup : target ∉ (jobs.map fun j => j.target.val) ∧ (jobs.map fun j => j.target.val).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using hjobs
    have hpreserved (j : FusionJob order acc) (hj : j ∈ jobs) :
        updated j.target.val = equatorialDensity j.phase := by
      have htar : j.target.val ≠ target := fun h => hnodup.1 (List.mem_map.mpr ⟨j, hj, h⟩)
      have ha : j.target.val ≠ acc := j.target.property.symm
      simpa only [updated, Function.update_of_ne htar, Function.update_of_ne ha] using
        targets j (List.mem_cons_of_mem _ hj)
    obtain ⟨signs, hhistory, hlength, hheader, hphase⟩ :=
      ih hnodup.2 updated _ (hreplace z) _ hacc hpreserved _ _ _ hz
    refine ⟨z :: signs, ?_, by simp [hlength], ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hhistory
    · simpa only [List.zipWith_cons_cons, List.sum_cons, add_assoc] using hheader
    · simpa only [List.zipWith_cons_cons, List.sum_cons, add_assoc] using hphase

theorem zipWith_ofFn {α β γ : Type*} {n : ℕ} (op : α → β → γ)
    (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zipWith op (List.ofFn g) = List.ofFn (fun i => op (f i) (g i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

private theorem signs_ofFn {n : ℕ} (signs : List Bool) (hn : signs.length = n) :
    List.ofFn (fun i : Fin n => signs[i.val]?.getD false) = signs := by
  subst n
  calc
    _ = List.ofFn signs.get := by
      apply congrArg List.ofFn
      funext i
      rw [List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]
    _ = signs := List.ofFn_get signs

set_option backward.isDefEq.respectTransparency false in
/-- Exact fusion on any ordered placement, with the signed sums read from the actual
measurement record. The output qubit is in tensor product with the full remaining register. -/
theorem placedFusion_support {b n fusions : ℕ} (D : P2.GroupAction b)
    (wires : Fin (1 + fusions) ↪ Fin n) (outside : Density (OutsideWires wires))
    (labels : Fin fusions → D.Group) (phases : Fin fusions → ℝ) :
    let acc : Fin (1 + fusions) := ⟨0, by omega⟩
    let inputs := List.ofFn fun i => (labels i, ⟨wires (Fin.natAdd 1 i), by
      intro h
      have eq : 0 = 1 + i.val := congrArg Fin.val (wires.injective h)
      omega⟩)
    let joint := ((fusionInput phases).tensor outside).reindex (splitEquiv wires)
    ∀ result ∈ ((fusePhases (wires acc) inputs).runExact D joint).support,
      result.1.length = fusions ∧
      result.2.1 = ∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (labels i) ∧
      WireHasPhase (wires acc)
        (∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (phases i)) result.2.2 := by
  classical
  dsimp only
  intro result hresult
  let acc : Fin (1 + fusions) := ⟨0, by omega⟩
  let makeJob (i : Fin fusions) : FusionJob D.order acc :=
    ⟨labels i, ⟨Fin.natAdd 1 i, by intro h; have eq : 0 = 1 + i.val := congrArg Fin.val h; omega⟩, phases i⟩
  let jobs := List.ofFn makeJob
  let joint := ((fusionInput phases).tensor outside).reindex (splitEquiv wires)
  let ρ := joint.applyUnitary (place (oneWire (wires acc)) Gate.hadamard)
  let factor := Function.update (initialFactor phases) acc (equatorialDensity 0)
  have hjobs : (jobs.map fun job => job.target.val).Nodup := by
    simp only [jobs, List.map_ofFn, List.nodup_ofFn]
    exact (Fin.natAddEmb 1).injective
  have hρ : HasQubitFactors wires factor outside ρ :=
    prepare_accumulator wires (initialFactor phases) outside joint
      (fusionInput_hasFactors phases wires outside) acc rfl
  have hφ : factor acc = equatorialDensity 0 := Function.update_self ..
  have htarget (job : FusionJob D.order acc) (hj : job ∈ jobs) :
      factor job.target.val = equatorialDensity job.phase := by
    have hne : job.target.val ≠ acc := job.target.property.symm
    simp only [factor, Function.update_of_ne hne]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    have hi : (Fin.natAdd 1 i).val ≠ 0 := by simp
    rw [initialFactor, dite_eq_right hi]
    congr 2
    apply Fin.ext
    change 1 + i.val - 1 = i.val
    omega
  have hinputs : jobs.map (jobInput wires) = List.ofFn (fun i : Fin fusions =>
      (labels i, ⟨wires (Fin.natAdd 1 i), fun h => (makeJob i).target.property (wires.injective h)⟩)) := by
    simp only [jobs, List.map_ofFn]
    rfl
  have hrun : result ∈ ((fusionJobs wires jobs 0).runWith
      (fun _ _ => PrimitiveCode.placeExact D) ρ 1 []).support := by
    rw [fusionJobs, hinputs]
    exact hresult
  obtain ⟨signs, hhistory, hlength, hheader, hphase⟩ := fusionJobs_support
    (fun _ _ => PrimitiveCode.placeExact D) wires outside jobs hjobs factor ρ hρ 0 hφ htarget 0 1 [] result hrun
  simp only [List.nil_append] at hhistory
  have hn : signs.length = fusions := hlength.trans List.length_ofFn
  have zip (α : Type) [AddCommMonoid α] (op : FusionJob D.order acc → Bool → α) :
      (jobs.zipWith op signs).sum = ∑ i : Fin fusions, op (makeJob i) (signs[i.val]?.getD false) := by
    change ((List.ofFn makeJob).zipWith op signs).sum = _
    conv_lhs => rw [← signs_ofFn signs hn, zipWith_ofFn, List.sum_ofFn]
  refine ⟨by rw [hhistory, hn], ?_, ?_⟩
  · rw [hheader, zero_add, zip, hhistory]
  · rw [zero_add, zip] at hphase
    simpa only [hhistory] using hphase

/-- The standalone circuit is the instance of the placed circuit with no outside wires. -/
theorem fusionProgram_support {b fusions : ℕ} (D : P2.GroupAction b)
    (labels : Fin fusions → D.Group) (phases : Fin fusions → ℝ) :
    ∀ result ∈ ((fusionProgram b D.pointBits D.order fusions labels).runExact D (fusionInput phases)).support,
      result.1.length = fusions ∧
      result.2.1 = ∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (labels i) ∧
      WireHasPhase (⟨0, by omega⟩ : Fin (1 + fusions))
        (∑ i : Fin fusions, fusionSign (result.1[i.val]?.getD false) (phases i)) result.2.2 := by
  classical
  let wires := Function.Embedding.refl (Fin (1 + fusions))
  let outside : Density (OutsideWires wires) := Density.basis (fun _ => false)
  have hd : (((fusionInput phases).tensor outside).reindex (splitEquiv wires)) = fusionInput phases := by
    apply Subtype.ext
    ext x y
    change (fusionInput phases).val x y * outside.val (fun j => x j.val) (fun j => y j.val) = _
    have eq (z : QWord (1 + fusions)) : (fun j : {j : Fin (1 + fusions) // ¬∃ i, wires i = j} =>
        z j.val) = (fun _ => false) := by
      funext j
      exact (j.property ⟨j.val, rfl⟩).elim
    rw [eq x, eq y]
    simp [outside, LevelledHE.Sanity.P2.Quantum.basis_entry]
  have h := placedFusion_support D wires outside labels phases
  dsimp only at h
  rw [hd] at h
  exact h

end LevelledHE.Lib.GTransition

end
