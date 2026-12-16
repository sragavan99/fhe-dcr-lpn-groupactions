module

public import LevelledHE.Lib.GRead.LanePlacement
public import LevelledHE.Lib.GClosed.FairWord
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.GInfra Lib.GClosed Cslib.Probability Cslib.Quantum
open P2 (Density QWord)

variable {b width n m : ℕ} {A B : Type}

/-- The law of the result and final register when the two measurement records are ignored. -/
noncomputable def runResult (ideal : Gate (b + width + width)) (s : FixedSchedule b width)
    (p : P2.Program b width n A) (ρ : Density (QWord n)) : PMF (A × Density (QWord n)) :=
  (G.Program.runJointFrom ideal s p ρ [] []).map (fun x => x.2.2)

theorem runResult_bind (ideal : Gate (b + width + width)) (s : FixedSchedule b width)
    (p : P2.Program b width n A) (next : A → P2.Program b width n B) (ρ : Density (QWord n)) :
    runResult ideal s (p.bind next) ρ =
      (runResult ideal s p ρ).bind (fun (a, σ) => runResult ideal s (next a) σ) := by
  unfold runResult
  rw [runJointFrom_bind, PMF.map_bind, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext x
  rcases x with ⟨h, r, a, σ⟩
  have hp := runJointFrom_prefix ideal s (next a) σ [] [] h r
  simp only [List.append_nil] at hp
  dsimp only [Function.comp_apply]
  rw [hp, PMF.map_comp]
  rfl

private theorem runResult_rewire_basis (ideal : Gate (b + width + width)) (s : FixedSchedule b width)
    (p : P2.Program b width n A) (wires : Fin n ↪ Fin m) (base : QWord m) :
    runResult ideal s (p.rewire wires) (Density.basis base) =
      (runResult ideal s p (Density.basis (splitEquiv wires base).1)).map
        (fun (a, σ) => (a, (σ.tensor (Density.basis (splitEquiv wires base).2)).reindex
          (splitEquiv wires))) := by
  classical
  unfold runResult
  rw [← density_basis_split wires base, runJointFrom_rewire, PMF.map_comp, PMF.map_comp]
  congr 1

variable (ideal : Gate (b + width + width)) (s : FixedSchedule b width)

/-- A classical subprogram has the given result law on its fresh wires. Its poststates are
basis states, and it leaves each wire outside the designated set at its input value. -/
def HasBasisLaw (p : P2.Program b width n A) (wires : Set (Fin n)) (law : PMF A) : Prop :=
  ∀ base : QWord n, (∀ i ∈ wires, base i = false) →
    ∃ post : PMF (A × QWord n),
      runResult ideal s p (Density.basis base) = post.map (fun (a, x) => (a, Density.basis x)) ∧
      post.map Prod.fst = law ∧
      ∀ r ∈ post.support, ∀ i ∉ wires, r.2 i = base i

namespace HasBasisLaw

variable {ideal : Gate (b + width + width)} {s : FixedSchedule b width}

theorem pure (a : A) : HasBasisLaw ideal s (.done a : P2.Program b width n A) ∅ (PMF.pure a) := by
  intro base _
  refine ⟨PMF.pure (a, base), ?_, ?_, ?_⟩
  · simp only [runResult, G.Program.runJointFrom, PMF.pure_map]
  · rw [PMF.pure_map]
  · intro r hr i _
    rw [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst r
    rfl

theorem mono {p : P2.Program b width n A} {wires more : Set (Fin n)} {law : PMF A}
    (h : HasBasisLaw ideal s p wires law) (hm : wires ⊆ more) : HasBasisLaw ideal s p more law := by
  intro base hbase
  obtain ⟨post, hrun, hout, hother⟩ := h base (fun i hi => hbase i (hm hi))
  exact ⟨post, hrun, hout, fun r hr i hi => hother r hr i (fun hw => hi (hm hw))⟩

theorem bind {p : P2.Program b width n A} {first second : Set (Fin n)} {law : PMF A}
    {next : A → P2.Program b width n B} {out : A → PMF B}
    (hp : HasBasisLaw ideal s p first law) (hn : ∀ a, HasBasisLaw ideal s (next a) second (out a))
    (hd : Disjoint first second) : HasBasisLaw ideal s (p.bind next) (first ∪ second) (law.bind out) := by
  classical
  intro base hb
  obtain ⟨post, hrun, hout, hother⟩ := hp base (fun i hi => hb i (Or.inl hi))
  have hnext (r : A × QWord n) (hr : r ∈ post.support) :
      ∃ after : PMF (B × QWord n),
        runResult ideal s (next r.1) (Density.basis r.2) =
          after.map (fun (b, x) => (b, Density.basis x)) ∧
        after.map Prod.fst = out r.1 ∧
        ∀ y ∈ after.support, ∀ i ∉ second, y.2 i = r.2 i := by
    apply hn
    intro i hi
    rw [hother r hr i (fun hf => Set.disjoint_left.mp hd hf hi)]
    exact hb i (Or.inr hi)
  choose after ha hb' hc using hnext
  let go (r : A × QWord n) : PMF (B × QWord n) :=
    if hr : r ∈ post.support then after r hr else (out r.1).map (fun b => (b, base))
  refine ⟨post.bind go, ?_, ?_, ?_⟩
  · rw [runResult_bind, hrun, PMF.bind_map, PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    rw [show go r = after r hr from dite_eq_left hr]
    exact ha r hr
  · rw [PMF.map_bind, ← hout, PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    rw [show go r = after r hr from dite_eq_left hr]
    exact hb' r hr
  · intro z hz i hi
    obtain ⟨r, hr, hrz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rw [show go r = after r hr from dite_eq_left hr] at hrz
    exact (hc r hr z hrz i (fun hs => hi (Or.inr hs))).trans (hother r hr i (fun hf => hi (Or.inl hf)))

theorem fairWord (wires : Fin m ↪ Fin n) :
    HasBasisLaw ideal s (P2.fairWord wires) (Set.range wires) (PMF.uniformOfFintype (QWord m)) := by
  intro base hb
  let μ := PMF.uniformOfFintype (QWord m)
  let post := μ.map (fun bits => (bits, writeMeasuredWord wires base bits))
  refine ⟨post, ?_, ?_, ?_⟩
  · unfold runResult post
    rw [runJointFrom_fairWord _ _ _ wires.injective _ (fun i => hb _ ⟨i, rfl⟩),
      PMF.map_comp, PMF.map_comp]
    rfl
  · rw [PMF.map_comp]
    exact PMF.map_id μ
  · intro r hr i hi
    obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact writeMeasuredWord_eq_outside wires base bits hi

theorem rewire {p : P2.Program b width n A} {used : Set (Fin n)} {law : PMF A}
    (h : HasBasisLaw ideal s p used law) (wires : Fin n ↪ Fin m) :
    HasBasisLaw ideal s (p.rewire wires) (wires '' used) law := by
  classical
  intro base hb
  let split := splitEquiv wires
  obtain ⟨post, hrun, hout, hother⟩ := h (split base).1 (fun i hi => hb _ ⟨i, hi, rfl⟩)
  let extend (q : QWord n) : QWord m := split.symm (q, (split base).2)
  let packed := post.map (fun (a, q) => (a, extend q))
  refine ⟨packed, ?_, ?_, ?_⟩
  · rw [runResult_rewire_basis, hrun, PMF.map_comp, PMF.map_comp]
    apply congrArg (PMF.map · post)
    funext r
    rcases r with ⟨a, q⟩
    simp only [Function.comp_apply, Sanity.P2.Quantum.tensor_basis, Sanity.P2.Quantum.reindex_basis,
      extend, split]
  · rw [PMF.map_comp]
    have hfst : (Prod.fst ∘ fun (a, q) => (a, extend q)) = (Prod.fst : A × QWord n → A) := by
      funext r
      cases r
      rfl
    rwa [hfst]
  · intro r hr i hi
    obtain ⟨⟨a, q⟩, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    by_cases he : ∃ j, wires j = i
    · obtain ⟨j, rfl⟩ := he
      change split.symm (q, (split base).2) (wires j) = _
      rw [splitEquiv_symm_apply_wire]
      exact hother (a, q) hq j (fun hj => hi ⟨j, hj, rfl⟩)
    · exact splitEquiv_symm_apply_of_not wires q (split base).2 i he

theorem result {p : P2.Program b width n A} {used : Set (Fin n)} {law : PMF A}
    (h : HasBasisLaw ideal s p used law) :
    (runResult ideal s p (Density.basis (fun _ => false))).map Prod.fst = law := by
  obtain ⟨post, hrun, hout, _⟩ := h _ (fun _ _ => rfl)
  rw [hrun, PMF.map_comp]
  exact hout

end HasBasisLaw
end LevelledHE.Lib.GRead

end
