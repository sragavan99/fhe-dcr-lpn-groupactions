module

public import LevelledHE.Lib.GCycle.Conditioning

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Cslib.Probability
open Lib.GCycle

variable {Stage Index Trace Score : Type}

/-- The finite process that appends each new stage to the history seen by the next step. -/
noncomputable def appendStageFold (step : List Stage → Index → PMF Stage)
    (indices : List Index) (prior : List Stage) : PMF (List Stage) :=
  indices.foldlM (fun prior i => (step prior i).map (fun a => prior ++ [a])) prior

theorem appendStageFold_support (step : List Stage → Index → PMF Stage)
    (indices : List Index) (prior out : List Stage) (h : out ∈ (appendStageFold step indices prior).support) :
    prior.IsPrefix out ∧ out.length = prior.length + indices.length := by
  induction indices generalizing prior with
  | nil =>
    have he : out = prior := (PMF.mem_support_pure_iff _ _).mp h
    subst out
    exact ⟨⟨[], List.append_nil _⟩, rfl⟩
  | cons i is ih =>
    change out ∈ (((step prior i).map (prior ++ [·])).bind (appendStageFold step is)).support at h
    obtain ⟨next, hn, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hn
    obtain ⟨hp, hl⟩ := ih (prior ++ [a]) hf
    refine ⟨List.IsPrefix.trans ⟨[a], rfl⟩ hp, ?_⟩
    rw [hl, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem appendStageFold_support_forall (step : List Stage → Index → PMF Stage)
    (indices : List Index) (prior out : List Stage) (property : Stage → Prop)
    (hprior : ∀ a ∈ prior, property a)
    (hstep : ∀ prior i, ∀ a ∈ (step prior i).support, property a)
    (h : out ∈ (appendStageFold step indices prior).support) :
    ∀ a ∈ out, property a := by
  induction indices generalizing prior with
  | nil =>
    have he : out = prior := (PMF.mem_support_pure_iff _ _).mp h
    simpa only [he] using hprior
  | cons i is ih =>
    change out ∈ (((step prior i).map (prior ++ [·])).bind (appendStageFold step is)).support at h
    obtain ⟨next, hn, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hn
    refine ih (prior ++ [a]) ?_ hf
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hprior x hx
    · rw [List.mem_singleton] at hx
      exact hx ▸ hstep prior i a ha

theorem appendStageFold_split (step : List Stage → Index → PMF Stage)
    (is : List Index) (u : Fin is.length) :
    appendStageFold step is [] = (appendStageFold step (is.take u.val) []).bind (fun prior =>
      (step prior is[u.val]).bind (fun a => appendStageFold step (is.drop (u.val + 1)) (prior ++ [a]))) := by
  conv_lhs => rw [← List.take_append_drop u.val is, List.drop_eq_getElem_cons u.isLt]
  simp only [appendStageFold, List.foldlM_append, List.foldlM_cons, Bind.bind, PMF.bind_map]
  rfl

/-- Extract a supported past, the next stage, and the remainder of a supported full run. -/
theorem appendStageFold_decompose_support (step : List Stage → Index → PMF Stage)
    (is : List Index) (u : Fin is.length) (out : List Stage)
    (h : out ∈ (appendStageFold step is []).support) :
    ∃ prior ∈ (appendStageFold step (is.take u.val) []).support,
      ∃ a ∈ (step prior is[u.val]).support, ∃ suffix, prior ++ a :: suffix = out := by
  rw [appendStageFold_split step is u] at h
  obtain ⟨prior, hprior, hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨a, ha, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp hnext
  obtain ⟨⟨suffix, hs⟩, _⟩ := appendStageFold_support step _ (prior ++ [a]) out ht
  exact ⟨prior, hprior, a, ha, suffix, by simpa only [List.append_assoc, List.singleton_append] using hs⟩

private theorem filter_singleton_eq_pure {α : Type} (law : PMF α) (a : α)
    (ha : a ∈ law.support) :
    law.filter {a} ⟨a, rfl, ha⟩ = PMF.pure a := by
  classical
  have hsupport : (law.filter {a} ⟨a, rfl, ha⟩).support ⊆ {a} := by
    intro x hx
    exact ((PMF.mem_support_filter_iff _).mp hx).1
  have hmass := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsupport
  rw [PMF.toOuterMeasure_apply_singleton] at hmass
  ext x
  by_cases hx : x = a
  · subst x
    rw [hmass, PMF.pure_apply_self]
  · rw [PMF.filter_apply_eq_zero_of_notMem _ (show x ∉ ({a} : Set α) from hx),
      PMF.pure_apply_of_ne a x hx]

/-- If the observation specifies the past exactly, the current output is governed by the
standalone kernel at that past. The suffix can depend on the current output. -/
theorem appendStageFold_condition_step (step : List Stage → Index → PMF Stage)
    (is : List Index) (u : Fin is.length)
    (trace : List Stage → Trace) (result : Trace → Score) (project : Stage → Score)
    (past : List Stage) (hprefix : past ∈ (appendStageFold step (is.take u.val) []).support)
    (event : Set Trace) (hevent : ∃ r ∈ event, r ∈ ((appendStageFold step is []).map trace).support)
    (hidentify : ∀ prior ∈ (appendStageFold step (is.take u.val) []).support,
      ∀ a ∈ (step prior is[u.val]).support, ∀ suffix,
        trace (prior ++ a :: suffix) ∈ event ↔ prior = past)
    (hproject : ∀ a ∈ (step past is[u.val]).support, ∀ suffix,
      result (trace (past ++ a :: suffix)) = project a) :
    (((appendStageFold step is []).map trace).filter event hevent).map result =
      (step past is[u.val]).map project := by
  let μ := appendStageFold step (is.take u.val) []
  let next (prior : List Stage) (a : Stage) :=
    appendStageFold step (is.drop (u.val + 1)) (prior ++ [a])
  let kernel (prior : List Stage) := (step prior is[u.val]).bind (fun a => (next prior a).map trace)
  have hsplit : (appendStageFold step is []).map trace = μ.bind kernel := by
    rw [appendStageFold_split step is u, PMF.map_bind]
    simp only [kernel, μ, next, PMF.map_bind]
  have he' : ∃ r ∈ event, r ∈ (μ.bind kernel).support := hsplit ▸ hevent
  have hkernel : ∀ prior ∈ μ.support, ∀ r ∈ (kernel prior).support, r ∈ event ↔ prior ∈ ({past} : Set (List Stage)) := by
    intro prior hprior r hr
    obtain ⟨a, ha, hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨out, hout, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
    obtain ⟨⟨suffix, hs⟩, _⟩ := appendStageFold_support step _ (prior ++ [a]) out hout
    rw [← hs, List.append_assoc, List.singleton_append]
    exact hidentify prior hprior a ha suffix
  have hfiltered := filter_bind_of_support μ kernel {past} event ⟨past, rfl, hprefix⟩ he' hkernel
  rw [filter_law_congr hsplit event hevent he', hfiltered, filter_singleton_eq_pure μ past hprefix,
    PMF.pure_bind]
  unfold kernel
  rw [PMF.map_bind]
  conv_rhs => rw [PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  rw [PMF.map_comp]
  have hcomp : (next past a).map (result ∘ trace) =
      (next past a).map (Function.const (List Stage) (project a)) := by
    apply Probability.PMF.map_congr_on_support
    intro out hout
    obtain ⟨⟨suffix, hs⟩, _⟩ := appendStageFold_support step _ (past ++ [a]) out hout
    rw [← hs, List.append_assoc, List.singleton_append]
    exact hproject a ha suffix
  rw [hcomp, PMF.map_const]
  rfl


end LevelledHE.Lib.GLevelled
end
