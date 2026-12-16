module

public import LevelledHE.Lib.Efficiency.Timing
public import CslibFrontier.Computability.Probabilistic.Time.Capture

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM

variable {ι α β γ : Type}
variable {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
variable {S : ι → Set α} {U : ι → Set β}
variable {prepare : α → β} {program : β → ProbComp γ}
variable {prepBudget : ι → α → ℕ} {progBudget : ι → β → ℕ} {laterBudget : ι → α → ℕ}

theorem timedOn_preprocess (hPrepare : DetTimedOn input middle prepare S prepBudget)
    (hProgram : TimedOn middle output program U progBudget)
    (hArgs : ∀ i a, a ∈ S i → prepare a ∈ U i ∧ progBudget i (prepare a) ≤ laterBudget i a) :
    TimedOn input output (fun a => program (prepare a)) S
      (fun i a => 2 * prepBudget i a + laterBudget i a + 4) := by
  obtain ⟨tp, sp, hp, hpBound⟩ := hPrepare
  obtain ⟨tr, hr, hrBound⟩ := hProgram
  exact ⟨_, hr.preprocess hp, fun i a ha => Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left _ (hpBound i a ha))
      ((hrBound i (prepare a) (hArgs i a ha).1).trans (hArgs i a ha).2)) _⟩

private theorem finite_support_eval {A : Type} (p : ProbComp A) : (ProbComp.eval p).support.Finite := by
  rw [ProbComp.support_eval]
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

theorem timedOn_length_le {P : α → ProbComp β} {budget : ι → α → ℕ}
    (h : TimedOn input middle P S budget) (i : ι) (a : α) (ha : a ∈ S i)
    (b : β) (hb : b ∈ (ProbComp.eval (P a)).support) : (middle b).length ≤ budget i a := by
  obtain ⟨t, ht, hbound⟩ := h
  exact (ht.length_le a hb).trans (hbound i a ha)

theorem timedOn_bind_with {V : ι → Set (α × β)} {first : α → ProbComp β}
    {second : α → β → ProbComp γ} {p : ι → α → ℕ} {q : ι → α × β → ℕ}
    {r : ι → α → ℕ} (hf : TimedOn input middle first S p)
    (hg : TimedOn (encProd input middle) output (fun x => second x.1 x.2) V q)
    (hArgs : ∀ i a, a ∈ S i → ∀ b ∈ (ProbComp.eval (first a)).support,
      (a, b) ∈ V i ∧ q i (a, b) ≤ r i a) :
    ∃ c : ℕ, TimedOn input output (fun a => do let b ← first a; second a b) S
      (fun i a => c * ((input a).length + 1) + 2 * p i a + r i a + 4) := by
  classical
  obtain ⟨tf, hf, hpf⟩ := hf
  obtain ⟨tg, hg, hqg⟩ := hg
  obtain ⟨c, hbind⟩ := ComputesInTimeOn.bind_with (input := input)
  let cap (a : α) := (finite_support_eval (first a)).toFinset.sup (fun b => tg (a, b))
  have hmax (a : α) (b : β) (hb : b ∈ (ProbComp.eval (first a)).support) : tg (a, b) ≤ cap a :=
    Finset.le_sup (f := fun b => tg (a, b)) ((finite_support_eval (first a)).mem_toFinset.mpr hb)
  have hcap (i : ι) (a : α) (ha : a ∈ S i) : cap a ≤ r i a := by
    apply Finset.sup_le
    intro b hb
    have h := hArgs i a ha b ((finite_support_eval (first a)).mem_toFinset.mp hb)
    exact (hqg i (a, b) h.1).trans h.2
  exact ⟨c, _, hbind hf hg hmax, fun i a ha => Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hpf i a ha)) _)
      (hcap i a ha)) _⟩

theorem timedOn_map_with {V : ι → Set (α × β)} {first : α → ProbComp β}
    {finish : α → β → γ} {p : ι → α → ℕ} {q : ι → α × β → ℕ}
    {r : ι → α → ℕ} (hf : TimedOn input middle first S p)
    (hg : DetTimedOn (encProd input middle) output (fun x => finish x.1 x.2) V q)
    (hArgs : ∀ i a, a ∈ S i → ∀ b ∈ (ProbComp.eval (first a)).support,
      (a, b) ∈ V i ∧ q i (a, b) ≤ r i a) :
    ∃ c : ℕ, TimedOn input output (fun a => finish a <$> first a) S
      (fun i a => c * ((input a).length + 1) + 2 * p i a + r i a + 4) := by
  obtain ⟨t, space, hm, hBound⟩ := hg
  have hFinish : TimedOn (encProd input middle) output
      (fun x => pure (finish x.1 x.2)) V q := ⟨t, hm.computesInTimeOn, hBound⟩
  simpa only [bind_pure_comp] using timedOn_bind_with (second := fun a b => pure (finish a b)) hf hFinish hArgs

end LevelledHE.Lib.GLevelled
end
