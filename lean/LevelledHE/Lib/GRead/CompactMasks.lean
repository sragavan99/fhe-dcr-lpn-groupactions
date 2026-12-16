module

public import LevelledHE.Lib.GRead.TruthTable
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Copy the odd entries' indices from the table at `base` to the output at `output`. -/
structure CompactArgs where
  base : ℕ
  output : ℕ
  size : ℕ

word_enc_structure encCompactArgs : CompactArgs where
  base : wordWords,
  output : wordWords,
  size : wordWords

instance : WordEncoding CompactArgs := ⟨3, encCompactArgs⟩

def compactMasksStep (a : CompactArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (d, (mask, count)) := a
  let value ← Memory.read (d.base + mask)
  if value % 2 = 1 then
    Memory.write (d.output + 1 + count) mask
    pure (mask + 1, count + 1)
  else
    pure (mask + 1, count)

def CompactMasksStepSafe (w : ℕ) (a : CompactArgs × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let (d, (mask, count)) := a
  Fits w 2 ∧ Fits w (d.base + mask) ∧ Fits w (mask + 1) ∧
    Fits w (d.output + 1 + count) ∧ Fits w (count + 1)

private theorem compactMasksStep_realizes :
    Realizes .exact compactMasksStep WordEncoding.encode WordEncoding.encode CompactMasksStepSafe
      (fun _ _ => 0) := by
  unfold compactMasksStep
  realize
  all_goals
    obtain ⟨htwo, hread, hmask, hwrite, hcount⟩ := h
    first | assumption | exact htwo.of_le (show 1 ≤ 2 by decide) | decide

def compactMasksProg (a : CompactArgs) : Memory.Prog ℕ := do
  let result ← iterate compactMasksStep a a.size (0, 0)
  Memory.write a.output result.2
  pure a.output

def CompactMasksSafe (w : ℕ) (a : CompactArgs) (s : Memory.State) : Prop :=
  Fits w 0 ∧ iterationSafe compactMasksStep CompactMasksStepSafe w a a.size (0, 0) s

theorem compactMasksProg_realizes :
    Realizes .exact compactMasksProg WordEncoding.encode wordWords CompactMasksSafe
      (fun a _ => a.size) := by
  unfold compactMasksProg
  realize [compactMasksStep_realizes]
  exact h.2

/-- Scanning increasing masks produces the stable filter, with its length at the output base. -/
theorem compactMasksProg_spec (a : CompactArgs) (keep : ℕ → Bool) (w : ℕ) (s : Memory.State)
    (hdisj : a.base + a.size ≤ a.output)
    (hfr : a.output + 1 + a.size ≤ s.frontier)
    (hfit : Fits w (a.output + 1 + a.size))
    (hkeep : ∀ i < a.size, s.mem (a.base + i) % 2 = 1 ↔ keep i = true) :
    let masks := (List.range a.size).filter keep
    CompactMasksSafe w a s ∧
      Memory.FramedTriple w s (compactMasksProg a) (2 * a.size + 1)
        (Set.Ico a.output (a.output + 1 + a.size)) (fun base t =>
          base = a.output ∧ t.frontier = s.frontier ∧
          t.mem base = masks.length ∧ ∀ i : Fin masks.length, t.mem (base + 1 + i.val) = masks.get i) := by
  let masks (k : ℕ) := (List.range k).filter keep
  let S := Set.Ico a.output (a.output + 1 + a.size)
  let inv (k : ℕ) (r : ℕ × ℕ) (t : Memory.State) :=
    r.1 = k ∧ r.2 = (masks k).length ∧ t.frontier = s.frontier ∧
      ∀ i : Fin (masks k).length, t.mem (a.output + 1 + i.val) = (masks k).get i
  have hlength (k : ℕ) : (masks k).length ≤ k :=
    (List.length_filter_le _ _).trans_eq List.length_range
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (body := compactMasksStep)
    (safe := CompactMasksStepSafe) (d := a) (n := a.size) (a₀ := (0, 0))
    (S := S) (c := 2) (Q := inv a.size) inv
    ⟨rfl, rfl, rfl, fun i => Fin.elim0 i⟩ (fun k hk ⟨j, count⟩ t ⟨hj, hc, ht, hprefix⟩ hframe => by
      dsimp only at hj hc
      subst j count
      have hck := hlength k
      have hsrc : a.base + k < t.frontier := by omega
      have hread := hframe.mem_eq_of_not_mem (a := a.base + k) (by omega)
        (by simp only [S, Set.mem_Ico]; omega)
      have hdst : a.output + 1 + (masks k).length < t.frontier := by omega
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
        hfit.of_le (by omega), hfit.of_le (by omega)⟩, ?_⟩
      change Memory.FramedTriple w t (Memory.read (a.base + k) >>= fun value =>
        if value % 2 = 1 then do
          Memory.write (a.output + 1 + (masks k).length) k
          pure (k + 1, (masks k).length + 1)
        else pure (k + 1, (masks k).length)) (1 + 1) S (inv (k + 1))
      refine Memory.FramedTriple.read_bind hsrc ?_
      rw [hread]
      by_cases h : keep k = true
      · rw [ite_eq_left ((hkeep k hk).2 h)]
        have happ : masks (k + 1) = masks k ++ [k] := by
          simp [masks, List.range_succ, h]
        refine Memory.FramedTriple.write_bind_of_mem (c := 0) hdst (hfit.of_le (by omega))
          (by simp only [S, Set.mem_Ico]; omega) (Memory.FramedTriple.pure ⟨rfl, by simp [happ], ht, ?_⟩)
        intro i
        have hi := i.isLt
        simp only [happ, List.length_append, List.length_singleton] at hi
        change Function.update t.mem (a.output + 1 + (masks k).length) k (a.output + 1 + i.val) =
          (masks (k + 1))[i.val]
        by_cases hlt : i.val < (masks k).length
        · rw [Function.update_of_ne (by omega)]
          simpa only [happ, List.getElem_append_left hlt, List.get_eq_getElem] using hprefix ⟨i.val, hlt⟩
        · have heq : i.val = (masks k).length := by omega
          rw [show a.output + 1 + i.val = a.output + 1 + (masks k).length by omega,
            Function.update_self]
          simp [happ, heq]
      · rw [ite_eq_right (fun hv => h ((hkeep k hk).1 hv))]
        have hf : keep k = false := Bool.eq_false_iff.mpr h
        have heq : masks (k + 1) = masks k := by simp [masks, List.range_succ, hf]
        refine Memory.FramedTriple.pure ⟨rfl, ?_, ht, ?_⟩
        · simp only [heq]
        · rw [heq]
          exact hprefix)
    (fun _ _ h _ => h)
  refine ⟨⟨hfit.of_le (Nat.zero_le _), hsafe⟩, ?_⟩
  unfold compactMasksProg
  refine Memory.FramedTriple.call hloop subset_rfl ?_
  intro r t ⟨_, hr, ht, hp⟩ _
  change Memory.FramedTriple w t (Memory.write a.output r.2 >>= fun _ => pure a.output) 1 S _
  have hn := hlength a.size
  rw [hr]
  refine Memory.FramedTriple.write_bind_of_mem (c := 0) (by omega) (hfit.of_le (by omega))
    (by simp only [S, Set.mem_Ico]; omega) (Memory.FramedTriple.pure ⟨rfl, ht, Function.update_self _ _ _, ?_⟩)
  intro i
  change Function.update t.mem a.output (masks a.size).length (a.output + 1 + i.val) = _
  rw [Function.update_of_ne (by omega)]
  exact hp i

end LevelledHE.Lib.GRead

end
