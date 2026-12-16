module

public import LevelledHE.Lib.GRead.BasisLaw
public import LevelledHE.Lib.GRead.LaneComposition
public import LevelledHE.Lib.Samplers.Retry
public import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.Samplers Cslib Cslib.Probability Cslib.Quantum
open P2 (QWord blockWires wordNat)
open scoped ENNReal

variable {b width : ℕ} (ideal : Gate (b + width + width)) (s : FixedSchedule b width)

/-- The classical sampler implemented by the lane's capped fair-word rejection. -/
noncomputable def residueDrawSampler (b prime : ℕ) : CappedSampler ℕ where
  attempt := fairNumber (Nat.clog 2 prime)
  good := fun x => x < prime
  decGood := inferInstance
  cap := b ^ 2

private theorem eval_fairNumber_eq (n : ℕ) :
    ProbComp.eval (fairNumber n) = (PMF.uniformOfFintype (QWord n)).map wordNat := by
  simp only [fairNumber, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  congr 1
  funext x
  exact Sanity.Samplers.natOfBits_ofFn x

private theorem disjoint_blocks {blocks size : ℕ} {i j : Fin blocks} (h : i ≠ j) :
    Disjoint (Set.range (blockWires (size := size) i)) (Set.range (blockWires (size := size) j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨lo, rfl⟩ ⟨hi, hh⟩
  exact h (congrArg Prod.fst (finProdFinEquiv.injective hh)).symm

private theorem laneDrawProgram_basisLaw_fold (prime : ℕ) (slots : List (Fin (b ^ 2)))
    (hn : slots.Nodup) :
    HasBasisLaw ideal s
      (slots.foldr (fun slot later => do
        let bits ← P2.fairWord (blockWires (size := Nat.clog 2 prime) slot)
        let draw := wordNat bits
        if draw < prime then pure (some draw) else later) (pure none))
      {i | ∃ slot ∈ slots, i ∈ Set.range (blockWires (size := Nat.clog 2 prime) slot)}
      (ProbComp.eval (OracleComp.retry (fun x => x < prime) (fairNumber (Nat.clog 2 prime)) slots.length)) := by
  induction slots with
  | nil =>
    have he : {i : Fin (b ^ 2 * Nat.clog 2 prime) | ∃ slot ∈ ([] : List (Fin (b ^ 2))),
        i ∈ Set.range (blockWires (size := Nat.clog 2 prime) slot)} = ∅ := by
      ext i
      simp
    rw [he, List.foldr_nil, List.length_nil, OracleComp.retry_zero, ProbComp.eval_pure]
    exact HasBasisLaw.pure none
  | cons slot tail ih =>
    let rest : P2.Program b width (b ^ 2 * Nat.clog 2 prime) (Option ℕ) := tail.foldr (fun slot later => do
      let bits ← P2.fairWord (blockWires (size := Nat.clog 2 prime) slot)
      let draw := wordNat bits
      if draw < prime then pure (some draw) else later) (pure none)
    let used : Set (Fin (b ^ 2 * Nat.clog 2 prime)) :=
      {i | ∃ slot ∈ tail, i ∈ Set.range (blockWires (size := Nat.clog 2 prime) slot)}
    let restLaw := ProbComp.eval (OracleComp.retry (fun x => x < prime)
      (fairNumber (Nat.clog 2 prime)) tail.length)
    have hrest := ih (List.nodup_cons.mp hn).2
    have hd : Disjoint (Set.range (blockWires (size := Nat.clog 2 prime) slot)) used := by
      rw [Set.disjoint_left]
      rintro i hi ⟨j, hj, hji⟩
      exact Set.disjoint_left.mp (disjoint_blocks (fun h : slot = j => (List.nodup_cons.mp hn).1 (h.symm ▸ hj))) hi hji
    have hcont (bits : QWord (Nat.clog 2 prime)) :
        HasBasisLaw ideal s
          (if wordNat bits < prime then (.done (some (wordNat bits)) : P2.Program b width _ _) else rest) used
          (if wordNat bits < prime then PMF.pure (some (wordNat bits)) else restLaw) := by
      split
      · exact HasBasisLaw.mono (HasBasisLaw.pure _) (Set.empty_subset _)
      · exact hrest
    have h := (HasBasisLaw.fairWord (ideal := ideal) (s := s) (blockWires slot)).bind hcont hd
    rw [List.foldr_cons, List.length_cons, OracleComp.retry_succ, ProbComp.eval_bind, eval_fairNumber_eq,
      PMF.bind_map]
    convert h using 1
    · ext i
      constructor
      · rintro ⟨j, hj, hij⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hij
        · exact Or.inr ⟨j, hj, hij⟩
      · rintro (hi | ⟨j, hj, hij⟩)
        · exact ⟨slot, List.mem_cons_self, hi⟩
        · exact ⟨j, List.mem_cons_of_mem slot hj, hij⟩
    · apply congrArg (PMF.bind _)
      funext bits
      dsimp only [Function.comp_apply]
      split <;> rfl

/-- The physical rejection program has exactly the classical capped residue law. -/
theorem laneDrawProgram_basisLaw (prime : ℕ) :
    HasBasisLaw ideal s (laneDrawProgram b width prime) Set.univ
      (ProbComp.eval (residueDrawSampler b prime).run) := by
  have h := laneDrawProgram_basisLaw_fold ideal s prime (List.finRange (b ^ 2)) (List.nodup_finRange _)
  unfold laneDrawProgram
  simp only [List.length_finRange] at h
  exact (HasBasisLaw.mono h (Set.subset_univ _) : HasBasisLaw ideal s _ _ _)

/-- Add one row when its draw succeeds, and stop on the first exhausted draw. -/
noncomputable def consDraw {A : Type} (head : PMF (Option A)) (tail : PMF (Option (List A))) :
    PMF (Option (List A)) :=
  head.bind fun
    | none => PMF.pure none
    | some a => tail.map (Option.map (a :: ·))

/-- The law of a list of independent capped samples, failing if any sample exhausts. -/
noncomputable def repeatedDraws {A : Type} (draw : PMF (Option A)) : ℕ → PMF (Option (List A))
  | 0 => PMF.pure (some [])
  | n + 1 => consDraw draw (repeatedDraws draw n)

private theorem HasBasisLaw.map_result {n : ℕ} {A B : Type} {prog : P2.Program b width n A}
    {wires : Set (Fin n)} {law : PMF A} (h : HasBasisLaw ideal s prog wires law) (f : A → B) :
    HasBasisLaw ideal s (f <$> prog) wires (law.map f) := by
  have h' := h.bind (second := ∅) (fun a => HasBasisLaw.pure (f a)) (by simp : Disjoint wires ∅)
  change HasBasisLaw ideal s (prog.bind (fun a => .done (f a))) wires
    (law.bind (fun a => PMF.pure (f a)))
  simpa only [Set.union_empty] using h'

private theorem laneTableProgram_basisLaw_fold (prime : ℕ) (rows : List (Fin prime)) (hn : rows.Nodup) :
    HasBasisLaw ideal s
      (rows.foldr (fun row later => do
        match ← (laneDrawProgram b width prime).rewire (blockWires row) with
        | none => pure none
        | some draw => Option.map (draw :: ·) <$> later) (pure (some [])))
      {i | ∃ row ∈ rows, i ∈ Set.range (blockWires (size := laneDrawQubits b prime) row)}
      (repeatedDraws (ProbComp.eval (residueDrawSampler b prime).run) rows.length) := by
  induction rows with
  | nil =>
    have he : {i : Fin (prime * laneDrawQubits b prime) | ∃ row ∈ ([] : List (Fin prime)),
        i ∈ Set.range (blockWires (size := laneDrawQubits b prime) row)} = ∅ := by
      ext i
      simp
    rw [he, List.foldr_nil, List.length_nil, repeatedDraws]
    exact HasBasisLaw.pure (some [])
  | cons row tail ih =>
    let rest := tail.foldr (fun row later => do
      match ← (laneDrawProgram b width prime).rewire (blockWires row) with
      | none => pure none
      | some draw => Option.map (draw :: ·) <$> later) (pure (some []))
    let used : Set (Fin (prime * laneDrawQubits b prime)) :=
      {i | ∃ j ∈ tail, i ∈ Set.range (blockWires (size := laneDrawQubits b prime) j)}
    let restLaw := repeatedDraws (ProbComp.eval (residueDrawSampler b prime).run) tail.length
    have hrest := ih (List.nodup_cons.mp hn).2
    have hd : Disjoint (Set.range (blockWires (size := laneDrawQubits b prime) row)) used := by
      rw [Set.disjoint_left]
      rintro i hi ⟨j, hj, hji⟩
      exact Set.disjoint_left.mp (disjoint_blocks (fun h : row = j => (List.nodup_cons.mp hn).1 (h.symm ▸ hj))) hi hji
    have hcont (draw : Option ℕ) : HasBasisLaw ideal s
        (match draw with
        | none => pure none
        | some x => Option.map (x :: ·) <$> rest) used
        (match draw with
        | none => PMF.pure none
        | some x => restLaw.map (Option.map (x :: ·))) := by
      cases draw with
      | none => exact HasBasisLaw.mono (HasBasisLaw.pure _) (Set.empty_subset _)
      | some x => exact HasBasisLaw.map_result ideal s hrest (Option.map (x :: ·))
    have hp := (laneDrawProgram_basisLaw ideal s prime).rewire (blockWires row)
    rw [Set.image_univ] at hp
    have h := hp.bind hcont hd
    rw [List.foldr_cons, List.length_cons, repeatedDraws, consDraw]
    convert h using 1
    · ext i
      constructor
      · rintro ⟨j, hj, hij⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hij
        · exact Or.inr ⟨j, hj, hij⟩
      · rintro (hi | ⟨j, hj, hij⟩)
        · exact ⟨row, List.mem_cons_self, hi⟩
        · exact ⟨j, List.mem_cons_of_mem row hj, hij⟩
    · apply congrArg (PMF.bind _)
      funext result
      cases result <;> rfl

theorem laneTableProgram_basisLaw (prime : ℕ) :
    HasBasisLaw ideal s (laneTableProgram b width prime) Set.univ
      (repeatedDraws (ProbComp.eval (residueDrawSampler b prime).run) prime) := by
  have h := laneTableProgram_basisLaw_fold ideal s prime (List.finRange prime) (List.nodup_finRange _)
  unfold laneTableProgram
  simp only [List.length_finRange] at h
  exact (HasBasisLaw.mono h (Set.subset_univ _) : HasBasisLaw ideal s _ _ _)

/-- The table draws in public prime order, with a supplied residue law for each prime. -/
noncomputable def tableDrawLaw (draw : ℕ → PMF (Option ℕ)) : List ℕ → PMF (Option (List (List ℕ)))
  | [] => PMF.pure (some [])
  | prime :: rest => consDraw (repeatedDraws (draw prime) prime) (tableDrawLaw draw rest)

theorem laneTablesProgram_basisLaw (primes : List ℕ) :
    HasBasisLaw ideal s (laneTablesProgram b width primes) Set.univ
      (tableDrawLaw (fun prime => ProbComp.eval (residueDrawSampler b prime).run) primes) := by
  induction primes with
  | nil =>
    exact HasBasisLaw.mono (HasBasisLaw.pure _) (Set.empty_subset _)
  | cons prime rest ih =>
    let L := prime * laneDrawQubits b prime
    let R := laneTablesQubits b rest
    let first : Fin L ↪ Fin (L + R) := Fin.castAddEmb R
    let later : Fin R ↪ Fin (L + R) := Fin.natAddEmb L
    have hd : Disjoint (Set.range first) (Set.range later) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact castAdd_ne_natAdd i j hj.symm
    unfold laneTablesProgram tableDrawLaw consDraw
    have hp := (laneTableProgram_basisLaw ideal s prime).rewire first
    have hn := ih.rewire later
    rw [Set.image_univ] at hp hn
    apply HasBasisLaw.mono (hm := Set.subset_univ _) (hp.bind (second := Set.range later) ?_ hd)
    intro result
    cases result with
    | none => exact HasBasisLaw.mono (HasBasisLaw.pure _) (Set.empty_subset _)
    | some draws => exact HasBasisLaw.map_result ideal s hn (Option.map (draws :: ·))

end LevelledHE.Lib.GRead

end
