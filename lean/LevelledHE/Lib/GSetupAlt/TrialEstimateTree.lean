module

public import LevelledHE.Lib.GSetupAlt.TrialTestTree

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G P2

/-- Read one signed test mean with the specified constant and test type. -/
def trialMeanTree (b constant : ℕ) (sine : Bool) : TrialTestTree ℚ := do
  let total ← (List.range (trialRepetitions b)).foldlM (fun (total : ℤ) _ => do
    let bit ← TrialTestTree.sample constant sine
    pure (total + hadamardScore bit)) 0
  pure ((total : ℚ) / trialRepetitions b)

/-- The frozen estimator's tree of translation tests and its terminal estimate. -/
def trialEstimateTree (b order : ℕ) : TrialTestTree (ZMod order) := do
  let means ← (List.finRange (b + 1)).mapM fun i => do
    let constant := 2 ^ i.val % order
    let cosine ← trialMeanTree b constant false
    let sine ← trialMeanTree b constant true
    pure (cosine, sine)
  pure (estimateLabel b order fun i => means[i.val]?.getD (0, 0))

namespace TrialTestTree

private theorem toProgram_map {A B : Type} (b order width : ℕ) (f : A → B) (t : TrialTestTree A) :
    (f <$> t).toProgram b order width = f <$> t.toProgram b order width := by
  change (t.bind (fun a => .done (f a))).toProgram b order width =
    (t.toProgram b order width).bind (fun a => .done (f a))
  rw [toProgram_bind]
  rfl

private theorem toProgram_foldlM {A X : Type} (b order width : ℕ) (f : A → X → TrialTestTree A)
    (xs : List X) (initial : A) :
    (xs.foldlM f initial).toProgram b order width =
      xs.foldlM (fun a x => (f a x).toProgram b order width) initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    change ((f initial x).bind (fun s => xs.foldlM f s)).toProgram b order width =
      ((f initial x).toProgram b order width).bind (fun s =>
        xs.foldlM (fun a x => (f a x).toProgram b order width) s)
    simp only [toProgram_bind, ih]

private theorem toProgram_mapM {A X : Type} (b order width : ℕ) (f : X → TrialTestTree A)
    (xs : List X) :
    (xs.mapM f).toProgram b order width = xs.mapM (fun x => (f x).toProgram b order width) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    change ((f x).bind fun a => List.cons a <$> xs.mapM f).toProgram b order width =
      ((f x).toProgram b order width).bind fun a =>
        List.cons a <$> xs.mapM (fun x => (f x).toProgram b order width)
    simp only [toProgram_bind, toProgram_map, ih]

end TrialTestTree

theorem trialMeanTree_toProgram (b order width constant : ℕ) (sine : Bool) :
    (trialMeanTree b constant sine).toProgram b order width =
      G.trialMean b order width constant sine := by
  let score (total : ℤ) (_ : ℕ) := (TrialTestTree.sample constant sine).bind
    (fun bit => TrialTestTree.done (total + hadamardScore bit))
  change (((List.range (trialRepetitions b)).foldlM score 0).bind fun total =>
    TrialTestTree.done ((total : ℚ) / trialRepetitions b)).toProgram b order width = _
  rw [TrialTestTree.toProgram_bind, TrialTestTree.toProgram_foldlM]
  have hs (total : ℤ) (i : ℕ) :
      (score total i).toProgram b order width =
        (G.hadamardTest b order width constant sine).bind
          (fun bit => P2.Program.done (total + hadamardScore bit)) := by
    change ((TrialTestTree.sample constant sine).bind (fun bit =>
      TrialTestTree.done (total + hadamardScore bit))).toProgram b order width = _
    rw [TrialTestTree.toProgram_bind, TrialTestTree.toProgram_sample]
    rfl
  simp only [hs, TrialTestTree.toProgram]
  rfl

/-- Compiling the tree reproduces the original program through its estimate output. -/
theorem trialEstimateTree_toProgram (b order width : ℕ) :
    (trialEstimateTree b order).toProgram b order width = G.trialEstimateProgram b order width := by
  let average (i : Fin (b + 1)) : TrialTestTree (ℚ × ℚ) :=
    let constant := 2 ^ i.val % order
    (trialMeanTree b constant false).bind (fun c =>
      (trialMeanTree b constant true).bind (fun s => TrialTestTree.done (c, s)))
  change (((List.finRange (b + 1)).mapM average).bind fun means =>
    TrialTestTree.done (estimateLabel b order fun i => means[i.val]?.getD (0, 0))).toProgram
      b order width = _
  rw [TrialTestTree.toProgram_bind, TrialTestTree.toProgram_mapM]
  have hm (i : Fin (b + 1)) :
      (average i).toProgram b order width = (do
        let constant := 2 ^ i.val % order
        let cosine ← G.trialMean b order width constant false
        let sine ← G.trialMean b order width constant true
        pure (cosine, sine)) := by
    simp only [average, TrialTestTree.toProgram_bind, trialMeanTree_toProgram, TrialTestTree.toProgram]
    rfl
  simp only [hm, TrialTestTree.toProgram]
  rfl

end LevelledHE.Lib.GSetupAlt

end
