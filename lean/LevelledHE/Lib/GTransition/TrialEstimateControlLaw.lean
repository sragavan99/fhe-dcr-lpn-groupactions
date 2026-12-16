module

public import LevelledHE.Lib.GSetupAlt.TrialEstimateTree
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Probability.Product.Reindex

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G Cslib.Probability

private theorem foldScores_iid (p : PMF Bool) (xs : List ℕ) (total : ℤ) :
    xs.foldlM (m := PMF) (fun acc _ => p.bind fun bit =>
      PMF.pure (acc + hadamardScore bit)) total =
        (PMF.iid p xs.length).map (fun outcomes => total + ∑ i, hadamardScore (outcomes i)) := by
  induction xs generalizing total with
  | nil => simp [List.foldlM_nil, PMF.iid, PMF.pure_map]
  | cons x xs ih =>
    rw [List.foldlM_cons, List.length_cons, PMF.iid]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
    congr 1
    funext bit
    rw [ih, PMF.map_comp]
    congr 1
    funext outcomes
    simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

private noncomputable def scoreMean {n : ℕ} (outcomes : Fin n → Bool) : ℚ :=
  ((∑ j, hadamardScore (outcomes j) : ℤ) : ℚ) / n

private noncomputable def sampleMean (n : ℕ) (p : PMF Bool) : PMF ℚ :=
  ((List.range n).foldlM (m := PMF) (fun total _ => p.bind fun bit =>
    PMF.pure (total + hadamardScore bit)) (0 : ℤ)).map (fun (total : ℤ) => (total : ℚ) / n)

private theorem sampleMean_eq (n : ℕ) (p : PMF Bool) :
    sampleMean n p = (PMF.iid p n).map scoreMean := by
  rw [sampleMean, foldScores_iid, List.length_range, PMF.map_comp]
  congr 1
  funext outcomes
  simp only [Function.comp_apply, zero_add, scoreMean]

private theorem mapM_finRange_piFin {n : ℕ} {A : Type} (p : Fin n → PMF A) :
    (List.finRange n).mapM p = (PMF.piFin p).map List.ofFn := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, List.mapM_nil, PMF.piFin, PMF.pure_map, List.ofFn_zero]
    rfl
  | succ n ih =>
    rw [List.finRange_succ, List.mapM_cons, List.mapM_map, PMF.piFin, PMF.map_bind]
    change (p 0).bind _ = (p 0).bind _
    congr 1
    funext head
    change ((List.finRange n).mapM (fun i => p i.succ)).bind
      (fun tail => PMF.pure (head :: tail)) = _
    rw [ih, PMF.bind_map, PMF.map_comp, PMF.map]
    congr 1
    funext tail
    simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

private def boolPairEquiv (A : Type) : (Bool → A) ≃ A × A where
  toFun f := (f false, f true)
  invFun v b := if b then v.2 else v.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv v := by cases v; rfl

private theorem pi_bool_pair {A : Type} [Finite A] (p : Bool → PMF A) :
    (PMF.pi p).map (boolPairEquiv A) = (p false).bind fun x => (p true).map (x, ·) := by
  ext ⟨x, y⟩
  rw [PMF.map_equiv_apply, PMF.pi_apply, Fintype.prod_bool,
    PMF.bind_map_apply_eq_of_unique _ (a₀ := x) (b₀ := y) rfl
      (fun a _ b _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)]
  simp [boolPairEquiv, mul_comm]

private noncomputable def sampleMeansAt (n : ℕ) (p : Bool → PMF Bool) : PMF (ℚ × ℚ) :=
  (sampleMean n (p false)).bind fun c => (sampleMean n (p true)).map (c, ·)

private theorem sampleMeansAt_eq (n : ℕ) (p : Bool → PMF Bool) :
    sampleMeansAt n p = (PMF.pi (fun t => PMF.iid (p t) n)).map (fun scores =>
      (scoreMean (scores false), scoreMean (scores true))) := by
  rw [sampleMeansAt, sampleMean_eq, sampleMean_eq, PMF.bind_map]
  rw [show (fun scores : Bool → Fin n → Bool => (scoreMean (scores false), scoreMean (scores true))) =
      (fun z : (Fin n → Bool) × (Fin n → Bool) => (scoreMean z.1, scoreMean z.2)) ∘
        boolPairEquiv (Fin n → Bool) from rfl, ← PMF.map_comp, pi_bool_pair, PMF.map_bind]
  congr 1
  funext scores
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

private noncomputable def sampleEstimate (b : ℕ) {order : ℕ} (label : ZMod order) : PMF (ZMod order) :=
  ((List.finRange (b + 1)).mapM fun i => sampleMeansAt (trialRepetitions b)
    (fun sine => labelTestLaw (labelTurns label i.val) sine)).map fun means =>
      estimateLabel b order fun i => means[i.val]?.getD (0, 0)

set_option maxHeartbeats 1500000 in
private theorem sampleEstimate_eq (b : ℕ) {order : ℕ} (label : ZMod order) :
    sampleEstimate b label = labelEstimateLaw b label := by
  let p (key : Fin (b + 1) × Bool) := PMF.iid (labelTestLaw (labelTurns label key.1.val) key.2)
    (trialRepetitions b)
  let meansAt (f : Bool → Fin (trialRepetitions b) → Bool) :=
    (scoreMean (f false), scoreMean (f true))
  let score (means : List (ℚ × ℚ)) := estimateLabel b order fun i => means[i.val]?.getD (0, 0)
  unfold sampleEstimate
  rw [mapM_finRange_piFin, PMF.map_comp]
  change (PMF.piFin (fun i => sampleMeansAt (trialRepetitions b)
    (fun t => labelTestLaw (labelTurns label i.val) t))).map (score ∘ List.ofFn) = _
  simp_rw [sampleMeansAt_eq]
  change (PMF.piFin (fun i => (PMF.pi fun t => p (i, t)).map meansAt)).map (score ∘ List.ofFn) = _
  rw [PMF.piFin_map, PMF.piFin_eq_pi, ← PMF.pi_map_curry p, PMF.map_comp, PMF.map_comp]
  change (PMF.pi p).map _ = (PMF.pi p).map _
  congr 1
  funext outcomes
  simp only [Function.comp_apply, score]
  congr 1
  funext i
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, meansAt, Function.curry, scoreMean]

open GSetupAlt (TrialTestTree trialMeanTree trialEstimateTree)
open P2 (groupTurns)

private theorem classicalLaw_foldlM {A X : Type} {order : ℕ} (label : ZMod order)
    (f : A → X → TrialTestTree A) (xs : List X) (initial : A) :
    (xs.foldlM f initial).classicalLaw label =
      xs.foldlM (fun a x => (f a x).classicalLaw label) initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    change ((f initial x).bind (fun s => xs.foldlM f s)).classicalLaw label =
      ((f initial x).classicalLaw label).bind (fun s =>
        xs.foldlM (fun a x => (f a x).classicalLaw label) s)
    simp only [TrialTestTree.classicalLaw_bind, ih]

private theorem classicalLaw_map {A B : Type} {order : ℕ} (label : ZMod order)
    (f : A → B) (t : TrialTestTree A) :
    (f <$> t).classicalLaw label = (t.classicalLaw label).map f := by
  change (t.bind (fun a => .done (f a))).classicalLaw label = _
  rw [TrialTestTree.classicalLaw_bind]
  rfl

private theorem classicalLaw_mapM {A X : Type} {order : ℕ} (label : ZMod order)
    (f : X → TrialTestTree A) (xs : List X) :
    (xs.mapM f).classicalLaw label = xs.mapM (fun x => (f x).classicalLaw label) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    change ((f x).bind fun a => List.cons a <$> xs.mapM f).classicalLaw label =
      ((f x).classicalLaw label).bind fun a =>
        (xs.mapM (fun x => (f x).classicalLaw label)).map (List.cons a)
    simp only [TrialTestTree.classicalLaw_bind, classicalLaw_map, ih]

private theorem trialMeanTree_classicalLaw (b constant : ℕ) {order : ℕ}
    (label : ZMod order) (sine : Bool) :
    (trialMeanTree b constant sine).classicalLaw label =
      sampleMean (trialRepetitions b) (labelTestLaw (groupTurns (label * (constant : ZMod order))) sine) := by
  let score (total : ℤ) (_ : ℕ) := (TrialTestTree.sample constant sine).bind
    (fun bit => TrialTestTree.done (total + hadamardScore bit))
  change (((List.range (trialRepetitions b)).foldlM score 0).bind fun total =>
    TrialTestTree.done ((total : ℚ) / trialRepetitions b)).classicalLaw label = _
  rw [TrialTestTree.classicalLaw_bind, classicalLaw_foldlM]
  have hs (total : ℤ) (i : ℕ) :
      (score total i).classicalLaw label =
        (labelTestLaw (groupTurns (label * (constant : ZMod order))) sine).bind
          (fun bit => PMF.pure (total + hadamardScore bit)) := by
    dsimp only [score]
    rw [TrialTestTree.classicalLaw_bind, TrialTestTree.classicalLaw_sample]
    rfl
  simp only [hs, TrialTestTree.classicalLaw]
  rfl

/-- At a fixed Fourier label, the frozen estimator tree samples the independent signed
scores of `labelEstimateLaw` and applies the same reconstruction. -/
theorem trialEstimateTree_classicalLaw (b : ℕ) {order : ℕ} (label : ZMod order) :
    (trialEstimateTree b order).classicalLaw label = labelEstimateLaw b label := by
  rw [← sampleEstimate_eq]
  let average (i : Fin (b + 1)) : TrialTestTree (ℚ × ℚ) :=
    let constant := 2 ^ i.val % order
    (trialMeanTree b constant false).bind (fun c =>
      (trialMeanTree b constant true).bind (fun s => TrialTestTree.done (c, s)))
  change (((List.finRange (b + 1)).mapM average).bind fun means =>
    TrialTestTree.done (estimateLabel b order fun i => means[i.val]?.getD (0, 0))).classicalLaw label = _
  rw [TrialTestTree.classicalLaw_bind, classicalLaw_mapM]
  have hm (i : Fin (b + 1)) :
      (average i).classicalLaw label = sampleMeansAt (trialRepetitions b)
        (fun sine => labelTestLaw (labelTurns label i.val) sine) := by
    have hturn : groupTurns (label * ((2 ^ i.val % order : ℕ) : ZMod order)) = labelTurns label i.val := by
      rw [labelTurns, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    simp only [average, TrialTestTree.classicalLaw_bind, trialMeanTree_classicalLaw, hturn,
      TrialTestTree.classicalLaw, sampleMeansAt, PMF.map]
    rfl
  simp only [hm, TrialTestTree.classicalLaw, sampleEstimate, PMF.map]
  rfl

end LevelledHE.Lib.GTransition

end
