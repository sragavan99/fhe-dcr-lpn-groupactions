module

public import LevelledHE.Lib.AmpSizeAlt.DrawTime
public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Tactic.PolyTime

/-! Numeric rank tests and bounded full-row-rank matrix sampling. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Cslib.LinearAlgebra Matrix Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.AmpSize

/-- A numeric matrix has full column rank when its computed kernel has no nonzero basis row. -/
def fullColumnRankWords (r cols : ℕ) (M : KernelRows) : Bool :=
  decide (((kernelBasisMod r cols M).filter (fun row => row.any (· != 0))).length = 0)

theorem computableInPolyTime_fullColumnRankWords :
    ComputableInPolyTime (fun x : KernelInput => fullColumnRankWords x.1.1 x.1.2 x.2)
      encKernelInput encBool := by
  have htest : ComputableInPolyTime
      (fun M : KernelRows => decide ((M.filter (fun row => row.any (· != 0))).length = 0))
      encKernelRows encBool := by polytime
  exact htest.comp computableInPolyTime_kernelBasisMod

private theorem any_nonzero_row {r d : ℕ} [NeZero r] (v : Fin d → ZMod r) :
    (kernelRowWord v).any (· != 0) = decide (v ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [kernelRowWord, List.any_eq_true, List.mem_ofFn, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hi⟩ rfl
    simp only [Pi.zero_apply, ZMod.val_zero, ne_eq, not_true_eq_false] at hi
  · intro hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact ⟨(v i).val, ⟨i, rfl⟩, fun he => hi ((ZMod.val_eq_zero _).mp he)⟩

theorem fullColumnRankWords_eq {r rows cols : ℕ} [Fact r.Prime]
    (M : Matrix (Fin rows) (Fin cols) (ZMod r)) :
    fullColumnRankWords r cols (kernelMatrixWords M) = decide (M.rank = cols) := by
  let _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  let N := kernelBasis M
  have hcount := length_nonzero_kernelBasis_add_rank Mᵀ
  rw [Matrix.rank_transpose, Matrix.transpose_transpose] at hcount
  rw [fullColumnRankWords, kernelBasisMod_words]
  change decide (((kernelMatrixWords N).filter fun row => row.any (· != 0)).length = 0) = _
  rw [kernelMatrixWords, List.ofFn_eq_map, List.filter_map, List.length_map]
  change decide (((List.finRange cols).filter
    (fun i => (kernelRowWord (N i)).any (· != 0))).length = 0) = _
  simp only [any_nonzero_row]
  change decide ((nonzeroIndexList N).length = 0) = _
  change (nonzeroIndexList N).length + M.rank = cols at hcount
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

abbrev RankDimensions := ℕ × ℕ × ℕ
abbrev encRankDimensions : RankDimensions ↪ List Bool :=
  encProd encNat (encProd encUnary encUnary)

/-- A numeric matrix has full row rank when its transpose has full column rank. -/
def fullRowRankWords (r rows cols : ℕ) (M : KernelRows) : Bool :=
  fullColumnRankWords r rows (transposeKernelRows cols rows M)

theorem computableInPolyTime_fullRowRankWords :
    ComputableInPolyTime
      (fun p : RankDimensions × KernelRows => fullRowRankWords p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd encRankDimensions encKernelRows) encBool := by
  apply computableInPolyTime_fullColumnRankWords.comp
    (g := fun p : RankDimensions × KernelRows => ((p.1.1, p.1.2.1),
      transposeKernelRows p.1.2.2 p.1.2.1 p.2))
  polytime [encRankDimensions, encKernelInput, transposeKernelRows]

private theorem transpose_words {r rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (ZMod r)) :
    transposeKernelRows cols rows (kernelMatrixWords M) = kernelMatrixWords Mᵀ := by
  apply List.ext_getElem (by simp [kernelMatrixWords, transposeKernelRows])
  intro j _ hj
  have hj' : j < cols := by simpa [kernelMatrixWords] using hj
  simp only [transposeKernelRows, kernelMatrixWords, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [kernelRowWord])
  intro i _ hi
  have hi' : i < rows := by simpa [kernelRowWord] using hi
  simp only [List.getElem_map, List.getElem_range, kernelRowWord, List.getElem_ofFn]
  change ((kernelMatrixWords M).getD (⟨i, hi'⟩ : Fin rows) []).getD (⟨j, hj'⟩ : Fin cols) 0 = _
  rw [kernelMatrixWords_getD M ⟨i, hi'⟩, kernelRowWord_getD (M ⟨i, hi'⟩) ⟨j, hj'⟩]
  rfl

theorem fullRowRankWords_eq {r rows cols : ℕ} [Fact r.Prime]
    (M : Matrix (Fin rows) (Fin cols) (ZMod r)) :
    fullRowRankWords r rows cols (kernelMatrixWords M) = decide (M.rank = rows) := by
  rw [fullRowRankWords, transpose_words, fullColumnRankWords_eq, Matrix.rank_transpose]

def rowIdentityWords (rows cols : ℕ) : KernelRows :=
  (List.range rows).map fun i => (List.range cols).map fun j => if i = j then 1 else 0

private theorem rowIdentityWords_eq {r rows cols : ℕ} [Fact r.Prime] :
    rowIdentityWords rows cols = kernelMatrixWords (Matrix.of fun i : Fin rows => fun j : Fin cols =>
      if i.val = j.val then (1 : ZMod r) else 0) := by
  have hone : ((1 : ZMod r)).val = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.val_natCast_of_lt (Fact.out : r.Prime).one_lt : ((1 : ℕ) : ZMod r).val = 1)
  apply List.ext_getElem (by simp [rowIdentityWords, kernelMatrixWords])
  intro i _ _
  simp only [rowIdentityWords, kernelMatrixWords, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp [kernelRowWord])
  intro j _ _
  simp only [kernelRowWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, Matrix.of_apply]
  split_ifs <;> simp [hone]

private theorem retrySome_markRejected {α : Type} (source : ProbComp α) (good : α → Bool)
    (fuel : ℕ) : OracleComp.retrySome (markRejected good <$> source) fuel =
      OracleComp.retry (fun a => good a = true) source fuel := by
  induction fuel with
  | zero => simp [OracleComp.retrySome]
  | succ fuel ih =>
    unfold OracleComp.retrySome at ih ⊢
    rw [OracleComp.retry_succ, OracleComp.retry_succ, bind_map_left, map_bind]
    apply congrArg (source >>= ·)
    funext a
    cases h : good a <;> simp [markRejected, h, ih]

private theorem eval_retry_map {α β : Type} {source : ProbComp α} {target : ProbComp β}
    {encode : α → β} (hlaw : target.eval = source.eval.map encode)
    (good : α → Bool) (good' : β → Bool) (hagrees : ∀ a, good' (encode a) = good a) (fuel : ℕ) :
    ProbComp.eval (OracleComp.retry (fun b => good' b = true) target fuel) =
      (ProbComp.eval (OracleComp.retry (fun a => good a = true) source fuel)).map
        (Option.map encode) := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [OracleComp.retry_succ, OracleComp.retry_succ, ProbComp.eval_bind, ProbComp.eval_bind,
      hlaw, PMF.bind_map, PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext a
    cases h : good a <;> simp [hagrees, h, ih]

/-- Bounded full-row-rank proposals, with a rectangular identity fallback. -/
noncomputable def cappedRankMatrixWords (r rows cols attempts fuel : ℕ) : ProbComp KernelRows :=
  (fun o => o.getD (rowIdentityWords rows cols)) <$>
    OracleComp.retry (fun M => fullRowRankWords r rows cols M = true)
      (cappedMatrixWords r rows cols attempts) fuel

theorem isPPTOn_cappedRankMatrixWords {α : Type} {input : α ↪ List Bool}
    {r rows cols attempts fuel : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hrows : ComputableInPolyTime rows input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hattempts : ComputableInPolyTime attempts input encUnary)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPPTOn input encKernelRows
      (fun a => cappedRankMatrixWords (r a) (rows a) (cols a) (attempts a) (fuel a)) := by
  let params (a : α) : RankDimensions := (r a, rows a, cols a)
  let matrixWithParams := encProd encRankDimensions (encList (encList encNat))
  have hparams : ComputableInPolyTime params input encRankDimensions := hr.prod (hrows.prod hcols)
  have hmatrix := (isPPTOn_cappedMatrixWords hr hrows hcols hattempts).pair hparams
  have hretries := hmatrix.retry computableInPolyTime_fullRowRankWords hfuel
  let opt := encSilentOption matrixWithParams
  have hdefault : ComputableInPolyTime (fun a => rowIdentityWords (rows a) (cols a)) input encKernelRows := by
    polytime [rowIdentityWords]
  have hread : ComputableInPolyTime
      (fun p : α × Option (RankDimensions × KernelRows) =>
        (p.2.map Prod.snd).getD (rowIdentityWords (rows p.1) (cols p.1)))
      (encProd input opt) encKernelRows := by
    have _ := hdefault.comp (fst input opt)
    polytime [opt, matrixWithParams]
  refine (hretries.map_with (f := fun a o =>
    (o.map Prod.snd).getD (rowIdentityWords (rows a) (cols a))) hread).congr fun a => ?_
  rw [cappedRankMatrixWords, ProbComp.eval_map, ProbComp.eval_map,
    eval_retry_map (encode := fun b => (params a, b)) (ProbComp.eval_map _ _)
      (fullRowRankWords (r a) (rows a) (cols a)) _ (fun _ => rfl), PMF.map_comp]
  congr 1
  funext o
  cases o <;> rfl

theorem eval_cappedRankMatrixWords (r rows cols attempts fuel : ℕ) [Fact r.Prime] :
    (cappedRankMatrixWords r rows cols attempts fuel).eval =
      (cappedRankMatrix r rows cols attempts fuel).eval.map
        (fun M : Matrix (Fin rows) (Fin cols) (ZMod r) => kernelMatrixWords M) := by
  let _ : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  rw [cappedRankMatrixWords, cappedRankMatrix, cappedRejection, retrySome_markRejected,
    ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp,
    eval_retry_map (eval_cappedMatrixWords r rows cols attempts) _ _ fullRowRankWords_eq,
    PMF.map_comp]
  congr 1
  funext o
  cases o
  · exact rowIdentityWords_eq
  · rfl

end LevelledHE.Lib.AmpSizeAlt

end
