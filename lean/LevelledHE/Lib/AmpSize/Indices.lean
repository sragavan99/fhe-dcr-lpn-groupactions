module

public import LevelledHE.Lib.AmpSize.Sampling
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Capped uniform nonzero field elements and ordered distinct indices. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open scoped ENNReal

/-- A capped interval draw with its output typed as a finite index. -/
noncomputable def cappedFin (bound attempts : ℕ) [NeZero bound] : ProbComp (Fin bound) :=
  Fin.ofNat bound <$> cappedIndex bound attempts

theorem closeTo_cappedFin_uniform (bound attempts : ℕ) [NeZero bound] :
    CloseTo (cappedFin bound attempts).eval (PMF.uniformOfFintype (Fin bound))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  have h := (closeTo_cappedIndex_uniform bound attempts).map (Fin.ofNat bound)
  have hid : (Fin.ofNat bound ∘ (Fin.val : Fin bound → ℕ)) = id := by
    funext i
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [PMF.map_comp, hid, PMF.map_id] at h
  simpa only [cappedFin, ProbComp.eval_map] using h

def embeddingTail {d m : ℕ} (e : Fin (d + 1) ↪ Fin (m + 1)) :
    Fin d ↪ {j : Fin (m + 1) // j ≠ e 0} where
  toFun i := ⟨e i.succ, fun h => i.succ_ne_zero (e.injective h)⟩
  inj' _ _ h := Fin.succ_inj.mp (e.injective (congrArg Subtype.val h))

def embeddingCons {d m : ℕ} (p : Fin (m + 1) × (Fin d ↪ Fin m)) :
    Fin (d + 1) ↪ Fin (m + 1) :=
  let e := p.2.trans ((finSuccAboveEquiv p.1).toEmbedding.trans (Function.Embedding.subtype _))
  Fin.Embedding.cons e (a := p.1) (by rintro ⟨i, hi⟩; exact ((finSuccAboveEquiv p.1) (p.2 i)).property hi)

/-- A nonempty ordered tuple of distinct indices is determined by its first entry and the
remaining tuple reindexed in the complement of that entry. -/
def embeddingConsEquiv (d m : ℕ) :
    (Fin (m + 1) × (Fin d ↪ Fin m)) ≃ (Fin (d + 1) ↪ Fin (m + 1)) where
  toFun := embeddingCons
  invFun e := (e 0, (embeddingTail e).trans (finSuccAboveEquiv (e 0)).symm.toEmbedding)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Function.Embedding.ext
      intro i
      change (finSuccAboveEquiv p.1).symm ((finSuccAboveEquiv p.1) (p.2 i)) = p.2 i
      exact (finSuccAboveEquiv p.1).symm_apply_apply (p.2 i)
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    change ((finSuccAboveEquiv (e 0)) ((finSuccAboveEquiv (e 0)).symm
      (embeddingTail e j))).val = e j.succ
    rw [Equiv.apply_symm_apply]
    rfl

/-- Select each entry uniformly from the remaining indices using a capped draw. -/
noncomputable def cappedEmbedding (attempts : ℕ) :
    (d m : ℕ) → d ≤ m → ProbComp (Fin d ↪ Fin m)
  | 0, _, h => pure (Fin.castLEEmb h)
  | d + 1, 0, h => False.elim (Nat.not_succ_le_zero d h)
  | d + 1, m + 1, h => do
    let head ← cappedFin (m + 1) attempts
    (fun tail => embeddingConsEquiv d m (head, tail)) <$>
      cappedEmbedding attempts d m (Nat.le_of_succ_le_succ h)

theorem closeTo_cappedEmbedding_uniform (attempts d m : ℕ) (h : d ≤ m) :
    letI : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb h⟩
    CloseTo (cappedEmbedding attempts d m h).eval (PMF.uniformOfFintype (Fin d ↪ Fin m))
      (d * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  induction d generalizing m with
  | zero =>
    let _ : Unique (Fin 0 ↪ Fin m) := ⟨⟨Fin.castLEEmb h⟩,
      fun _ => Function.Embedding.ext (fun i => Fin.elim0 i)⟩
    have hp : PMF.uniformOfFintype (Fin 0 ↪ Fin m) = PMF.pure (Fin.castLEEmb h) := by
      ext e
      have he : e = Fin.castLEEmb h := Function.Embedding.ext (fun i => Fin.elim0 i)
      subst e
      simp only [PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one,
        PMF.pure_apply, ite_true]
    rw [cappedEmbedding, ProbComp.eval_pure, hp, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hdm := Nat.le_of_succ_le_succ h
      let _ : Nonempty (Fin d ↪ Fin m) := ⟨Fin.castLEEmb hdm⟩
      have heq := PMF.uniformOfFintype_map_equiv (embeddingConsEquiv d m)
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind] at heq
      simp only [PMF.map_comp, Function.comp_def] at heq
      have hcast : ((d + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts) + d * ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts) := by
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      rw [cappedEmbedding, ProbComp.eval_bind, ← heq, hcast]
      refine (closeTo_cappedFin_uniform (m + 1) attempts).bind fun i _ => ?_
      rw [ProbComp.eval_map]
      exact (ih m hdm).map (fun tail => embeddingConsEquiv d m (i, tail))

def nonzeroOfIndex (r : ℕ) (i : Fin (r - 1)) : ZMod r :=
  ((i.val + 1 : ℕ) : ZMod r)

private theorem val_nonzeroOfIndex {r : ℕ} (i : Fin (r - 1)) :
    (nonzeroOfIndex r i).val = i.val + 1 :=
  ZMod.val_natCast_of_lt (by have := i.isLt; omega)

private theorem nonzeroOfIndex_injective (r : ℕ) : Function.Injective (nonzeroOfIndex r) := by
  intro i j h
  have hv := congrArg ZMod.val h
  rw [val_nonzeroOfIndex, val_nonzeroOfIndex] at hv
  exact Fin.ext (Nat.add_right_cancel hv)

/-- A capped nonzero field draw. A failed interval draw returns the first nonzero field element. -/
noncomputable def cappedNonzero (r attempts : ℕ) (hr : 2 ≤ r) : ProbComp (ZMod r) :=
  letI : NeZero (r - 1) := ⟨by omega⟩
  nonzeroOfIndex r <$> cappedFin (r - 1) attempts

theorem closeTo_cappedNonzero_uniform (r attempts : ℕ) [NeZero r] (hr : 2 ≤ r) :
    CloseTo (cappedNonzero r attempts hr).eval (uniformNonzero r)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ attempts)) := by
  let _ : NeZero (r - 1) := ⟨by omega⟩
  have hunif : (PMF.uniformOfFintype (Fin (r - 1))).map (nonzeroOfIndex r) = uniformNonzero r := by
    ext x
    by_cases hx : x = 0
    · subst x
      rw [Sanity.Amplifier.uniformNonzero_apply_zero hr]
      refine PMF.map_apply_eq_zero_of_forall_ne _ fun i _ hi => ?_
      have hv := congrArg ZMod.val hi
      rw [val_nonzeroOfIndex, ZMod.val_zero] at hv
      omega
    · let i : Fin (r - 1) := ⟨x.val - 1, by have := x.val_lt; omega⟩
      have hi : nonzeroOfIndex r i = x := by
        simp only [nonzeroOfIndex, i]
        rw [Nat.sub_add_cancel (ZMod.val_pos.2 hx), ZMod.natCast_zmod_val]
      rw [PMF.map_apply_eq_of_unique _ hi (fun j _ hj =>
        nonzeroOfIndex_injective r (hj.trans hi.symm)),
        Sanity.Amplifier.uniformNonzero_apply_of_ne hx]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  have h := (closeTo_cappedFin_uniform (r - 1) attempts).map (nonzeroOfIndex r)
  rw [hunif] at h
  simpa only [cappedNonzero, ProbComp.eval_map] using h

end LevelledHE.Lib.AmpSize

end
