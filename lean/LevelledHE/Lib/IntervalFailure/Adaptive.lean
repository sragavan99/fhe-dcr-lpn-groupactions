module

public import LevelledHE.Defs.Transition
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union

/-! Fresh round coins and the union bound for a read strategy. -/

@[expose] public section

namespace LevelledHE.Lib.IntervalFailure

open Cslib.Probability

/-- A strategy's query in round `k` is fixed by the strict prefix of the tape. -/
private theorem query_update_current {π : TransitionParams} {ι : Type} {q : ℕ}
    (S : ReadStrategy π ι q) (u : Fin q → RoundCoins π) (k : Fin q) (v : RoundCoins π) :
    S.query (Function.update u k v) k = S.query u k := by
  unfold ReadStrategy.query
  congr 1
  funext j
  have hj : (⟨j, lt_trans j.2 k.2⟩ : Fin q) ≠ k := by
    intro he
    have hv := congrArg Fin.val he
    exact (Nat.ne_of_lt j.2) hv
  exact Function.update_of_ne hj v u

/-- If every read with a fixed query has failure probability at most `β`, then an adaptive
strategy with `q` reads fails with probability at most `q * β`. -/
theorem strategy_failure_le {π : TransitionParams} {ι : Type} (keys : ι → TransitionKey π)
    {q : ℕ} (S : ReadStrategy π ι q) (β : ℝ)
    (hread : ∀ i : ι, ∀ r ∈ π.R, ∀ ω : Fin (4 * π.t) → ZMod r,
      ((PMF.uniformOfFintype (ReadCoins π r)).toOuterMeasure
          {u | ¬ IntervalEvent (keys i) r (liftedRead (keys i).pub r ω u)}).toReal ≤ β) :
    ((PMF.uniformOfFintype (Fin q → RoundCoins π)).toOuterMeasure
        {u | ∃ k : Fin q, ¬ IntervalEvent (keys (S.query u k).1) (S.query u k).2.1
          (S.read (fun i => (keys i).pub) u k)}).toReal ≤
      q * β := by
  classical
  let E (k : Fin q) : Set (Fin q → RoundCoins π) :=
    {u | ¬ IntervalEvent (keys (S.query u k).1) (S.query u k).2.1
      (S.read (fun i => (keys i).pub) u k)}
  have hunion := PMF.toOuterMeasure_toReal_le_card_mul
    (PMF.uniformOfFintype (Fin q → RoundCoins π)) Finset.univ E
    (E := {u | ∃ k : Fin q, u ∈ E k}) (c := β) (by
      rintro u ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k, hk⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hunion
  apply hunion
  intro k _
  let u₀ : Fin q → RoundCoins π := fun _ _ _ => 0
  have hβ : 0 ≤ β :=
    ENNReal.toReal_nonneg.trans
      (hread (S.query u₀ k).1 (S.query u₀ k).2.1 (S.query u₀ k).2.1.2 (S.query u₀ k).2.2)
  apply ENNReal.toReal_le_of_le_ofReal hβ
  refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update k (E k) ?_
  intro u
  let Q := S.query u k
  let B : Set (ReadCoins π Q.2.1) :=
    {v | ¬ IntervalEvent (keys Q.1) Q.2.1 (liftedRead (keys Q.1).pub Q.2.1 Q.2.2 v)}
  have hpre :
      {v | Function.update u k v ∈ E k} = (fun v : RoundCoins π => v Q.2.1) ⁻¹' B := by
    ext v
    simp only [E, Set.mem_ofPred_eq, ReadStrategy.read, Set.mem_preimage, B, Q]
    rw [Function.update_self]
    exact (congrArg (fun Q' : ι × (r : π.R) × (Fin (4 * π.t) → ZMod r) =>
      ¬ IntervalEvent (keys Q'.1) Q'.2.1
        (liftedRead (keys Q'.1).pub Q'.2.1 Q'.2.2 (v Q'.2.1)))
      (query_update_current S u k v)).to_iff
  rw [hpre, ← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval]
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hβ).mpr
    (hread Q.1 Q.2.1 Q.2.1.2 Q.2.2)

end LevelledHE.Lib.IntervalFailure

end
