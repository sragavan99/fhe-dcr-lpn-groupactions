module

public import LevelledHE.Lib.SESecurity.RangeLaws
public import LevelledHE.Defs.SE.ChainSimulator
import CslibFrontier.Probability.IID
import CslibFrontier.Foundations.Data.BitString.Binary

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE

abbrev Tape (n : ℕ) := Fin n → Bool

/-- Split a tape at the specified boundary. -/
def splitTape (a b : ℕ) : Tape (a + b) ≃ Tape a × Tape b :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

/-- View a tape as a row-major array of fixed-width words. -/
def tapeBlocks (n w : ℕ) : Tape (n * w) ≃ (Fin n → Tape w) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem tapeBlocks_block (n w : ℕ) (tape : Tape (n * w)) (i : Fin n) (j : Fin w) :
    tapeBlocks n w tape i j = tape (finProdFinEquiv (i, j)) := rfl

theorem tapeBlocks_law (n w : ℕ) :
    (PMF.uniformOfFintype (Tape (n * w))).map (tapeBlocks n w) =
      PMF.piFin (fun _ : Fin n => PMF.uniformOfFintype (Tape w)) := by
  rw [PMF.uniformOfFintype_map_equiv, PMF.piFin_eq_pi, PMF.pi_uniformOfFintype]

theorem splitTape_law (a b : ℕ) :
    (PMF.uniformOfFintype (Tape (a + b))).map (splitTape a b) =
      (PMF.uniformOfFintype (Tape a)).bind fun l => (PMF.uniformOfFintype (Tape b)).map (Prod.mk l) := by
  rw [PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod]

/-- A window inside a tape is the list of bits at the corresponding indices. -/
theorem tape_slice {n : ℕ} (tape : Tape n) (off w : ℕ) (h : off + w ≤ n) :
    ((List.ofFn tape).drop off).take w =
      List.ofFn (fun j : Fin w => tape ⟨off + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, Nat.min_eq_left (by omega : w ≤ n - off)]
  · intro i hi₁ hi₂
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- Reading a row-major word corresponds to taking its consecutive bits. -/
theorem tapeBlocks_ofFn (n w : ℕ) (tape : Tape (n * w)) (i : Fin n) :
    List.ofFn (tapeBlocks n w tape i) = ((List.ofFn tape).drop (i.val * w)).take w := by
  have h := Nat.mul_le_mul_right w i.isLt
  rw [Nat.succ_mul] at h
  rw [tape_slice _ _ _ h]
  congr 1
  funext j
  rw [tapeBlocks_block]
  apply congrArg tape
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ac_rfl

theorem splitTape_ofFn (a b : ℕ) (tape : Tape (a + b)) :
    List.ofFn (splitTape a b tape).1 = (List.ofFn tape).take a ∧
      List.ofFn (splitTape a b tape).2 = (List.ofFn tape).drop a := by
  constructor
  · have h := (tape_slice tape 0 a (by omega)).symm
    rw [List.drop_zero] at h
    refine (congrArg List.ofFn ?_).trans h
    funext j
    exact congrArg tape (Fin.ext (Nat.zero_add j.val).symm)
  · have h := (tape_slice tape a b (by omega)).symm
    rw [List.take_of_length_le (show ((List.ofFn tape).drop a).length ≤ b by simp)] at h
    refine (congrArg List.ofFn ?_).trans h
    funext j
    exact congrArg tape (Fin.ext rfl)

theorem natOfBits_uniformTape (w : ℕ) :
    (PMF.uniformOfFintype (Tape w)).map (fun tape => natOfBits (List.ofFn tape)) =
      uniformRange (2 ^ w) := by
  let e : Tape w ≃ Fin (2 ^ w) := BitString.equivFin w
  have he : (fun tape : Tape w => natOfBits (List.ofFn tape)) =
      Fin.val ∘ e := by
    funext tape
    rw [Function.comp_apply, Sanity.Samplers.natOfBits_ofFn, BitString.val_equivFin_eq_ofBits]
  rw [he, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  have hne : (Finset.range (2 ^ w)).Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩
  ext x
  rw [uniformRange, dite_eq_left hne, PMF.uniformOfFinset_apply, PMF.map_apply]
  by_cases hx : x < 2 ^ w
  · rw [tsum_eq_single ⟨x, hx⟩]
    · simp [PMF.uniformOfFintype_apply, hx]
    · intro i hi
      have hne' : i.val ≠ x := fun h => hi (Fin.ext h)
      simp [hne'.symm]
  · have hout (i : Fin (2 ^ w)) : i.val ≠ x := fun h => hx (h ▸ i.isLt)
    simp [fun i => (hout i).symm, hx]

private theorem findSome_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- The capped sampler never reads past its reserved tape word. -/
theorem cappedRangeWithCoins_take (t m : ℕ) (h : Nat.clog 2 m ≤ simWordWidth t)
    (bits : List Bool) :
    cappedRangeWithCoins t m (bits.take (cappedRangeCoinCount t)) =
      cappedRangeWithCoins t m bits := by
  unfold cappedRangeWithCoins
  congr 1
  apply findSome_congr_mem
  intro i hi
  have hi' := Nat.mul_le_mul_right (simWordWidth t) (List.mem_range.mp hi)
  rw [Nat.succ_mul] at hi'
  rw [List.drop_take, List.take_take, Nat.min_eq_left (show Nat.clog 2 m ≤
    cappedRangeCoinCount t - i * simWordWidth t by unfold cappedRangeCoinCount; omega)]

end LevelledHE.Lib.SESecurity

end
