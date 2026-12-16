module

public import LevelledHE.Defs.Amend.ChainHybrid
public import LevelledHE.Lib.Security.Slots
import LevelledHE.Lib.Efficiency.MonomialStructure
import CslibFrontier.Foundations.Data.List.RowMajor

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Lib.Security

/-- A ciphertext slot uses the same coordinates in the frozen chain position list. -/
def paillierPosition : PaillierSlot → ChainPosition
  | .challenge => .challenge
  | .keyBit i j => .keyBit i j
  | .monomial i h j => .monomial i h j

/-- A mask position includes its field prime as well as the coordinates of its slot. -/
noncomputable def maskPosition (P : SchemeParams) (s : MaskSlot) : ChainPosition :=
  .masked s.layer s.transition s.primeIndex (s.prime P)

private noncomputable def transitionPositions (P : SchemeParams) (i h : ℕ) : List ChainPosition :=
  ((rList P.toTransitionParams).zipIdx.map fun p => .masked i h p.2 p.1) ++
    ((List.range (numMonomials P.toTransitionParams)).map (ChainPosition.monomial i h))

private noncomputable def layerPositions (P : SchemeParams) (i : ℕ) : List ChainPosition :=
  ((List.range (4 * P.t)).map (ChainPosition.keyBit i)) ++
    (List.range P.Gamma).flatMap (transitionPositions P i)

/-- The frozen chain order instantiated at the parameters of a scheme. -/
noncomputable def positions (P : SchemeParams) (L : ℕ) : List ChainPosition :=
  chainPositions P.t P.Gamma (numMonomials P.toTransitionParams) L (rList P.toTransitionParams)

private theorem positions_eq (P : SchemeParams) (L : ℕ) :
    positions P L = .challenge :: (List.range L).flatMap (layerPositions P) := rfl

private theorem length_transitionPositions (P : SchemeParams) (i h : ℕ) :
    (transitionPositions P i h).length = transitionSlots P := by
  simp only [transitionPositions, transitionSlots, List.length_append, List.length_map,
    List.length_range, List.length_zipIdx, Efficiency.length_monomialSets]

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ i, (f i).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem length_layerPositions (P : SchemeParams) (i : ℕ) :
    (layerPositions P i).length = layerSlots P := by
  simp only [layerPositions, layerSlots, List.length_append, List.length_map, List.length_range,
    length_flatMap_const _ _ _ (length_transitionPositions P i)]

theorem length_positions (P : SchemeParams) (L : ℕ) :
    (positions P L).length = chainSlots P L := by
  simp only [positions_eq, chainSlots, List.length_cons,
    length_flatMap_const _ _ _ (length_layerPositions P), List.length_range,
    Nat.add_comm]

private theorem getD_flatMap_range_mul_add {α : Type} {n k : ℕ} {f : ℕ → List α}
    (hf : ∀ i, (f i).length = k) {i j : ℕ} (hi : i < n) (hj : j < k) (d : α) :
    ((List.range n).flatMap f).getD (i * k + j) d = (f i).getD j d := by
  have hi' : i < (List.range n).length := by simpa using hi
  simpa only [List.getD, List.getElem_range] using
    congrArg (fun o : Option α => o.getD d)
      (List.getElem?_flatMap_mul_add (List.range n) f k (fun x _ => hf x) hi' hj)

private theorem getD_layerPosition_keyBit (P : SchemeParams) (i j : ℕ) (hj : j < 4 * P.t) :
    (layerPositions P i).getD j .challenge = .keyBit i j := by
  have hj' : j < ((List.range (4 * P.t)).map (ChainPosition.keyBit i)).length := by simpa
  simp only [layerPositions, List.getD, List.getElem?_append_left hj',
    List.getElem?_eq_getElem hj', List.getElem_map, List.getElem_range, Option.getD_some]

private theorem getD_layerPosition_transition (P : SchemeParams) (i h j : ℕ)
    (hh : h < P.Gamma) (hj : j < transitionSlots P) :
    (layerPositions P i).getD (4 * P.t + h * transitionSlots P + j) .challenge =
      (transitionPositions P i h).getD j .challenge := by
  let keyBits := (List.range (4 * P.t)).map (ChainPosition.keyBit i)
  have hkey : keyBits.length = 4 * P.t := by simp [keyBits]
  change (keyBits ++ (List.range P.Gamma).flatMap (transitionPositions P i)).getD _ _ = _
  rw [show 4 * P.t + h * transitionSlots P + j = keyBits.length + (h * transitionSlots P + j)
    by rw [hkey, Nat.add_assoc]]
  simp only [List.getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact getD_flatMap_range_mul_add (length_transitionPositions P i) hh hj .challenge

private theorem getD_transitionPosition_mask (P : SchemeParams) (s : MaskSlot)
    (hj : s.primeIndex < (rList P.toTransitionParams).length) :
    (transitionPositions P s.layer s.transition).getD s.primeIndex .challenge =
      maskPosition P s := by
  have hj' : s.primeIndex < (((rList P.toTransitionParams).zipIdx).map
      (fun p => ChainPosition.masked s.layer s.transition p.2 p.1)).length := by
    simpa only [List.length_map, List.length_zipIdx] using hj
  simp only [transitionPositions, List.getD, List.getElem?_append_left hj',
    List.getElem?_eq_getElem hj', List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    Option.getD_some, maskPosition, MaskSlot.prime, List.getElem?_eq_getElem hj]

private theorem getD_transitionPosition_monomial (P : SchemeParams) (i h j : ℕ)
    (hj : j < (monomialSets P.toTransitionParams).length) :
    (transitionPositions P i h).getD ((rList P.toTransitionParams).length + j) .challenge =
      .monomial i h j := by
  have hj' : j < ((List.range (numMonomials P.toTransitionParams)).map
      (ChainPosition.monomial i h)).length := by
    simpa only [List.length_map, List.length_range, Efficiency.length_monomialSets] using hj
  have hle : (((rList P.toTransitionParams).zipIdx).map
      (fun p => ChainPosition.masked i h p.2 p.1)).length ≤ (rList P.toTransitionParams).length + j := by
    simp
  simp only [transitionPositions, List.getD, List.getElem?_append_right hle,
    List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj',
    List.getElem_map, List.getElem_range, Option.getD_some]

private theorem getD_positions_layer (P : SchemeParams) (L i j : ℕ) (hi : i < L)
    (hj : j < layerSlots P) :
    (positions P L).getD (1 + i * layerSlots P + j) .challenge =
      (layerPositions P i).getD j .challenge := by
  rw [positions_eq, show 1 + i * layerSlots P + j = (i * layerSlots P + j) + 1 by omega]
  change ((List.range L).flatMap (layerPositions P)).getD (i * layerSlots P + j) .challenge = _
  exact getD_flatMap_range_mul_add (length_layerPositions P) hi hj .challenge

theorem getD_positions_paillier (P : SchemeParams) (L : ℕ) (s : PaillierSlot)
    (hs : s.Valid P L) :
    (positions P L).getD (s.index P) .challenge = paillierPosition s := by
  cases s with
  | challenge => rfl
  | keyBit i j =>
    have hj : j < layerSlots P := hs.2.trans_le (Nat.le_add_right _ _)
    exact (getD_positions_layer P L i j hs.1 hj).trans (getD_layerPosition_keyBit P i j hs.2)
  | monomial i h j =>
    let u := (rList P.toTransitionParams).length + j
    have hu : u < transitionSlots P := Nat.add_lt_add_left hs.2.2 _
    have hh := Nat.mul_le_mul_right (transitionSlots P) (Nat.succ_le_of_lt hs.2.1)
    rw [Nat.succ_mul] at hh
    have hbound : 4 * P.t + h * transitionSlots P + u < layerSlots P := by
      unfold layerSlots
      omega
    have he : (PaillierSlot.monomial i h j).index P =
        1 + i * layerSlots P + (4 * P.t + h * transitionSlots P + u) := by
      simp only [PaillierSlot.index, monomialSlot, transitionStart, u]
      omega
    rw [he, getD_positions_layer P L i _ hs.1 hbound,
      getD_layerPosition_transition P i h u hs.2.1 hu, getD_transitionPosition_monomial P i h j hs.2.2]
    rfl

theorem getD_positions_mask (P : SchemeParams) (L : ℕ) (s : MaskSlot) (hs : s.Valid P L) :
    (positions P L).getD (s.index P) .challenge = maskPosition P s := by
  have hj : s.primeIndex < transitionSlots P := hs.2.2.trans_le (Nat.le_add_right _ _)
  have hh := Nat.mul_le_mul_right (transitionSlots P) (Nat.succ_le_of_lt hs.2.1)
  rw [Nat.succ_mul] at hh
  have hbound : 4 * P.t + s.transition * transitionSlots P + s.primeIndex < layerSlots P := by
    unfold layerSlots
    omega
  have he : s.index P =
      1 + s.layer * layerSlots P + (4 * P.t + s.transition * transitionSlots P + s.primeIndex) := by
    simp only [MaskSlot.index, maskSlot, transitionStart]
    omega
  rw [he, getD_positions_layer P L s.layer _ hs.1 hbound,
    getD_layerPosition_transition P s.layer s.transition s.primeIndex hs.2.1 hj,
    getD_transitionPosition_mask P s hs.2.2]

end LevelledHE.Lib.SecurityFill

end
