module

public import LevelledHE.Lib.Security.ExactHybrid

/-!
# Locations of the chain values

The numeric cut positions admit a unique description by their slot in the
challenge, layer, and transition traversals.
-/

/-! Adapted from the first version’s `Lib/Secure/Slots.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

/-- Ciphertext slots in chain order. -/
inductive PaillierSlot where
  | challenge
  | keyBit (layer bit : ℕ)
  | monomial (layer transition monomial : ℕ)
  deriving DecidableEq

/-- Masked-exponent slot for one transition prime. -/
structure MaskSlot where
  layer : ℕ
  transition : ℕ
  primeIndex : ℕ
  deriving DecidableEq

namespace PaillierSlot

/-- Position of the ciphertext slot in the chain. -/
noncomputable def index (P : SchemeParams) : PaillierSlot → ℕ
  | .challenge => 0
  | .keyBit i j => keyBitSlot P i j
  | .monomial i h j => monomialSlot P i h j

/-- The named ciphertext appears in the public view. -/
def Valid (P : SchemeParams) (L : ℕ) : PaillierSlot → Prop
  | .challenge => True
  | .keyBit i j => i < L ∧ j < 4 * P.t
  | .monomial i h j => i < L ∧ h < P.Gamma ∧ j < (monomialSets P.toTransitionParams).length

theorem index_lt {P : SchemeParams} {L : ℕ} {s : PaillierSlot} (hs : Valid P L s) :
    s.index P < chainSlots P L := by
  cases s
  · exact chainSlots_pos P L
  · exact keyBitSlot_lt P hs.1 hs.2
  · exact monomialSlot_lt P hs.1 hs.2.1 hs.2.2

end PaillierSlot

namespace MaskSlot

/-- Position of the masked exponent in the chain. -/
noncomputable def index (P : SchemeParams) (s : MaskSlot) : ℕ :=
  maskSlot P s.layer s.transition s.primeIndex

/-- The named masked exponent appears in the public view. -/
def Valid (P : SchemeParams) (L : ℕ) (s : MaskSlot) : Prop :=
  s.layer < L ∧ s.transition < P.Gamma ∧ s.primeIndex < (rList P.toTransitionParams).length

/-- Prime named by the mask slot. -/
noncomputable def prime (P : SchemeParams) (s : MaskSlot) : ℕ :=
  (rList P.toTransitionParams).getD s.primeIndex 3

theorem index_lt {P : SchemeParams} {L : ℕ} {s : MaskSlot} (hs : Valid P L s) :
    s.index P < chainSlots P L :=
  maskSlot_lt P hs.1 hs.2.1 hs.2.2

theorem prime_mem_rList {P : SchemeParams} {L : ℕ} {s : MaskSlot} (hs : Valid P L s) :
    s.prime P ∈ rList P.toTransitionParams := by
  rw [prime, List.getD_eq_getElem _ _ hs.2.2]
  exact List.getElem_mem _

end MaskSlot

noncomputable def slotAtTransition (P : SchemeParams) (i h off : ℕ) :
    PaillierSlot ⊕ MaskSlot :=
  if off < (rList P.toTransitionParams).length then .inr ⟨i, h, off⟩
  else .inl (.monomial i h (off - (rList P.toTransitionParams).length))

noncomputable def slotAtLayer (P : SchemeParams) (i off : ℕ) : PaillierSlot ⊕ MaskSlot :=
  if off < 4 * P.t then .inl (.keyBit i off)
  else slotAtTransition P i ((off - 4 * P.t) / transitionSlots P)
    ((off - 4 * P.t) % transitionSlots P)

/-- Read the slot corresponding to a numeric cut index. -/
noncomputable def slotAt (P : SchemeParams) (k : ℕ) : PaillierSlot ⊕ MaskSlot :=
  if k = 0 then .inl .challenge
  else slotAtLayer P ((k - 1) / layerSlots P) ((k - 1) % layerSlots P)

private theorem offset_lt_layerSlots (P : SchemeParams) {h off : ℕ}
    (hh : h < P.Gamma) (hoff : off < transitionSlots P) :
    4 * P.t + h * transitionSlots P + off < layerSlots P := by
  have hs := Nat.mul_le_mul_right (transitionSlots P) (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at hs
  unfold layerSlots
  omega

private theorem slotAt_in_layer (P : SchemeParams) (i off : ℕ) (hoff : off < layerSlots P) :
    slotAt P (1 + i * layerSlots P + off) = slotAtLayer P i off := by
  unfold slotAt
  rw [ite_eq_right (by omega : 1 + i * layerSlots P + off ≠ 0)]
  rw [show 1 + i * layerSlots P + off - 1 = layerSlots P * i + off by
    rw [Nat.mul_comm (layerSlots P) i]; omega]
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hoff), Nat.div_eq_of_lt hoff, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

private theorem slotAtLayer_in_transition (P : SchemeParams) (i h off : ℕ)
    (hoff : off < transitionSlots P) :
    slotAtLayer P i (4 * P.t + h * transitionSlots P + off) =
      slotAtTransition P i h off := by
  unfold slotAtLayer
  rw [ite_eq_right (by omega : ¬4 * P.t + h * transitionSlots P + off < 4 * P.t)]
  rw [show 4 * P.t + h * transitionSlots P + off - 4 * P.t =
      transitionSlots P * h + off by rw [Nat.mul_comm (transitionSlots P) h]; omega]
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hoff), Nat.div_eq_of_lt hoff, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

theorem slotAt_keyBit (P : SchemeParams) (i j : ℕ) (hj : j < 4 * P.t) :
    slotAt P (keyBitSlot P i j) = .inl (.keyBit i j) := by
  unfold keyBitSlot
  rw [slotAt_in_layer P i j (hj.trans_le (Nat.le_add_right _ _)), slotAtLayer, ite_eq_left hj]

theorem slotAt_mask (P : SchemeParams) (i h j : ℕ)
    (hh : h < P.Gamma) (hj : j < (rList P.toTransitionParams).length) :
    slotAt P (maskSlot P i h j) = .inr ⟨i, h, j⟩ := by
  have hj' : j < transitionSlots P := hj.trans_le (Nat.le_add_right _ _)
  unfold maskSlot transitionStart
  rw [show 1 + i * layerSlots P + 4 * P.t + h * transitionSlots P + j =
      1 + i * layerSlots P + (4 * P.t + h * transitionSlots P + j) by omega]
  rw [slotAt_in_layer _ _ _ (offset_lt_layerSlots P hh hj'),
    slotAtLayer_in_transition _ _ _ _ hj', slotAtTransition, ite_eq_left hj]

theorem slotAt_monomial (P : SchemeParams) (i h j : ℕ)
    (hh : h < P.Gamma) (hj : j < (monomialSets P.toTransitionParams).length) :
    slotAt P (monomialSlot P i h j) = .inl (.monomial i h j) := by
  let R := (rList P.toTransitionParams).length
  have hj' : R + j < transitionSlots P := Nat.add_lt_add_left hj R
  unfold monomialSlot transitionStart
  change slotAt P (1 + i * layerSlots P + 4 * P.t + h * transitionSlots P + R + j) = _
  rw [show 1 + i * layerSlots P + 4 * P.t + h * transitionSlots P + R + j =
      1 + i * layerSlots P + (4 * P.t + h * transitionSlots P + (R + j)) by omega]
  rw [slotAt_in_layer _ _ _ (offset_lt_layerSlots P hh hj'),
    slotAtLayer_in_transition _ _ _ _ hj', slotAtTransition]
  change (if R + j < R then _ else _) = _
  rw [ite_eq_right (by omega : ¬R + j < R), Nat.add_sub_cancel_left]

theorem slotAt_paillierIndex (P : SchemeParams) (L : ℕ) (s : PaillierSlot) (hs : s.Valid P L) :
    slotAt P (s.index P) = .inl s := by
  cases s
  · simp only [PaillierSlot.index, slotAt, ↓reduceIte]
  · exact slotAt_keyBit _ _ _ hs.2
  · exact slotAt_monomial _ _ _ _ hs.2.1 hs.2.2

theorem slotAt_maskIndex (P : SchemeParams) (L : ℕ) (s : MaskSlot) (hs : s.Valid P L) :
    slotAt P (s.index P) = .inr s :=
  slotAt_mask _ _ _ _ hs.2.1 hs.2.2

theorem maskIndex_inj {P : SchemeParams} {L : ℕ} {a b : MaskSlot} (ha : a.Valid P L)
    (hb : b.Valid P L) (h : a.index P = b.index P) : a = b := by
  have h' := congrArg (slotAt P) h
  rw [slotAt_maskIndex P L a ha, slotAt_maskIndex P L b hb] at h'
  exact Sum.inr.inj h'

theorem paillierIndex_ne_maskIndex {P : SchemeParams} {L : ℕ} {a : PaillierSlot} {b : MaskSlot}
    (ha : a.Valid P L) (hb : b.Valid P L) : a.index P ≠ b.index P := by
  intro h
  have h' := congrArg (slotAt P) h
  rw [slotAt_paillierIndex P L a ha, slotAt_maskIndex P L b hb] at h'
  cases h'

/-- Every index in the chain is assigned to a valid slot that has this index. -/
theorem slotAt_valid (P : SchemeParams) (L k : ℕ) (hk : k < chainSlots P L) :
    match slotAt P k with
    | .inl s => s.Valid P L ∧ s.index P = k
    | .inr s => s.Valid P L ∧ s.index P = k := by
  by_cases h0 : k = 0
  · subst k
    simp only [slotAt, ↓reduceIte, PaillierSlot.Valid, PaillierSlot.index, and_self]
  unfold chainSlots at hk
  have hp : 0 < layerSlots P := by
    by_contra! hx
    rw [Nat.le_zero.mp hx, mul_zero] at hk
    omega
  let i := (k - 1) / layerSlots P
  let off := (k - 1) % layerSlots P
  have hi : i < L := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have hof : off < layerSlots P := Nat.mod_lt _ hp
  have hsplit : i * layerSlots P + off = k - 1 := by
    rw [add_comm]
    exact Nat.mod_add_div' _ _
  rw [slotAt, ite_eq_right h0]
  change (match slotAtLayer P i off with
    | .inl s => s.Valid P L ∧ s.index P = k
    | .inr s => s.Valid P L ∧ s.index P = k)
  unfold slotAtLayer
  by_cases hkey : off < 4 * P.t
  · rw [ite_eq_left hkey]
    refine ⟨⟨hi, hkey⟩, ?_⟩
    simp only [PaillierSlot.index, keyBitSlot]
    omega
  rw [ite_eq_right hkey]
  have htail : off - 4 * P.t < P.Gamma * transitionSlots P := by
    unfold layerSlots at hof
    omega
  have ht : 0 < transitionSlots P := by
    by_contra! hx
    rw [Nat.le_zero.mp hx, mul_zero] at htail
    omega
  let j := (off - 4 * P.t) / transitionSlots P
  let r := (off - 4 * P.t) % transitionSlots P
  have hj : j < P.Gamma := (Nat.div_lt_iff_lt_mul ht).mpr htail
  have hr : r < transitionSlots P := Nat.mod_lt _ ht
  have hsplit' : j * transitionSlots P + r = off - 4 * P.t := by
    rw [add_comm]
    exact Nat.mod_add_div' _ _
  change (match slotAtTransition P i j r with
    | .inl s => s.Valid P L ∧ s.index P = k
    | .inr s => s.Valid P L ∧ s.index P = k)
  unfold slotAtTransition
  by_cases hmask : r < (rList P.toTransitionParams).length
  · rw [ite_eq_left hmask]
    refine ⟨⟨hi, hj, hmask⟩, ?_⟩
    simp only [MaskSlot.index, maskSlot, transitionStart]
    omega
  · rw [ite_eq_right hmask]
    have htail' : r - (rList P.toTransitionParams).length <
        (monomialSets P.toTransitionParams).length := by
      unfold transitionSlots at hr
      omega
    refine ⟨⟨hi, hj, htail'⟩, ?_⟩
    simp only [PaillierSlot.index, monomialSlot, transitionStart]
    omega

end LevelledHE.Lib.Security

end
