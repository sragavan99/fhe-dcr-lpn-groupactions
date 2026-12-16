module

public import LevelledHE.Lib.Security.Slots

/-! The factor dependencies of a Paillier slot in the chain. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStep.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open LevelledHE.Lib.Secure

/-- A place at which KeyGen samples a pair of factors. -/
inductive ModulusPlace where
  | boundary (layer : ℕ)
  | inner (layer transition : ℕ)
  deriving DecidableEq

/-- The terminal inner modulus of a layer is an alias for the next boundary modulus. -/
def transitionModulusPlace (P : SchemeParams) (i h : ℕ) : ModulusPlace :=
  if h < P.Gamma then .inner i h else .boundary (i + 1)

/-- The key whose factors hide the ciphertext at a Paillier slot. -/
def paillierModulusPlace (P : SchemeParams) : PaillierSlot → ModulusPlace
  | .challenge => .boundary 0
  | .keyBit i _ => transitionModulusPlace P i 0
  | .monomial i h _ => transitionModulusPlace P i (h + 1)

/-- Every encrypted key bit using the factors of the selected modulus lies after the cut. -/
theorem keyBit_after_paillier_of_same_place (P : SchemeParams) {L i j : ℕ} {s : PaillierSlot}
    (hs : s.Valid P L) (h : paillierModulusPlace P s = .boundary i) :
    s.index P < keyBitSlot P i j := by
  cases s with
  | challenge =>
    simp only [paillierModulusPlace, ModulusPlace.boundary.injEq] at h
    subst i
    simp [PaillierSlot.index, keyBitSlot]
  | keyBit k l =>
    simp only [paillierModulusPlace, transitionModulusPlace] at h
    split at h
    · cases h
    · have hi := ModulusPlace.boundary.inj h
      subst i
      have hlt := keyBitSlot_lt P (L := k + 1) (by omega : k < k + 1) hs.2
      simpa only [PaillierSlot.index, keyBitSlot, chainSlots] using
        hlt.trans_le (Nat.le_add_right (1 + (k + 1) * layerSlots P) j)
  | monomial k m l =>
    simp only [paillierModulusPlace, transitionModulusPlace] at h
    split at h
    · cases h
    · have hi := ModulusPlace.boundary.inj h
      subst i
      have hlt := monomialSlot_lt P (L := k + 1) (by omega : k < k + 1) hs.2.1 hs.2.2
      simpa only [PaillierSlot.index, keyBitSlot, chainSlots] using
        hlt.trans_le (Nat.le_add_right (1 + (k + 1) * layerSlots P) j)

/-- Every masked exponent using the factors of the selected modulus lies after the cut. -/
theorem mask_after_paillier_of_same_place (P : SchemeParams) {L i h j : ℕ} {s : PaillierSlot}
    (hs : s.Valid P L) (hp : paillierModulusPlace P s = .inner i h) :
    s.index P < maskSlot P i h j := by
  cases s with
  | challenge => cases hp
  | keyBit k l =>
    simp only [paillierModulusPlace, transitionModulusPlace] at hp
    split at hp
    · obtain ⟨hi, hh⟩ := ModulusPlace.inner.inj hp
      subst i
      subst h
      have hl := hs.2
      simp only [PaillierSlot.index, keyBitSlot, maskSlot, transitionStart, Nat.zero_mul,
        Nat.add_zero]
      omega
    · cases hp
  | monomial k m l =>
    simp only [paillierModulusPlace, transitionModulusPlace] at hp
    split at hp
    · obtain ⟨hi, hh⟩ := ModulusPlace.inner.inj hp
      subst i
      subst h
      have hl := hs.2.2
      simp only [PaillierSlot.index, monomialSlot, maskSlot, transitionStart, Nat.succ_mul,
        transitionSlots]
      omega
    · cases hp

/-- The two adjacent cuts agree on the real/uniform choice at every other ciphertext. -/
theorem paillier_kept_eq_of_ne (P : SchemeParams) {L : ℕ} {s s' : PaillierSlot}
    (hs : s.Valid P L) (hs' : s'.Valid P L) (hne : s' ≠ s) :
    (s'.index P < s.index P + 1) ↔ (s'.index P < s.index P) := by
  have hn : s'.index P ≠ s.index P := by
    intro h
    apply hne
    have h' := slotAt_paillierIndex P L s' hs'
    rw [h, slotAt_paillierIndex P L s hs] at h'
    exact Sum.inl.inj h'.symm
  omega

/-- The two adjacent cuts agree on the real/uniform choice at every mask. -/
theorem mask_kept_eq_at_paillier (P : SchemeParams) {L : ℕ} {s : PaillierSlot} {m : MaskSlot}
    (hs : s.Valid P L) (hm : m.Valid P L) :
    (m.index P < s.index P + 1) ↔ (m.index P < s.index P) := by
  have hn : m.index P ≠ s.index P := by
    intro h
    have h' := slotAt_maskIndex P L m hm
    rw [h, slotAt_paillierIndex P L s hs] at h'
    cases h'
  omega

end LevelledHE.Lib.Security

end
