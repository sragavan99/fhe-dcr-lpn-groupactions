module

public import LevelledHE.Statements.lem_recurrence
public import LevelledHE.Statements.lem_one_slot
public import LevelledHE.Statements.lem_paillier
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error estimates and wire induction for the slot recurrence. -/

@[expose] public section

namespace LevelledHE.Lib.Slots

open LevelledHE

variable {π : TransitionParams}

private theorem K_le_Kstar (hπ : π.Admissible) : π.K ≤ π.Kstar := by
  have hsub : π.P ⊆ Finset.Icc 1 π.Kstar := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hπ.prime_P p hp).pos, hπ.le_Kstar p hp⟩
  simpa [TransitionParams.K] using Finset.card_le_card hsub

private theorem four_le_Kstar (hπ : π.Admissible) : 4 ≤ π.Kstar := by
  by_contra! h
  have hsub : π.P ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have h₂ := (hπ.prime_P p hp).two_le
    have h₃ := hπ.le_Kstar p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hQ : π.Q ≤ 6 := by
    have hprod := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun p => p)
      hsub (by simp) (by simp)
    simpa [TransitionParams.Q] using hprod
  have hpow : 2 ^ 3 ≤ TransitionParams.crtProductBound π.t π.Kstar := by
    unfold TransitionParams.crtProductBound
    apply Nat.pow_le_pow_right (by decide)
    have ht := hπ.t_ge
    have hmul := Nat.mul_le_mul_left (4 * π.t) (Nat.le_add_right (4 * π.t)
      (Nat.clog 2 (π.Kstar + 1)))
    nlinarith
  exact (hpow.trans_lt hπ.Q_gt).not_ge (hQ.trans (by decide))

private theorem nstar_pos (t : ℕ) : 0 < (Nstar t : ℝ) := by
  unfold Nstar
  positivity

private theorem thirtyTwo_le_nstar (hπ : π.Admissible) : 32 ≤ (Nstar π.t : ℝ) := by
  have h : 2 ^ 5 ≤ Nstar π.t := by
    apply Nat.pow_le_pow_right (by decide)
    have ht := hπ.t_ge
    omega
  exact_mod_cast h

private theorem K_le_nstar (hπ : π.Admissible) : (π.K : ℝ) ≤ Nstar π.t := by
  have h : π.K ≤ Nstar π.t := by
    apply ((K_le_Kstar hπ).trans hπ.Kstar_lt.le).trans
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact_mod_cast h

private noncomputable def initialError (π : TransitionParams) : ℝ :=
  ((numMonomials π : ℝ) + (π.Kstar : ℝ) ^ 2 + 2) / Nstar π.t

private theorem initialError_nonneg : 0 ≤ initialError π := by
  unfold initialError
  positivity

private theorem half_inv_nstar_le : 1 / (2 * (Nstar π.t : ℝ)) ≤ initialError π := by
  rw [div_mul_eq_div_div, initialError]
  apply div_le_div_of_nonneg_right _ (nstar_pos π.t).le
  have hJ : (0 : ℝ) ≤ numMonomials π := by positivity
  linarith [sq_nonneg (π.Kstar : ℝ)]

private theorem errorBound_eq (h : ℕ) :
    errorBound π h = ((B0 π : ℝ) + 1) ^ (h + 1) * initialError π := by
  simp only [errorBound, initialError, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_assoc]

private theorem initialError_le (h : ℕ) : initialError π ≤ errorBound π h := by
  rw [errorBound_eq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by simp : (1 : ℝ) ≤ (B0 π : ℝ) + 1))
    (initialError_nonneg (π := π))

private theorem errorBound_mono : Monotone (errorBound π) := by
  intro h Γ hle
  rw [errorBound_eq, errorBound_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.succ_le_succ hle))
    initialError_nonneg

private theorem errorBound_succ (h : ℕ) :
    (B0 π : ℝ) * errorBound π h + initialError π ≤ errorBound π (h + 1) := by
  calc
    _ ≤ (B0 π : ℝ) * errorBound π h + errorBound π h :=
      add_le_add_right (initialError_le h) _
    _ = errorBound π (h + 1) := by
      rw [errorBound_eq (h + 1), pow_succ, errorBound_eq h]
      ring

private theorem nand_error_le (hπ : π.Admissible) {h : ℕ} (hE : errorBound π h ≤ 1 / 32) :
    let J : ℝ := numMonomials π
    let Ns : ℝ := Nstar π.t
    let K : ℝ := π.K
    let E' := errorBound π h + K / Ns ^ 2
    4 * (K + 4) * E' + 2 * E' ^ 2 + J / (2 * Ns) ≤ errorBound π (h + 1) := by
  intro J Ns K E'
  have hNs : 0 < Ns := nstar_pos _
  have hNs32 : 32 ≤ Ns := thirtyTwo_le_nstar hπ
  have hK : K ≤ (π.Kstar : ℝ) := by dsimp [K]; exact_mod_cast K_le_Kstar hπ
  have hKstar : (4 : ℝ) ≤ π.Kstar := by exact_mod_cast four_le_Kstar hπ
  have hB : (B0 π : ℝ) = 16 * ((π.Kstar : ℝ) + 4) := by simp [B0]
  have hE'₀ : 0 ≤ E' := add_nonneg ((initialError_nonneg (π := π)).trans (initialError_le h))
    (by dsimp [K]; positivity)
  have hsmall : K / Ns ^ 2 ≤ 1 / 32 := calc
    K / Ns ^ 2 ≤ Ns / Ns ^ 2 :=
      div_le_div_of_nonneg_right (K_le_nstar hπ) (sq_nonneg Ns)
    _ = 1 / Ns := by field_simp
    _ ≤ 1 / 32 := (div_le_div_iff_of_pos_left zero_lt_one hNs (by norm_num : (0 : ℝ) < 32)).mpr hNs32
  have hsq : 2 * E' ^ 2 ≤ E' / 2 := by
    have hE'₁ : E' ≤ 1 / 4 := by dsimp [E']; linarith
    nlinarith [mul_nonneg hE'₀ (sub_nonneg.mpr hE'₁)]
  have hcoeff : 4 * (K + 4) + 1 / 2 ≤ (B0 π : ℝ) := by
    rw [hB]
    linarith
  have hbudget : (B0 π : ℝ) * ((π.Kstar : ℝ) / Ns ^ 2) ≤ (π.Kstar : ℝ) ^ 2 / Ns := calc
    _ ≤ 32 * π.Kstar * ((π.Kstar : ℝ) / Ns ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hB]
      linarith
    _ ≤ Ns * π.Kstar * ((π.Kstar : ℝ) / Ns ^ 2) := by
      gcongr
    _ = (π.Kstar : ℝ) ^ 2 / Ns := by field_simp
  have hround : J / (2 * Ns) ≤ J / Ns := by
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    exact div_le_div_of_nonneg_left hJ hNs (by linarith)
  calc
    _ ≤ (4 * (K + 4) + 1 / 2) * E' + J / (2 * Ns) := by linarith only [hsq]
    _ ≤ (B0 π : ℝ) * E' + J / (2 * Ns) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hcoeff hE'₀) _
    _ ≤ (B0 π : ℝ) * errorBound π h + (B0 π : ℝ) * ((π.Kstar : ℝ) / Ns ^ 2) + J / (2 * Ns) := by
      dsimp [E']
      rw [← mul_add]
      gcongr
    _ ≤ (B0 π : ℝ) * errorBound π h + initialError π := by
      change _ ≤ (B0 π : ℝ) * errorBound π h + (J + (π.Kstar : ℝ) ^ 2 + 2) / Ns
      rw [add_div, add_div]
      have htwo : (0 : ℝ) ≤ 2 / Ns := by positivity
      linarith only [hbudget, hround, htwo]
    _ ≤ _ := errorBound_succ h

private theorem id_error_le (hπ : π.Admissible) {h : ℕ} (hE : errorBound π h ≤ 1 / 32) :
    errorBound π h + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 +
      (numMonomials π : ℝ) / (2 * Nstar π.t) ≤ errorBound π (h + 1) := by
  apply le_trans _ (nand_error_le hπ hE)
  have hE' : 0 ≤ errorBound π h + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2 :=
    add_nonneg (initialError_nonneg.trans (initialError_le h)) (by positivity)
  have hK : (0 : ℝ) ≤ π.K := by positivity
  nlinarith [mul_nonneg hE' hK, sq_nonneg (errorBound π h + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2)]

private theorem encryptsBit_mono {N : ℕ} {c : ZMod (N ^ 2)} {b : Bool} {E F : ℝ}
    (hc : EncryptsBit N c b E) (hEF : E ≤ F) : EncryptsBit N c b F :=
  ⟨hc.1, hc.2.trans hEF⟩

/-- Apply the one-slot bound to each wire, using well-formedness to locate its operands. -/
theorem recurrence_of_one_slot (oneSlot : Statements.lem_one_slot)
    (paillier : Statements.lem_paillier) : Statements.lem_recurrence := by
  intro π hπ Γ hΓ C hC hlevels _ N keys hN₀ hkeys x inputs _ hinputs henc coins hreads h hle
  have hbound : ∀ h ≤ Γ, errorBound π h ≤ 1 / 32 :=
    fun h hle => (errorBound_mono hle).trans hΓ
  have ht : 3 ≤ π.t := by have := hπ.t_ge; omega
  have hdecode {h : ℕ} (hmod : IsModulus π.t (N h)) {c : ZMod (N h ^ 2)} {b : Bool}
      (hle : h ≤ Γ) (hc : EncryptsBit (N h) c b (errorBound π h)) :
      decodedBit (N h) c = b :=
    (paillier π.t (N h) ht hmod).2.2.2.2.2.2.2.2 c b _ hc
      ((hbound h hle).trans_lt (by norm_num))
  induction h with
  | zero =>
    refine ⟨hinputs, fun k hk => ?_⟩
    have hc := encryptsBit_mono (henc k hk) (half_inv_nstar_le.trans (initialError_le 0))
    exact ⟨hc, hbound 0 hle, hdecode hN₀ hle hc⟩
  | succ h ih =>
    have hlt : h < Γ := hle
    have hlevel : h < C.levels := hlevels.symm ▸ hlt
    have hprev := (ih hlt.le).2
    have hrec : errorBound π h ≤ 1 / 32 := hbound h hlt.le
    have hsmall : errorBound π h ≤ 1 / 8 := hrec.trans (by norm_num)
    obtain ⟨hkey, hN, hN'⟩ := hkeys h hlt
    obtain ⟨_, hnand, hid, hconst⟩ := oneSlot π hπ (keys h) hkey
    rw [hN, hN'] at hnand hid
    rw [hN'] at hconst
    let layer := C.layers.getD h []
    let below := runSlots (fun h => (keys h).pub) C inputs coins h
    let vals := C.valuesAt x h
    refine ⟨by simp only [runSlots, List.length_mapIdx, LeveledCircuit.width], fun k hk => ?_⟩
    change k < layer.length at hk
    let gate := layer.getD k (.const false)
    have hgate : gate ∈ layer := by
      rw [show gate = layer[k] by exact List.getD_eq_getElem layer (.const false) hk]
      exact List.getElem_mem hk
    have hread := hreads h hlevel k hk
    have hdeps (i : ℕ) (hi : i ∈ gate.reads) :
        EncryptsBit (N h) (below.getD i 0) (vals.getD i false) (errorBound π h) :=
      (hprev i (hC h hlevel gate hgate i hi)).1
    have hwire : EncryptsBit (N (h + 1))
        (slotOutput (keys h).pub (gate.toSlot below) (coins h k))
        (gate.eval vals) (errorBound π (h + 1)) := by
      change SlotReadsInInterval (keys h) (coins h k) (gate.toSlot below) at hread
      cases hgate' : gate with
      | nand i j =>
        have hi := hdeps i (by simp [hgate', LevelGate.reads])
        have hj := hdeps j (by simp [hgate', LevelGate.reads])
        refine encryptsBit_mono (hnand _ _ _ _ _ _ hsmall hi hj ?_) (nand_error_le hπ hrec)
        simpa only [hgate', LevelGate.toSlot] using hread
      | id i =>
        have hi := hdeps i (by simp [hgate', LevelGate.reads])
        refine encryptsBit_mono (hid _ _ _ _ hsmall hi ?_) (id_error_le hπ hrec)
        simpa only [hgate', LevelGate.toSlot] using hread
      | const b =>
        exact encryptsBit_mono (hconst b (coins h k)).2
          (half_inv_nstar_le.trans (initialError_le (h + 1)))
    have hout : (runSlots (fun h => (keys h).pub) C inputs coins (h + 1)).getD k 0 =
        slotOutput (keys h).pub (gate.toSlot below) (coins h k) := by
      let f := fun j (g : LevelGate) => slotOutput (keys h).pub (g.toSlot below) (coins h j)
      change (layer.mapIdx f).getD k 0 = f k gate
      rw [List.getD_eq_getElem _ _ (by simpa using hk : k < (layer.mapIdx f).length),
        List.getElem_mapIdx, show gate = layer[k] from List.getD_eq_getElem _ _ hk]
    have hval : (C.valuesAt x (h + 1)).getD k false = gate.eval vals := by
      change (layer.map (LevelGate.eval vals)).getD k false = gate.eval vals
      rw [List.getD_eq_getElem _ _ (by simpa using hk : k < (layer.map (LevelGate.eval vals)).length),
        List.getElem_map, show gate = layer[k] from List.getD_eq_getElem _ _ hk]
    rw [hout, hval]
    exact ⟨hwire, hbound (h + 1) hle, hdecode (hN' ▸ hkey.modulus') hle hwire⟩

end LevelledHE.Lib.Slots

end
