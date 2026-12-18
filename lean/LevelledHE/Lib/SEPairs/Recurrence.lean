module

public import LevelledHE.Statements.lem_se_recurrence
public import LevelledHE.Proofs.lem_se_one_slot
public import LevelledHE.Proofs.lem_se_pair
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Lib.SEPairs.Parameters
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace LevelledHE.Lib.SEPairs

private theorem params_K_le_Kstar {π : SE.TransitionParams} (ha : π.Admissible) : π.K ≤ π.Kstar := by
  have hs : π.P ⊆ Finset.Icc 1 π.Kstar := fun p hp =>
    Finset.mem_Icc.mpr ⟨(ha.prime_P p hp).pos, ha.le_Kstar p hp⟩
  simpa [SE.TransitionParams.K] using Finset.card_le_card hs

private theorem nstar_ge {π : SE.TransitionParams} (ha : π.Admissible) : (128 : ℝ) ≤ Nstar π.t := by
  have h : 2 ^ 7 ≤ Nstar π.t := by
    apply Nat.pow_le_pow_right (by decide)
    have ht := ha.t_ge
    omega
  exact_mod_cast h

private theorem init_nonneg (π : SE.TransitionParams) : 0 ≤ SE.initialErrorBound π := by
  unfold SE.initialErrorBound
  positivity

private theorem recurrence_mono (π : SE.TransitionParams) : Monotone (SE.errorBound π) := by
  intro a b hab
  have hbase : (1 : ℝ) ≤ ((SE.B0 π + 1 : ℕ) : ℝ) := by simp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (by omega)) (init_nonneg π)

private theorem init_le_bound (π : SE.TransitionParams) (h : ℕ) :
    SE.initialErrorBound π ≤ SE.errorBound π h := by
  have hb : (1 : ℝ) ≤ ((SE.B0 π + 1 : ℕ) : ℝ) := by simp
  simpa only [SE.errorBound, one_mul] using
    mul_le_mul_of_nonneg_right (one_le_pow₀ hb) (init_nonneg π)

private theorem half_turn_le_bound (π : SE.TransitionParams) (h : ℕ) :
    1 / (2 * (Nstar π.t : ℝ)) ≤ SE.errorBound π h := by
  refine le_trans ?_ (init_le_bound π h)
  rw [div_mul_eq_div_div, SE.initialErrorBound]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith [show (0 : ℝ) ≤ SE.numMonomials π by positivity, sq_nonneg (π.Kstar : ℝ)]

private theorem errorStep_le_bound (π : SE.TransitionParams) (h : ℕ) :
    (SE.B0 π : ℝ) * SE.errorBound π h + SE.initialErrorBound π ≤ SE.errorBound π (h + 1) := by
  calc
    _ ≤ (SE.B0 π : ℝ) * SE.errorBound π h + SE.errorBound π h :=
      add_le_add le_rfl (init_le_bound π h)
    _ = _ := by
      rw [show SE.errorBound π (h + 1) = ((SE.B0 π + 1 : ℕ) : ℝ) * SE.errorBound π h by
        simp only [SE.errorBound, pow_succ _ (h + 1)]; ring]
      push_cast
      ring

/-- Bound the NAND and identity phase estimates by the next term of the geometric envelope.
This is the short-exponent form of the numerical induction in
`Lib.Slots.recurrence_of_one_slot`. -/
private theorem gate_error_bounds {π : SE.TransitionParams} (ha : π.Admissible) {h : ℕ}
    (hsmall : SE.errorBound π h ≤ 1 / 32) :
    let E' := SE.errorBound π h + (π.K : ℝ) / (Nstar π.t : ℝ) ^ 2
    let A := SE.numMonomials π / (2 * (Nstar π.t : ℝ))
    (4 * (π.K + 4 : ℝ) * E' + 2 * E' ^ 2 + A ≤ SE.errorBound π (h + 1)) ∧
      E' + A ≤ SE.errorBound π (h + 1) := by
  intro E' A
  let Ns : ℝ := Nstar π.t
  let B : ℝ := SE.B0 π
  let K : ℝ := π.K
  let Kstar : ℝ := π.Kstar
  have hNs128 : 128 ≤ Ns := nstar_ge ha
  have hNs : 0 < Ns := by linarith
  have hK : K ≤ Kstar := by
    change (π.K : ℝ) ≤ (π.Kstar : ℝ)
    exact_mod_cast params_K_le_Kstar ha
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hKs : 1 ≤ Kstar := by
    obtain ⟨P, hP⟩ := ha.nonempty_P
    change (1 : ℝ) ≤ (π.Kstar : ℝ)
    have h : 1 ≤ π.Kstar := (ha.prime_P P hP).pos.trans_le (ha.le_Kstar P hP)
    exact_mod_cast h
  have hKsN : Kstar ≤ Ns := by
    have h : π.Kstar ≤ Nstar π.t :=
      ha.Kstar_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    change (π.Kstar : ℝ) ≤ (Nstar π.t : ℝ)
    exact_mod_cast h
  have hB : B = 16 * (Kstar + 4) := by simp [B, Kstar, SE.B0]
  have hBpos : 0 ≤ B := by rw [hB]; linarith
  have hE'₀ : 0 ≤ E' := add_nonneg ((init_nonneg π).trans (init_le_bound π h)) (by positivity)
  have hdelta : K / Ns ^ 2 ≤ 1 / 32 := calc
    _ ≤ Ns / Ns ^ 2 := div_le_div_of_nonneg_right (hK.trans hKsN) (sq_nonneg _)
    _ = 1 / Ns := by field_simp
    _ ≤ 1 / 32 := by (gcongr; linarith)
  have hE'le : E' ≤ 1 / 4 := by
    change SE.errorBound π h + K / Ns ^ 2 ≤ _
    linarith
  have hsq : 2 * E' ^ 2 ≤ E' / 2 := by nlinarith [mul_nonneg hE'₀ (sub_nonneg.mpr hE'le)]
  have hcoeff : 4 * (K + 4) + 1 / 2 ≤ B := by rw [hB]; linarith
  have hbudget : B * (K / Ns ^ 2) ≤ Kstar ^ 2 / Ns := calc
    _ ≤ (Ns * Kstar) * (Kstar / Ns ^ 2) := by
      have hBK : B ≤ Ns * Kstar := by
        rw [hB]
        nlinarith [mul_nonneg (sub_nonneg.mpr hNs128) (show 0 ≤ Kstar by linarith)]
      gcongr
    _ = _ := by field_simp
  have hJ : (0 : ℝ) ≤ SE.numMonomials π := by positivity
  have hA : A ≤ (SE.numMonomials π : ℝ) / Ns := by
    change (SE.numMonomials π : ℝ) / (2 * Ns) ≤ _
    (gcongr; linarith)
  have hpad : 0 ≤ (2 : ℝ) / Ns := by positivity
  have hcost : B * (K / Ns ^ 2) + A ≤ SE.initialErrorBound π := by
    unfold SE.initialErrorBound
    change _ ≤ ((SE.numMonomials π + π.Kstar ^ 2 + 2 : ℕ) : ℝ) / Ns
    push_cast
    rw [add_div, add_div]
    change _ ≤ _ + Kstar ^ 2 / Ns + 2 / Ns
    linarith
  have hnand : 4 * (K + 4) * E' + 2 * E' ^ 2 + A ≤ SE.errorBound π (h + 1) := calc
    _ ≤ (4 * (K + 4) + 1 / 2) * E' + A := by linarith only [hsq]
    _ ≤ B * E' + A := by gcongr
    _ = B * SE.errorBound π h + (B * (K / Ns ^ 2) + A) := by
      change B * (SE.errorBound π h + K / Ns ^ 2) + A = _
      ring
    _ ≤ _ := (add_le_add le_rfl hcost).trans (errorStep_le_bound π h)
  refine ⟨hnand, le_trans ?_ hnand⟩
  nlinarith [mul_nonneg hK₀ hE'₀, sq_nonneg E']

private theorem encryptsBit_le {N x : ℕ} {c : SE.Pair} {b : Bool} {E E' : ℝ}
    (hc : SE.EncryptsBit N x c b E) (hE : E ≤ E') : SE.EncryptsBit N x c b E' := by
  obtain ⟨μ, hμ, hphase⟩ := hc
  exact ⟨μ, hμ, hphase.trans hE⟩

/-- Apply the one-slot bounds to existing wires at each level, following Part I's
`Lib.Slots.recurrence_of_one_slot`. The pair and plaintext decoders agree at each wire. -/
theorem se_recurrence_of_one_slot : Statements.lem_se_recurrence := by
  intro lam tests π Γ hΓ C hC hlayers _ N x keys hN hkeys bits inputs _ hinputs henc coins hreads h hh
  have ha : π.Admissible := ((lem_se_admissible lam (lam_pos_of_tests tests)).2.2 tests).1
  have hbound (h : ℕ) (hh : h ≤ Γ) : SE.errorBound π h ≤ 1 / 32 :=
    (recurrence_mono π hh).trans hΓ
  have hdecode (h : ℕ) (hh : h ≤ Γ) (c : SE.Pair) (b : Bool)
      (hc : SE.EncryptsBit N (x h) c b (SE.errorBound π h)) :
      SE.bitX N (x h) c = b ∧ SE.decodedBit N (x h) c = b := by
    have hpair := (lem_se_pair π N (x h) hN).2.2.2.2.2.2
    have hb := hpair.1 c b _ hc ((hbound h hh).trans_lt (by norm_num))
    obtain ⟨μ, hμ, _⟩ := hc
    exact ⟨(hpair.2 c μ hμ).1.trans hb, hb⟩
  induction h with
  | zero =>
    refine ⟨hinputs, hbound 0 hh, fun k hk => ?_⟩
    have hc := encryptsBit_le (henc k hk) (half_turn_le_bound π 0)
    exact ⟨hc, hdecode 0 hh _ _ hc⟩
  | succ h ih =>
    have hlt : h < Γ := hh
    have hlevel : h < C.levels := hlayers.symm ▸ hlt
    have hprev := (ih hlt.le).2.2
    have hrec := hbound h hlt.le
    have hsmall : SE.errorBound π h ≤ 1 / 8 := hrec.trans (by norm_num)
    obtain ⟨hkey, hkeyN, hsrc, hdst⟩ := hkeys h hlt
    obtain ⟨_, hnand, hid, hconst⟩ := lem_se_one_slot lam tests (keys h) hkey
    rw [hkeyN, hsrc, hdst] at hnand hid
    rw [hkeyN, hdst] at hconst
    let layer := C.layers.getD h []
    let below := SE.runSlots (fun h => (keys h).pub) C inputs coins h
    let vals := C.valuesAt bits h
    refine ⟨by simp only [SE.runSlots, List.length_mapIdx, LeveledCircuit.width],
      hbound (h + 1) hh, fun k hk => ?_⟩
    change k < layer.length at hk
    let gate := layer.getD k (.const false)
    have hgate : gate ∈ layer := by
      rw [show gate = layer[k] by exact List.getD_eq_getElem layer (.const false) hk]
      exact List.getElem_mem hk
    have hread := hreads h hlevel k hk
    have hdeps (i : ℕ) (hi : i ∈ gate.reads) :
        SE.EncryptsBit N (x h) (below.getD i (1, 1)) (vals.getD i false) (SE.errorBound π h) :=
      (hprev i (hC h hlevel gate hgate i hi)).1
    have hstep := gate_error_bounds ha hrec
    have hwire : SE.EncryptsBit N (x (h + 1))
        (SE.slotOutput (keys h).pub (SE.slotOfGate below gate) (coins h k))
        (gate.eval vals) (SE.errorBound π (h + 1)) := by
      change SE.SlotReadsInInterval (keys h) (coins h k) (SE.slotOfGate below gate) at hread
      cases hgate' : gate with
      | nand i j =>
        have hi := hdeps i (by simp [hgate', LevelGate.reads])
        have hj := hdeps j (by simp [hgate', LevelGate.reads])
        refine encryptsBit_le (hnand _ _ _ _ _ _ hsmall hi hj ?_) hstep.1
        simpa only [hgate', SE.slotOfGate] using hread
      | id i =>
        have hi := hdeps i (by simp [hgate', LevelGate.reads])
        refine encryptsBit_le (hid _ _ _ _ hsmall hi ?_) hstep.2
        simpa only [hgate', SE.slotOfGate] using hread
      | const b =>
        exact encryptsBit_le (hconst b (coins h k)).2 (half_turn_le_bound π (h + 1))
    have hout : (SE.runSlots (fun h => (keys h).pub) C inputs coins (h + 1)).getD k (1, 1) =
        SE.slotOutput (keys h).pub (SE.slotOfGate below gate) (coins h k) := by
      let f := fun j g => SE.slotOutput (keys h).pub (SE.slotOfGate below g) (coins h j)
      change (layer.mapIdx f).getD k (1, 1) = f k gate
      rw [List.getD_eq_getElem _ _ (by simpa using hk : k < (layer.mapIdx f).length),
        List.getElem_mapIdx, show gate = layer[k] from List.getD_eq_getElem _ _ hk]
    have hval : (C.valuesAt bits (h + 1)).getD k false = gate.eval vals := by
      change (layer.map (LevelGate.eval vals)).getD k false = gate.eval vals
      rw [List.getD_eq_getElem _ _ (by simpa using hk : k < (layer.map (LevelGate.eval vals)).length),
        List.getElem_map, show gate = layer[k] from List.getD_eq_getElem _ _ hk]
    dsimp only
    rw [hout, hval]
    exact ⟨hwire, hdecode (h + 1) hh _ _ hwire⟩

end LevelledHE.Lib.SEPairs

end
