module

public import LevelledHE.Lib.SESecurity.SimulatorWord

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits SE

namespace SimulatorContext

def pair (S : SimulatorContext) (pos : ChainPosition) (i : ℕ) (a : S.Input) : Pair :=
  if i + 1 = S.j then
    let μ := S.plaintext pos a
    (a.field 3, ((a.field 4 : ZMod (a.modulus ^ 2)) * (1 + (a.modulus : ZMod (a.modulus ^ 2))) ^ μ).val)
  else if i + 1 < S.j then
    encryptPair a.modulus (a.field 1) (S.power pos.keyIndex a) (S.plaintext pos a)
      (S.drawRange i 0 (a.modulus ^ 2) a)
  else seddhRandomPairAt a.modulus (a.field 1)
    (S.drawRange i 0 (a.modulus ^ 2) a) (S.drawRange i 1 (a.modulus ^ 2) a)
    (S.drawRange i 2 a.modulus a)

theorem drawRange_lt (S : SimulatorContext) (i slot m : ℕ) (hm : 0 < m) (a : S.Input) :
    S.drawRange i slot m a < m := cappedRangeWithCoins_lt _ _ hm _

theorem drawRange_sq_lt_word (S : SimulatorContext) (i slot : ℕ) (a : S.Input) :
    S.drawRange i slot (a.modulus ^ 2) a < 2 ^ S.w := by
  have hN := a.modulus_one_lt
  exact (S.drawRange_lt i slot _ (by positivity) a).trans (S.modulus_sq_lt_word a)

theorem drawRange_modulus_lt_word (S : SimulatorContext) (i slot : ℕ) (a : S.Input) :
    S.drawRange i slot a.modulus a < 2 ^ S.w :=
  (S.drawRange_lt i slot _ (Nat.zero_lt_one.trans a.modulus_one_lt) a).trans (S.field_lt_word 0 a)

private theorem residuePow_lt (S : SimulatorContext) (x e : S.Input → ℕ) (a : S.Input) :
    x a ^ e a % a.modulus ^ 2 < a.modulus ^ 2 := by
  have hN := a.modulus_one_lt
  exact Nat.mod_lt _ (by positivity)

private theorem val_shift_nat (N z μ : ℕ) (hN : 0 < N) :
    z * ((1 + N) ^ μ % N ^ 2) % N ^ 2 =
      ((z : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ μ).val := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  rw [← ZMod.val_natCast, Nat.cast_mul, ← ZMod.val_natCast (n := N ^ 2),
    ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Apply the plaintext factor to a residue already computed by the simulator. -/
@[no_expose] def shiftWord (S : SimulatorContext) {z e : S.Input → ℕ} {sz se : ℕ}
    (Z : S.Word z sz) (E : S.Word e se) (hz : ∀ a, z a < a.modulus ^ 2)
    (he : ∀ a, e a < 2 ^ S.w) :
    S.Word (fun a => ((z a : ZMod (a.modulus ^ 2)) * (1 + (a.modulus : ZMod (a.modulus ^ 2))) ^ e a).val)
      (sz + se + 289 * S.w ^ 3) := by
  let F := S.powWord S.onePlusModulus E onePlusModulus_lt_sq he
  have hF (a : S.Input) : (1 + a.modulus) ^ e a % a.modulus ^ 2 < a.modulus ^ 2 :=
    residuePow_lt S (fun a => 1 + a.modulus) e a
  refine ((S.mulWord Z F hz hF).changeValue fun a => val_shift_nat _ _ _
    (Nat.zero_lt_one.trans a.modulus_one_lt)).increaseCost ?_
  have hw := S.w_le_w_sq
  have hw' := S.w_sq_le_cube
  omega

private theorem randomPair_eq_shift {N g r s a : ℕ} (hN : 0 < N) :
    seddhRandomPairAt N g r s a =
      (publicPower N g r,
        ((↑(g ^ s % N ^ 2) : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ a).val) := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  unfold seddhRandomPairAt
  rw [← ZMod.val_natCast (n := N ^ 2), ZMod.natCast_zmod_val, Nat.cast_pow]

private def emitPair (S : SimulatorContext) {x y : S.Input → ℕ} {sx sy : ℕ}
    (X : S.Word x sx) (Y : S.Word y sy) :
    S.Output (fun a => pairWord S.p.t (x a, y a)) (8 * S.p.t) (sx + sy) :=
  ((OutputBlock.emit (X.sliceLow S.q_le_w)).append
      (OutputBlock.emit (Y.sliceLow S.q_le_w))).changeWidth (by omega)

private theorem honestPair_eq_shift {N g h μ ρ : ℕ} (hN : 0 < N) :
    encryptPair N g h μ ρ =
      (publicPower N g ρ,
        ((↑(h ^ ρ % N ^ 2) : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ μ).val) := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  unfold encryptPair publicPower
  rw [← ZMod.val_natCast (n := N ^ 2), ZMod.natCast_zmod_val, Nat.cast_pow]
  simp only [residuePow, Nat.cast_add, Nat.cast_one]

/-- Compute one chain pair, using only the planted pair at the target position.
The earlier positions use an honest ciphertext and the later ones use independent
random-side pairs. -/
@[no_expose] noncomputable def pairOutput (S : SimulatorContext) (pos : ChainPosition) (i : ℕ)
    (hp : pos ∈ S.positions) (hi : i < S.p.U S.L) :
    S.Output (fun a => pairWord S.p.t (S.pair pos i a)) (8 * S.p.t) (2048 * S.w ^ 3) := by
  have hw := S.w_le_w_sq
  have hw' := S.w_sq_le_cube
  by_cases hj : i + 1 = S.j
  · let A := ChainInput.fieldBlock S.p S.L 3
    let B := S.shiftWord (ChainInput.fieldBlock S.p S.L 4) (S.plaintextWord pos hp)
      (fun a => a.residue_lt 4 (by decide)) (S.plaintext_lt_word pos)
    let R := (emitPair S A B).changeValue (g := fun a => pairWord S.p.t (S.pair pos i a))
      (fun a => by simp only [pair, ite_eq_left hj])
    exact ⟨R.circuit, R.size_le.trans (by omega), R.evaluate⟩
  · let r := S.rangeWord i 0 hi hj (by decide) true
    let A := S.powWord (ChainInput.fieldBlock S.p S.L 1) r
      (fun a => a.residue_lt 1 (by decide)) (S.drawRange_sq_lt_word i 0)
    by_cases hlt : i + 1 < S.j
    · have hKey : pos.keyIndex < S.p.M S.L :=
        keyIndex_lt_of_mem_chainPositions (by unfold SE.SchemeParams.M; omega) hp
      let base := S.powerWord pos.keyIndex hKey
      let high := S.powWord base r (S.power_lt pos.keyIndex) (S.drawRange_sq_lt_word i 0)
      have hHigh (a : S.Input) :
          S.power pos.keyIndex a ^ S.drawRange i 0 (a.modulus ^ 2) a % a.modulus ^ 2 < a.modulus ^ 2 :=
        residuePow_lt S (S.power pos.keyIndex) _ a
      let B := S.shiftWord high (S.plaintextWord pos hp) hHigh (S.plaintext_lt_word pos)
      let R := (emitPair S A B).changeValue (g := fun a => pairWord S.p.t (S.pair pos i a)) (fun a => by
        rw [pair, ite_eq_right hj, ite_eq_left hlt, honestPair_eq_shift (Nat.zero_lt_one.trans a.modulus_one_lt),
          publicPower_eq_nat]
        simp only [ite_true])
      exact ⟨R.circuit, R.size_le.trans (by omega), R.evaluate⟩
    · let s := S.rangeWord i 1 hi hj (by decide) true
      let u := S.rangeWord i 2 hi hj (by decide) false
      let high := S.powWord (ChainInput.fieldBlock S.p S.L 1) s
        (fun a => a.residue_lt 1 (by decide)) (S.drawRange_sq_lt_word i 1)
      have hHigh (a : S.Input) :
          (a.field 1) ^ S.drawRange i 1 (a.modulus ^ 2) a % a.modulus ^ 2 < a.modulus ^ 2 :=
        residuePow_lt S (ChainInput.field 1) _ a
      let B := S.shiftWord high u hHigh (S.drawRange_modulus_lt_word i 2)
      let R := (emitPair S A B).changeValue (g := fun a => pairWord S.p.t (S.pair pos i a)) (fun a => by
        rw [pair, ite_eq_right hj, ite_eq_right hlt, randomPair_eq_shift (Nat.zero_lt_one.trans a.modulus_one_lt),
          publicPower_eq_nat]
        simp only [Bool.false_eq_true, ite_false, ite_true])
      exact ⟨R.circuit, R.size_le.trans (by omega), R.evaluate⟩

end SimulatorContext

end LevelledHE.Lib.SESecurity

end
