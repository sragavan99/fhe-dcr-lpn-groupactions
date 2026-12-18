module

public import LevelledHE.Statements.lem_se_pair
public import LevelledHE.Lib.SEPairs.Algebra
public import LevelledHE.Lib.Paillier.Phase

@[expose] public section

namespace LevelledHE

open Lib.SEPairs SE
open Cslib.Crypto.Paillier (coe_oneAddUnit)

private theorem se_distToInt_eq_abs {u : ℝ} (hlo : -(1 / 2) ≤ u) (hhi : u < 1 / 2) :
    distToInt u = |u| := by
  simp only [distToInt, round_eq_zero_iff.mpr ⟨hlo, hhi⟩, Int.cast_zero, sub_zero]

private theorem se_distToInt_eq_min {u : ℝ} (hlo : 0 ≤ u) (hhi : u < 1) :
    distToInt u = min u (1 - u) := by
  have hfloor : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro hlo hhi)
  simp only [distToInt, abs_sub_round_eq_min, Int.fract, hfloor, Int.cast_zero, sub_zero]

/-- The phase computation of Part I's `Lib.Paillier.halfTurnPlaintext_phase`, at the pair's
plaintext representative. The lower endpoint also handles the trivial modulus. -/
private theorem se_halfTurn_phase {N : ℕ} (hN : 0 < N) (hodd : Odd N) (b : Bool) :
    SE.plaintextPhase N (N / 2 * b.toNat) b = (b.toNat : ℝ) / (2 * N) := by
  cases b
  · norm_num [SE.plaintextPhase, distToInt]
  · simp only [SE.plaintextPhase, Bool.toNat_true, mul_one, Nat.cast_one]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hhalf : 2 * (N / 2) + 1 = N := by
      have := Nat.odd_iff.mp hodd
      omega
    have hhalf' : 2 * ((N / 2 : ℕ) : ℝ) + 1 = N := by exact_mod_cast hhalf
    have harg : ((N / 2 : ℕ) : ℝ) / N - 1 / 2 = -(1 / (2 * (N : ℝ))) := by
      field_simp
      linarith
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have he : (1 : ℝ) / (2 * N) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hp : (0 : ℝ) < 1 / (2 * N) := by positivity
    rw [harg, se_distToInt_eq_abs (by linarith only [he]) (by linarith only [hp]),
      abs_neg, abs_of_pos hp]

private theorem se_decodeBit_eq_true_iff {N μ : ℕ} (hN : 0 < (N : ℝ)) :
    decodeBit N μ = true ↔ 1 / 4 ≤ (μ : ℝ) / N ∧ (μ : ℝ) / N ≤ 3 / 4 := by
  have h₁ : (N + 3) / 4 ≤ μ ↔ (N : ℝ) ≤ 4 * μ := by
    exact_mod_cast (show (N + 3) / 4 ≤ μ ↔ N ≤ 4 * μ by omega)
  have h₂ : μ ≤ 3 * N / 4 ↔ 4 * (μ : ℝ) ≤ 3 * N := by
    exact_mod_cast (show μ ≤ 3 * N / 4 ↔ 4 * μ ≤ 3 * N by omega)
  rw [decodeBit, decide_eq_true_eq, h₁, h₂, le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith only [hlo, hhi]

/-- The middle-interval test in `Lib.Paillier.decodedBit_eq_of_phaseError_lt` depends
only on the plaintext and its phase. -/
private theorem se_plaintext_decode {N μ : ℕ} (hμ : μ < N) {b : Bool}
    (h : SE.plaintextPhase N μ b < 1 / 4) : decodeBit N μ = b := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le μ).trans_lt hμ
  have hlo : 0 ≤ (μ : ℝ) / N := by positivity
  have hhi : (μ : ℝ) / N < 1 := (div_lt_one hN).mpr (by exact_mod_cast hμ)
  cases b
  · apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨h₁, h₂⟩ := (se_decodeBit_eq_true_iff hN).mp hb
    simp only [SE.plaintextPhase, Bool.toNat_false, Nat.cast_zero, zero_div, sub_zero,
      se_distToInt_eq_min hlo hhi, min_lt_iff] at h
    rcases h with h | h <;> linarith only [h₁, h₂, h]
  · apply (se_decodeBit_eq_true_iff hN).mpr
    have h₁ : -(1 / 2) ≤ (μ : ℝ) / N - 1 / 2 := by linarith only [hlo]
    have h₂ : (μ : ℝ) / N - 1 / 2 < 1 / 2 := by linarith only [hhi]
    simp only [SE.plaintextPhase, Bool.toNat_true, Nat.cast_one,
      se_distToInt_eq_abs h₁ h₂, abs_lt] at h
    constructor <;> linarith only [h.1, h.2]

private theorem se_bitX_eq_decodedBit {N x μ : ℕ} [NeZero N] {c : SE.Pair}
    (hμ : SE.IsPairPlaintext N x c μ) : SE.bitX N x c = decodeBit N μ := by
  have hunit : SE.PairUnit N c := hμ.1
  unfold SE.bitX
  rw [ite_eq_left hunit, hμ.2.2]
  by_cases hN : 1 < N
  · rw [ZMod.one_add_natCast_pow, ZMod.val_one_add_natCast_mul hN, Nat.mod_eq_of_lt hμ.2.1]
    unfold decodeBit
    rw [mul_comm μ N]
    simp only [Nat.add_le_add_iff_left, Nat.mul_le_mul_left_iff (NeZero.pos N)]
  · have h₁ : N = 1 := by have := NeZero.pos N; omega
    subst N
    have h₀ : μ = 0 := by have := hμ.2.1; omega
    subst μ
    decide

theorem lem_se_pair : Statements.lem_se_pair := by
  intro π N x hN
  have hp := (Nat.pow_pos (by decide : 0 < 2) (n := 2 * π.t - 2)).trans_le hN.2.1
  let : NeZero N := ⟨hp.ne'⟩
  refine ⟨⟨residuePow_message, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [messageUnit, coe_oneAddUnit] using (messageUnit N).isUnit
  · exact ZMod.orderOf_one_add_natCast hp
  · exact fun _ _ _ => pairPlaintext_unique
  · exact encryptPair_plaintext x
  · exact fun _ _ _ _ => pairMul_plaintext
  · intro c μ hμ e
    refine ⟨pairPow_plaintext hμ e, ?_⟩
    simpa only [res_mul_reduce] using pairPow_plaintext hμ (res e N : ℤ)
  · intro c b hb
    have h := se_halfTurn_phase hp hN.1 b
    refine ⟨⟨_, hb, h.le⟩, ?_, ?_⟩
    · rwa [SE.phaseError, pairPlaintext_eq hb]
    · cases b
      · simp only [Bool.toNat_false, Nat.cast_zero, zero_div]
        positivity
      · simp only [Bool.toNat_true, Nat.cast_one]
        have hstar : (Nstar π.t : ℝ) ≤ N := by exact_mod_cast hN.2.1
        apply one_div_le_one_div_of_le
        · exact mul_pos (by norm_num) (by exact_mod_cast (Nat.pow_pos (by decide : 0 < 2) :
              0 < Nstar π.t))
        · linarith only [hstar]
  · rintro c b E ⟨μ, hμ, hphase⟩ hE
    rw [SE.decodedBit, pairPlaintext_eq hμ]
    exact se_plaintext_decode hμ.2.1 (hphase.trans_lt hE)
  · intro c μ hμ
    have hd : SE.decodedBit N x c = decodeBit N μ := by rw [SE.decodedBit, pairPlaintext_eq hμ]
    exact ⟨(se_bitX_eq_decodedBit hμ).trans hd.symm, hd⟩

end LevelledHE

end
