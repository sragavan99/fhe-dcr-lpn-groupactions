module

public import LevelledHE.Lib.Paillier.Algebra

/-! Clean Paillier bit encryptions and the middle-half decoding rule. -/

@[expose] public section

namespace LevelledHE.Lib.Paillier

private theorem distToInt_eq_abs {x : ℝ} (hlo : -(1 / 2) ≤ x) (hhi : x < 1 / 2) :
    distToInt x = |x| := by
  have hround := round_eq_zero_iff.mpr ⟨hlo, hhi⟩
  simp only [distToInt, hround, Int.cast_zero, sub_zero]

private theorem distToInt_eq_min {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 1) :
    distToInt x = min x (1 - x) := by
  have hfloor : ⌊x⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    simpa only [Int.cast_zero, zero_add] using (And.intro hlo hhi)
  simp only [distToInt, abs_sub_round_eq_min, Int.fract, hfloor, Int.cast_zero, sub_zero]

private theorem clean_phase_true {N : ℕ} (hN : 1 < N) (hodd : Odd N) :
    distToInt (((N / 2 : ℕ) : ℝ) / N - 1 / 2) = 1 / (2 * N) := by
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hhalf : 2 * (N / 2) + 1 = N := by
    have := Nat.odd_iff.mp hodd
    omega
  have hhalf' : 2 * ((N / 2 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hhalf
  have he : ((N / 2 : ℕ) : ℝ) / N - 1 / 2 = -(1 / (2 * (N : ℝ))) := by
    field_simp
    linarith
  have hle : (1 : ℝ) / (2 * N) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : (0 : ℝ) < 1 / (2 * N) := by positivity
  rw [he, distToInt_eq_abs (by linarith only [hle]) (by linarith only [hpos]),
    abs_neg, abs_of_pos hpos]

/-- The phase bound for any unit whose plaintext is the half-turn representative of `b`. -/
theorem halfTurnPlaintext_phase {t N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hstar : Nstar t ≤ N) (c : ZMod (N ^ 2)) (b : Bool) (hu : IsUnit c)
    (hplain : plaintext N c = (if b then N / 2 else 0)) :
    EncryptsBit N c b ((if b then 1 else 0) / (2 * N)) ∧
      phaseError N c b = (if b then 1 else 0) / (2 * N) ∧
      ((if b then 1 else 0) / (2 * N) : ℝ) ≤ 1 / (2 * Nstar t) := by
  have hphase : phaseError N c b = (if b then 1 else 0) / (2 * N) := by
    rw [phaseError, hplain]
    cases b
    · norm_num [distToInt]
    · exact clean_phase_true hN hodd
  refine ⟨⟨hu, hphase.le⟩, hphase, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false, zero_div]
    positivity
  · simp only [ite_true]
    have hstarPos : 0 < Nstar t := Nat.pow_pos (by decide)
    apply one_div_le_one_div_of_le
    · positivity
    · have hstar' : (Nstar t : ℝ) ≤ N := by exact_mod_cast hstar
      linarith only [hstar']

/-- A clean encryption has phase error exactly `b / (2 * N)`. -/
theorem cleanBitEncrypt_phase {t N : ℕ} [NeZero N] (hN : 1 < N) (hodd : Odd N)
    (hcop : N.Coprime N.totient) (hstar : Nstar t ≤ N) (b : Bool) (ρ : ZMod (N ^ 2))
    (hρ : IsUnit ρ) :
    EncryptsBit N (cleanBitEncrypt N b ρ) b ((if b then 1 else 0) / (2 * N)) ∧
      phaseError N (cleanBitEncrypt N b ρ) b = (if b then 1 else 0) / (2 * N) ∧
      ((if b then 1 else 0) / (2 * N) : ℝ) ≤ 1 / (2 * Nstar t) := by
  let m : ℕ := if b then N / 2 else 0
  have hm : m < N := by
    cases b
    · exact NeZero.pos N
    · exact Nat.div_lt_self (NeZero.pos N) (by decide)
  have hclean : cleanBitEncrypt N b ρ = encrypt N (m : ℤ) ρ := by cases b <;> rfl
  have hu : IsUnit (encrypt N (m : ℤ) ρ) := isUnit_encrypt _ hρ
  have hpt : IsPlaintext N (hu.unit : ZMod (N ^ 2)) m := by
    simpa only [hu.unit_spec, res_eq_val, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
      using isPlaintext_encrypt (m : ℤ) hρ
  have hplain : plaintext N (encrypt N (m : ℤ) ρ) = m := by
    simpa only [hu.unit_spec] using plaintext_eq_of_isPlaintext hcop hpt
  rw [hclean]
  exact halfTurnPlaintext_phase hN hodd hstar _ b hu hplain

private theorem decodeBit_eq_true_iff {N μ : ℕ} (hN : 0 < (N : ℝ)) :
    decodeBit N μ = true ↔ 1 / 4 ≤ (μ : ℝ) / N ∧ (μ : ℝ) / N ≤ 3 / 4 := by
  have hlo : (N + 3) / 4 ≤ μ ↔ (N : ℝ) ≤ 4 * μ := by
    exact_mod_cast (show (N + 3) / 4 ≤ μ ↔ N ≤ 4 * μ by omega)
  have hhi : μ ≤ 3 * N / 4 ↔ 4 * (μ : ℝ) ≤ 3 * N := by
    exact_mod_cast (show μ ≤ 3 * N / 4 ↔ 4 * μ ≤ 3 * N by omega)
  rw [decodeBit, decide_eq_true_eq, hlo, hhi, le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith only [hl, hh]

/-- A unit with phase error strictly below a quarter turn decodes to the indicated bit. -/
theorem decodedBit_eq_of_phaseError_lt {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (c : ZMod (N ^ 2)) (b : Bool) (E : ℝ) (h : EncryptsBit N c b E) (hE : E < 1 / 4) :
    decodedBit N c = b := by
  obtain ⟨u, rfl⟩ := h.1
  obtain ⟨μ, hμ, -⟩ := existsUnique_isPlaintext hcop u
  have hplain := plaintext_eq_of_isPlaintext hcop hμ
  have hphase : distToInt ((μ : ℝ) / N - (if b then 1 / 2 else 0)) < 1 / 4 := by
    simpa only [phaseError, hplain] using h.2.trans_lt hE
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hμNonneg : 0 ≤ (μ : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN.le
  have hμLtOne : (μ : ℝ) / N < 1 := (div_lt_one hN).mpr (by exact_mod_cast hμ.1)
  rw [decodedBit, hplain]
  cases b
  · apply Bool.eq_false_iff.mpr
    intro hbit
    obtain ⟨hlo, hhi⟩ := (decodeBit_eq_true_iff hN).mp hbit
    simp only [Bool.false_eq_true, ite_false, sub_zero, distToInt_eq_min hμNonneg hμLtOne,
      min_lt_iff] at hphase
    rcases hphase with h | h <;> linarith only [hlo, hhi, h]
  · apply (decodeBit_eq_true_iff hN).mpr
    have hlo : -(1 / 2) ≤ (μ : ℝ) / N - 1 / 2 := by linarith only [hμNonneg]
    have hhi : (μ : ℝ) / N - 1 / 2 < 1 / 2 := by linarith only [hμLtOne]
    simp only [ite_true, distToInt_eq_abs hlo hhi, abs_lt] at hphase
    constructor <;> linarith only [hphase.1, hphase.2]

end LevelledHE.Lib.Paillier

end
