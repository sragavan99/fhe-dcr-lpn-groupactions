module

public import LevelledHE.Lib.GRead.GridBounds
public import LevelledHE.Defs.G.GateInput
public import LevelledHE.Lib.GLevelled.WordLength
public import CslibFrontier.Computability.WordRAM.Time
import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib.WordRAM
open Lib.GLevelled (bundleWord_length)

theorem gateExpansionInput_length (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
    (gateExpansionInput p F left right).length = 8 + 2 * p.c * laneWidth p := by
  simp only [gateExpansionInput, List.length_append, List.length_cons, List.length_nil,
    List.length_map, gateTruthTable, List.length_ofFn, bundleWord_length]
  ring

private theorem grid_prime_index_le (p : Grid) (k : Fin p.r) : k.val + 1 ≤ p.prime k := by
  obtain ⟨i, hi⟩ := k
  induction i with
  | zero => exact (grid_prime p ⟨0, hi⟩).two_le.trans' (show 1 ≤ 2 by decide)
  | succ i ih =>
    have hlt : p.prime ⟨i, Nat.lt_of_succ_lt hi⟩ < p.prime ⟨i + 1, hi⟩ :=
      grid_prime_strictMono p (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have hle : i + 1 ≤ p.prime ⟨i, Nat.lt_of_succ_lt hi⟩ := ih (Nat.lt_of_succ_lt hi)
    change i + 1 + 1 ≤ p.prime ⟨i + 1, hi⟩
    omega

theorem grid_factorial_le_dropLastProd (p : Grid) : (p.r - 1).factorial ≤ p.primes.dropLast.prod := by
  let L := p.primes.dropLast
  have hL : L.length = p.r - 1 := List.length_dropLast
  change (p.r - 1).factorial ≤ L.prod
  rw [← hL, Nat.factorial_eq_prod_range_add_one, ← Fin.prod_univ_eq_prod_range]
  conv_rhs => rw [← List.ofFn_get L, List.prod_ofFn]
  refine Finset.prod_le_prod ?_
  intro i _
  have hi : i.val < p.primes.length := by have := i.isLt; change _ < p.r; omega
  have he : L.get i = p.primes[i.val] := List.getElem_dropLast i.isLt
  exact he ▸ grid_prime_index_le p ⟨i.val, hi⟩

private theorem grid_uBits_le_log (p : Grid) :
    p.uBits ≤ 13 + Nat.log 2 p.r := by
  unfold Grid.uBits
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.r
  have hc : Nat.clog 2 (2 ^ 24 * p.r) ≤ 25 + Nat.log 2 p.r := by
    apply Nat.clog_le_of_le_pow
    rw [show 25 + Nat.log 2 p.r = 24 + (Nat.log 2 p.r + 1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ h₁.le
  omega

/-- The grid passes need logarithmic address width in the actor width, by the factorial
lower bound for the product before the last CRT prime. -/
theorem grid_W_le_log_b (p : Grid) (hb : 1 ≤ p.b) : p.W ≤ 361800 * (Nat.log 2 p.b + 1) := by
  let m := (p.r - 1) / 2
  have hr : 0 < p.r := grid_r_pos p hb
  have hr₁ : p.r ≤ 2 * (m + 1) := by omega
  have hlogr : Nat.log 2 p.r ≤ 1 + Nat.log 2 (m + 1) := by
    apply (Nat.log_mono_right hr₁).trans_eq
    rw [mul_comm, Nat.log_mul_base (by decide) (by omega), add_comm]
  have hu := (grid_uBits_le_log p).trans (Nat.add_le_add_left hlogr _)
  have hf := grid_factorial_le_dropLastProd p
  have hpt := grid_Q_dropLast_lt p hb
  have hpow : (m + 1) ^ m ≤ (p.r - 1).factorial := calc
    _ ≤ m.factorial * (m + 1) ^ m := by
      nth_rw 1 [← one_mul ((m + 1) ^ m)]
      exact Nat.mul_le_mul_right _ (Nat.factorial_pos m)
    _ ≤ (m + m).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ _ := Nat.factorial_le (by omega)
  have hl : m * Nat.log 2 (m + 1) ≤ 14 + Nat.log 2 p.b := by
    have hlow : 2 ^ (m * Nat.log 2 (m + 1)) ≤ (m + 1) ^ m := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
    have hhi : 2 ^ 14 * p.b < 2 ^ (14 + (Nat.log 2 p.b + 1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlow.trans_lt
      (hpow.trans_lt (hf.trans_lt (hpt.trans hhi))))
    omega
  unfold Grid.W Grid.c
  by_cases hm : m = 0
  · have hlogm : Nat.log 2 (m + 1) = 0 := by simp [hm]
    rw [hlogm] at hu
    have hsmall : p.r ≤ 2 := by omega
    refine le_trans ?_ (show 361800 ≤ 361800 * (Nat.log 2 p.b + 1) by omega)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 402 hsmall)).trans
      (show 402 * 2 * p.uBits ≤ 361800 by omega)
  · have hpos : 1 ≤ Nat.log 2 (m + 1) := Nat.log_pos (by decide) (by omega)
    have hu' : p.uBits ≤ 15 * Nat.log 2 (m + 1) := by omega
    have hr' : p.r ≤ 4 * m := by omega
    calc
      _ ≤ 402 * (4 * m) * (15 * Nat.log 2 (m + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr') hu'
      _ = 24120 * (m * Nat.log 2 (m + 1)) := by ring
      _ ≤ _ := by omega

private theorem length_ge_b (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) : p.b ≤ (gateExpansionInput p F left right).length := by
  rw [gateExpansionInput_length]
  have hj : 1 ≤ Nat.clog 2 p.Q := by
    have h := grid_Q_ge p
    apply (Nat.lt_clog_iff_pow_lt (by decide)).mpr
    norm_num
    omega
  have hw : p.b ≤ laneWidth p := by
    unfold laneWidth
    calc
      p.b ≤ p.b * Nat.clog 2 p.Q := by simpa using Nat.mul_le_mul_left p.b hj
      _ ≤ _ := by omega
  unfold Grid.c
  omega

private theorem grid_r_le_primes_sum (p : Grid) : p.r ≤ p.primes.sum := by
  change p.primes.length ≤ p.primes.sum
  have h := List.ofFn_get p.primes
  rw [← h, List.sum_ofFn]
  simp only [List.length_ofFn]
  calc
    _ = ∑ _k : Fin p.primes.length, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun k _ => p.prime_pos k)

private theorem grid_inputs_le_inputLength (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (v : ℕ) (hv : v ∈ gateExpansionInput p F left right) :
    v ≤ (gateExpansionInput p F left right).length := by
  have hu : 1 ≤ p.uBits := grid_uBits_pos p hb
  have hs : 1 ≤ p.primes.sum := (grid_r_pos p hb).trans_le (grid_r_le_primes_sum p)
  have hr : p.r ≤ laneWidth p := (grid_r_le_primes_sum p).trans
    ((by simpa using Nat.mul_le_mul_right p.primes.sum hu : p.primes.sum ≤ p.uBits * p.primes.sum).trans
      (by unfold laneWidth; omega))
  have ht : p.uBits ≤ laneWidth p :=
    (by simpa using Nat.mul_le_mul_left p.uBits hs : p.uBits ≤ p.uBits * p.primes.sum).trans
      (by unfold laneWidth; omega)
  rw [gateExpansionInput_length]
  simp only [gateExpansionInput, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map] at hv
  rcases hv with (rfl | rfl | rfl | rfl) | ⟨bit, _, rfl⟩ <;> unfold Grid.c at * <;> try omega
  cases bit <;> simp [P2.bitNat]
  omega

/-- At every constant workspace multiplier, one logarithmic width fits the input and the
workspace of the exhaustive Boolean gate expansion. -/
theorem gateExpansionInput_fits (C : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (p : Grid), 1 ≤ p.b →
      ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
        let input := gateExpansionInput p F left right
        let w := logWidth K input.length
        InputFits w input ∧ Fits w (input.length + C * 2 ^ p.W * (p.W + 1)) := by
  refine ⟨723600 + C + 2, by omega, ?_⟩
  intro p hb F left right
  let input := gateExpansionInput p F left right
  let n := input.length
  let L := Nat.log 2 n + 1
  have hn : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hW : p.W ≤ 361800 * L := (grid_W_le_log_b p hb).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (length_ge_b p hb F left right))))
  have hmul : C * 2 ^ p.W * (p.W + 1) ≤ 2 ^ (C + 2 * p.W) := calc
    _ ≤ 2 ^ C * 2 ^ p.W * 2 ^ p.W := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le) (Nat.lt_two_pow_self (n := p.W))
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hmid : C + 2 * p.W ≤ (723600 + C + 1) * L := by
    have hc : C ≤ C * L := by simpa using Nat.mul_le_mul_left C hL
    have h := Nat.mul_le_mul_left 2 hW
    rw [← Nat.mul_assoc] at h
    norm_num at h
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hLmid : L ≤ (723600 + C + 1) * L := by
    simpa using Nat.mul_le_mul_right L (show 1 ≤ 723600 + C + 1 by omega)
  have hfit : Fits (logWidth (723600 + C + 2) n) (n + C * 2 ^ p.W * (p.W + 1)) := by
    change _ < 2 ^ ((723600 + C + 2) * L)
    calc
      _ < 2 ^ ((723600 + C + 1) * L) + 2 ^ ((723600 + C + 1) * L) := by
        exact Nat.add_lt_add_of_lt_of_le (hn.trans_le (Nat.pow_le_pow_right (by decide) hLmid))
          (hmul.trans (Nat.pow_le_pow_right (by decide) hmid))
      _ ≤ _ := by
        rw [← two_mul, ← pow_succ']
        apply Nat.pow_le_pow_right (by decide)
        rw [show (723600 + C + 2) * L = (723600 + C + 1) * L + L by ring]
        exact Nat.add_le_add_left hL _
  refine ⟨⟨hfit.of_le (Nat.le_add_right n _), ?_⟩, hfit⟩
  intro v hv
  exact hfit.of_le ((grid_inputs_le_inputLength p hb F left right v hv).trans (Nat.le_add_right n _))

end LevelledHE.Lib.GRead

end
