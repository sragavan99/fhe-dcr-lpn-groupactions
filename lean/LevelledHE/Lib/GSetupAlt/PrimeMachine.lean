module

public import LevelledHE.Lib.GRead.GridBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G

private def primeCandidates (b : ℕ) : List ℕ :=
  (List.range (32 * (14 + b) ^ 2 + 1)).filter fun n => decide n.Prime

private theorem grid_primes_pairwise (p : Grid) : p.primes.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact GRead.grid_prime_strictMono p (show (⟨i, hi⟩ : Fin p.r) < ⟨j, hj⟩ from hij)

private theorem grid_primes_eq_range_filter (p : Grid) (hb : 1 ≤ p.b) :
    p.primes = (List.range (p.lastPrime + 1)).filter (fun n => decide n.Prime) := by
  apply (grid_primes_pairwise p).eq_of_mem_iff (List.pairwise_lt_range.filter _)
  intro q
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨Nat.lt_succ_of_le (GRead.grid_prime_le_lastPrime p hb ⟨i, hi⟩),
      GRead.grid_prime p ⟨i, hi⟩⟩
  · rintro ⟨hq, hprime⟩
    rw [GRead.lastPrime_eq_prime p hb, GRead.prime_eq_nth, ← Nat.nth_count hprime] at hq
    have hi : Nat.count Nat.Prime q ≤ p.r - 1 :=
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (Nat.le_of_lt_succ hq)
    let i : Fin p.r := ⟨Nat.count Nat.Prime q, by have := GRead.grid_r_pos p hb; omega⟩
    have he : p.prime i = q := (GRead.prime_eq_nth p i).trans (Nat.nth_count hprime)
    rw [← he]
    exact List.getElem_mem i.isLt

private theorem primeCandidate_prefix (b : ℕ) (hb : 1 ≤ b) :
    (Grid.mk b).primes <+: primeCandidates b := by
  let p : Grid := ⟨b⟩
  have hle : p.lastPrime ≤ 32 * (14 + b) ^ 2 :=
    (GRead.grid_lastPrime_le p hb).trans (Nat.mul_le_mul_left 32
      (Nat.pow_le_pow_left ((GRead.grid_r_le p).trans
        (Nat.add_le_add_left (GRead.grid_j_le p) 14)) 2))
  have hrange : List.range (p.lastPrime + 1) <+: List.range (32 * (14 + b) ^ 2 + 1) := by
    apply List.prefix_iff_eq_take.mpr
    simp only [List.length_range, List.take_range, min_eq_left (Nat.succ_le_succ hle)]
  change p.primes <+: _
  rw [grid_primes_eq_range_filter p hb]
  exact hrange.filter _

private def firstProductPrefix (threshold : ℕ) (xs : List ℕ) : List ℕ :=
  xs.take ((List.range xs.length).findIdx fun i => decide (threshold ≤ (xs.take i).prod))

private theorem firstProductPrefix_eq {threshold : ℕ} {xs ys : List ℕ}
    (hp : ys <+: xs) (hpos : ∀ q ∈ ys, 0 < q)
    (hfull : threshold ≤ ys.prod) (hshort : ys.dropLast.prod < threshold) :
    firstProductPrefix threshold xs = ys := by
  have htake := (List.prefix_iff_eq_take.mp hp).symm
  have hsmall (i : ℕ) (hi : i < ys.length) : (xs.take i).prod < threshold := by
    have ht : xs.take i = ys.take i := by
      rw [← htake]
      rw [List.take_take, min_eq_left hi.le]
    rw [ht]
    apply lt_of_le_of_lt _ hshort
    rw [List.dropLast_eq_take]
    have hsub := (List.take_prefix_take_left (l := ys) (show i ≤ ys.length - 1 by omega)).sublist
    apply Nat.le_of_dvd _ hsub.prod_dvd_prod
    exact List.prod_pos fun q hq => hpos q (List.mem_of_mem_take hq)
  have hlen := hp.length_le
  unfold firstProductPrefix
  have he : ((List.range xs.length).findIdx fun i => decide (threshold ≤ (xs.take i).prod)) =
      ys.length := by
    by_cases hlt : ys.length < xs.length
    · apply (List.findIdx_eq (by simpa only [List.length_range] using hlt)).mpr
      simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨(congrArg List.prod htake).symm ▸ hfull, fun i hi => (hsmall i hi).not_ge⟩
    · have heq : xs.length = ys.length := by omega
      have hl : ys.length = (List.range xs.length).length := heq.symm.trans List.length_range.symm
      rw [hl]
      apply List.findIdx_eq_length_of_false
      intro i hi
      simp only [List.mem_range] at hi
      simpa only [decide_eq_false_iff_not] using (hsmall i (heq ▸ hi)).not_ge
  rw [he, htake]

private theorem bounded_grid_primes_eq (b : ℕ) :
    firstProductPrefix (2 ^ 14 * b) (primeCandidates b) = (Grid.mk b).primes := by
  by_cases hb : 1 ≤ b
  · apply firstProductPrefix_eq (primeCandidate_prefix b hb) _ (GRead.grid_Q_ge ⟨b⟩)
      (GRead.grid_Q_dropLast_lt ⟨b⟩ hb)
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    exact (GRead.grid_prime ⟨b⟩ ⟨i, hi⟩).pos
  · have h0 : b = 0 := by omega
    subst b
    simp only [firstProductPrefix, Grid.primes, crtPrimes, Nat.mul_zero, show Nat.clog 2 0 = 0 from rfl,
      crtPrimes.go, Nat.zero_le, decide_true]
    cases hs : primeCandidates 0 <;> simp [List.range_succ_eq_map, List.findIdx_cons]

theorem gridPrimes_unary :
    ComputableInPolyTime (fun b => (Grid.mk b).primes) encUnary (encList encUnary) := by
  have hlimit : ComputableInPolyTime (fun b => 32 * (14 + b) ^ 2 + 1) encUnary encUnary :=
    unary_add' (unary_mul' (const 32) ((unary_pow 2).comp (unary_add' (const 14) id'))) (const 1)
  have hc : ComputableInPolyTime primeCandidates encUnary (encList encUnary) :=
    (filter unary_decide_prime).comp (range.comp hlimit)
  have hT : ComputableInPolyTime (fun b : ℕ => 2 ^ 14 * b) encUnary encNat :=
    binary_mul' (const (2 ^ 14)) unary_to_binary
  have hb := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hprod := binary_prod.comp (reencodeList (listTakeWithInput (hc.comp hb) hi) unary_to_binary)
  have hcmp : ComputableInPolyTime (fun p : ℕ × ℕ =>
      decide (2 ^ 14 * p.1 ≤ ((primeCandidates p.1).take p.2).prod))
      (encProd encUnary encUnary) encBool :=
    binary_le' (hT.comp hb) hprod
  have hsearch := findIdxWithInput
    (pred := fun b i => decide (2 ^ 14 * b ≤ ((primeCandidates b).take i).prod)) (range.comp ((length_list encUnary).comp hc)) hcmp
  exact (listTakeWithInput hc hsearch).of_enc_eq fun b =>
    congrArg (encList encUnary) (bounded_grid_primes_eq b).symm

end LevelledHE.Lib.GSetupAlt
end
