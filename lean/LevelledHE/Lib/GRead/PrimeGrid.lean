module

public import LevelledHE.Defs.G.Params
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

namespace LevelledHE.Lib.GRead

open G

private theorem trial_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    ((List.range' 2 (n - 2)).all fun d => n % d != 0) = true ↔ n.Prime := by
  rw [List.all_eq_true, Nat.prime_def_lt']
  simp only [List.mem_range'_1, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_sub_of_le hn, and_iff_right hn]
  simp only [and_imp]

theorem nextPrime_spec (lower : ℕ) :
    lower ≤ nextPrime lower ∧ (nextPrime lower).Prime ∧
      ∀ q : ℕ, lower ≤ q → q.Prime → nextPrime lower ≤ q := by
  let start := max 2 lower
  let trial := fun n : ℕ => (List.range' 2 (n - 2)).all fun d => n % d != 0
  have hs : 2 ≤ start := le_max_left _ _
  have hl : lower ≤ start := le_max_right _ _
  obtain ⟨w, hwprime, hwgt, hwle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul start (by omega)
  have hw : trial w = true := (trial_iff_prime (by omega)).mpr hwprime
  cases hf : (List.range' start (start + 1)).find? trial with
  | none =>
    have h := (List.find?_range'_eq_none.mp hf) w (by omega) (by omega)
    simp [hw] at h
  | some q =>
    obtain ⟨hq, hmem, hmin⟩ := List.find?_range'_eq_some.mp hf
    have hqstart := (List.mem_range'_1.mp hmem).1
    have he : nextPrime lower = q := by
      change ((List.range' start (start + 1)).find? trial).getD start = q
      simp [hf]
    rw [he]
    refine ⟨hl.trans hqstart, (trial_iff_prime (hs.trans hqstart)).mp hq, ?_⟩
    intro a ha hap
    by_contra! hlt
    have hstart : start ≤ a := max_le hap.two_le ha
    have h := hmin a hstart hlt
    have hat : trial a = true := (trial_iff_prime hap.two_le).mpr hap
    simp [hat] at h

theorem nextPrime_two : nextPrime 2 = 2 :=
  le_antisymm ((nextPrime_spec 2).2.2 2 le_rfl Nat.prime_two) (nextPrime_spec 2).1

theorem nextPrime_nth_succ (n : ℕ) :
    nextPrime (Nat.nth Nat.Prime n + 1) = Nat.nth Nat.Prime (n + 1) := by
  have hnext := nextPrime_spec (Nat.nth Nat.Prime n + 1)
  have hlt := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)
  refine le_antisymm (hnext.2.2 _ hlt (Nat.prime_nth_prime _)) ?_
  by_contra! h
  exact (Nat.not_succ_le_self _) (hnext.1.trans (Nat.le_nth_of_lt_nth_succ h hnext.2.1))

private theorem crtGo_length_le (threshold fuel lower product : ℕ) :
    (crtPrimes.go threshold fuel lower product).length ≤ fuel := by
  induction fuel generalizing lower product with
  | zero => simp [crtPrimes.go]
  | succ fuel ih =>
    rw [crtPrimes.go]
    split
    · simp
    · exact Nat.succ_le_succ (ih _ _)

private theorem crtGo_cover (threshold fuel lower product : ℕ)
    (h : threshold ≤ product * 2 ^ fuel) :
    threshold ≤ product * (crtPrimes.go threshold fuel lower product).prod := by
  induction fuel generalizing lower product with
  | zero => simpa [crtPrimes.go] using h
  | succ fuel ih =>
    rw [crtPrimes.go]
    split
    · simpa
    · rw [List.prod_cons, ← mul_assoc]
      apply ih
      have hp := (nextPrime_spec lower).2.1.two_le
      calc
        threshold ≤ product * 2 ^ (fuel + 1) := h
        _ = product * 2 * 2 ^ fuel := by rw [pow_succ']; ac_rfl
        _ ≤ product * nextPrime lower * 2 ^ fuel := by gcongr

private theorem crtGo_enum (threshold fuel lower product i : ℕ)
    (h : nextPrime lower = Nat.nth Nat.Prime i)
    (k : ℕ) (hk : k < (crtPrimes.go threshold fuel lower product).length) :
    (crtPrimes.go threshold fuel lower product)[k] = Nat.nth Nat.Prime (i + k) := by
  induction fuel generalizing lower product i k with
  | zero => simp [crtPrimes.go] at hk
  | succ fuel ih =>
    by_cases hstop : threshold ≤ product
    · simp [crtPrimes.go, hstop] at hk
    · cases k with
      | zero => simpa [crtPrimes.go, hstop] using h
      | succ k =>
        simp only [crtPrimes.go, hstop, ite_false, List.length_cons] at hk
        simp only [crtPrimes.go, hstop, ite_false, List.getElem_cons_succ]
        rw [show i + (k + 1) = i + 1 + k by omega]
        exact ih _ _ _ (h ▸ nextPrime_nth_succ i) _ (Nat.lt_of_succ_lt_succ hk)

theorem prime_eq_nth (p : Grid) (k : Fin p.r) : p.prime k = Nat.nth Nat.Prime k.val := by
  have h : nextPrime 2 = Nat.nth Nat.Prime 0 := nextPrime_two.trans Nat.nth_prime_zero_eq_two.symm
  change p.primes[k.val] = Nat.nth Nat.Prime k.val
  unfold Grid.primes crtPrimes
  exact (crtGo_enum _ _ _ _ 0 h _ k.isLt).trans (congrArg (Nat.nth Nat.Prime) (Nat.zero_add _))

theorem grid_prime (p : Grid) (k : Fin p.r) : (p.prime k).Prime := by
  rw [prime_eq_nth]
  exact Nat.prime_nth_prime _

theorem grid_prime_strictMono (p : Grid) : StrictMono p.prime :=
  fun i j hij => by
    rw [prime_eq_nth, prime_eq_nth]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hij

theorem grid_Q_ge (p : Grid) : 2 ^ 14 * p.b ≤ p.Q := by
  unfold Grid.Q Grid.primes crtPrimes
  simpa only [Nat.one_mul] using crtGo_cover (2 ^ 14 * p.b) (Nat.clog 2 (2 ^ 14 * p.b)) 2 1
    (by simpa only [Nat.one_mul] using Nat.le_pow_clog (by decide : 1 < 2) (2 ^ 14 * p.b))

theorem grid_primes_ne_nil (p : Grid) (hb : 1 ≤ p.b) : p.primes ≠ [] := by
  intro he
  have h := grid_Q_ge p
  simp only [Grid.Q, he, List.prod_nil] at h
  omega

theorem grid_r_pos (p : Grid) (hb : 1 ≤ p.b) : 0 < p.r :=
  List.length_pos_iff.mpr (grid_primes_ne_nil p hb)

private theorem Q_dropLast_lt (threshold fuel lower product : ℕ)
    (h : crtPrimes.go threshold fuel lower product ≠ []) :
    product * (crtPrimes.go threshold fuel lower product).dropLast.prod < threshold := by
  induction fuel generalizing lower product with
  | zero => simp [crtPrimes.go] at h
  | succ fuel ih =>
    by_cases hs : threshold ≤ product
    · simp [crtPrimes.go, hs] at h
    · rw [crtPrimes.go, ite_eq_right hs]
      let tail := crtPrimes.go threshold fuel (nextPrime lower + 1) (product * nextPrime lower)
      by_cases ht : tail = []
      · change product * (nextPrime lower :: tail).dropLast.prod < threshold
        simpa [ht] using Nat.lt_of_not_ge hs
      · rw [List.dropLast_cons_of_ne_nil ht, List.prod_cons, ← mul_assoc]
        exact ih _ _ ht

theorem grid_Q_dropLast_lt (p : Grid) (hb : 1 ≤ p.b) :
    p.primes.dropLast.prod < 2 ^ 14 * p.b := by
  simpa only [Grid.primes, crtPrimes, one_mul] using
    Q_dropLast_lt (2 ^ 14 * p.b) (Nat.clog 2 (2 ^ 14 * p.b)) 2 1 (grid_primes_ne_nil p hb)

theorem grid_r_le (p : Grid) : p.r ≤ 14 + p.j := by
  unfold Grid.r Grid.primes crtPrimes
  refine (crtGo_length_le _ _ _ _).trans (Nat.clog_le_of_le_pow ?_)
  rw [pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.le_succ p.b).trans (Nat.le_pow_clog (by decide) _))

theorem lastPrime_eq_prime (p : Grid) (hb : 1 ≤ p.b) :
    p.lastPrime = p.prime ⟨p.r - 1, by have := grid_r_pos p hb; omega⟩ := by
  have hn := grid_primes_ne_nil p hb
  rw [Grid.lastPrime, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn,
    Option.getD_some, List.getLast_eq_getElem]
  rfl

theorem grid_lastPrime_prime (p : Grid) (hb : 1 ≤ p.b) : p.lastPrime.Prime := by
  rw [lastPrime_eq_prime p hb]
  exact grid_prime p _

theorem grid_prime_le_lastPrime (p : Grid) (hb : 1 ≤ p.b) (k : Fin p.r) :
    p.prime k ≤ p.lastPrime := by
  rw [lastPrime_eq_prime p hb]
  exact (grid_prime_strictMono p).monotone (by change k.val ≤ p.r - 1; omega)

theorem grid_prime_dvd_Q (p : Grid) (k : Fin p.r) : p.prime k ∣ p.Q := by
  exact List.dvd_prod (List.getElem_mem k.isLt)

theorem grid_Q_lt (p : Grid) (hb : 1 ≤ p.b) : p.Q < 2 ^ 14 * p.b * p.lastPrime := by
  have hn := grid_primes_ne_nil p hb
  have he : p.Q = p.primes.dropLast.prod * p.lastPrime := by
    simp only [Grid.Q, Grid.lastPrime, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hn, Option.getD_some]
    conv_lhs => rw [← List.dropLast_concat_getLast hn]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right (grid_Q_dropLast_lt p hb) (grid_lastPrime_prime p hb).pos

private theorem centralBinom_le_pow_primeCounting (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ (Nat.primeCounting (2 * n)) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    n.centralBinom = ∏ q ∈ Finset.range (2 * n + 1), q ^ n.centralBinom.factorization q :=
      (Nat.prod_pow_factorization_centralBinom n).symm
    _ = ∏ q ∈ Nat.primesLE (2 * n), q ^ n.centralBinom.factorization q := by
      symm
      apply Finset.prod_subset
      · exact Finset.filter_subset _ _
      · intro q hq hnq
        have hnp : ¬q.Prime := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
        rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    _ ≤ ∏ _q ∈ Nat.primesLE (2 * n), (2 * n) := by
      apply Finset.prod_le_prod
      intro q _
      exact Nat.pow_factorization_choose_le (by omega)
    _ = _ := Finset.prod_const _

theorem nth_prime_le_square {r : ℕ} (hr : 0 < r) :
    Nat.nth Nat.Prime (r - 1) ≤ 32 * r ^ 2 := by
  let n := 16 * r ^ 2
  have hn : 0 < n := by positivity
  have h2n : 2 * n = 32 * r ^ 2 := by dsimp [n]; ring
  suffices hc : r ≤ Nat.primeCounting (2 * n) by
    rw [← h2n]
    have hlt : r - 1 < Nat.count Nat.Prime (2 * n + 1) := by
      change r - 1 < Nat.primeCounting (2 * n)
      omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hlt)
  by_contra! hc
  have hbase : 2 * n ≤ 2 ^ (16 * r) := by
    rw [h2n]
    calc
      32 * r ^ 2 ≤ 32 * (2 ^ r) ^ 2 := by gcongr; exact Nat.le_of_lt (Nat.lt_two_pow_self)
      _ = 2 ^ (5 + 2 * r) := by rw [← pow_mul, pow_add]; ring_nf
      _ ≤ 2 ^ (16 * r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : n.centralBinom < 2 ^ n := calc
    n.centralBinom ≤ (2 * n) ^ Nat.primeCounting (2 * n) :=
      centralBinom_le_pow_primeCounting n hn
    _ ≤ (2 ^ (16 * r)) ^ Nat.primeCounting (2 * n) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (16 * r * Nat.primeCounting (2 * n)) := (pow_mul _ _ _).symm
    _ < 2 ^ n := by
      apply Nat.pow_lt_pow_right (by decide)
      have hm := Nat.mul_lt_mul_of_pos_left hc (show 0 < 16 * r by positivity)
      simpa only [n, pow_two, ← mul_assoc] using hm
  have hsmall : 2 * n ≤ 2 ^ n := by
    have hlarge : 2 ≤ n := by dsimp [n]; nlinarith
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_right 2
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hl := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have hbad : 2 ^ n * 2 ^ n < 2 ^ n * 2 ^ n :=
    calc
      2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; rfl
      _ ≤ 2 * n * n.centralBinom := hl
      _ < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_le_of_lt hsmall hu (by positivity)
  exact (lt_irrefl _ hbad)

theorem grid_lastPrime_le (p : Grid) (hb : 1 ≤ p.b) : p.lastPrime ≤ 32 * p.r ^ 2 := by
  rw [lastPrime_eq_prime p hb, prime_eq_nth]
  exact nth_prime_le_square (grid_r_pos p hb)

theorem grid_primes_sum_le (p : Grid) (hb : 1 ≤ p.b) : p.primes.sum ≤ 32 * p.r ^ 3 := by
  have hmax : ∀ q ∈ p.primes, q ≤ p.lastPrime := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    exact grid_prime_le_lastPrime p hb ⟨k, hk⟩
  have hsum {l : List ℕ} (h : ∀ q ∈ l, q ≤ p.lastPrime) :
      l.sum ≤ l.length * p.lastPrime := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simpa only [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add (h q List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem q hx)))
  calc
    p.primes.sum ≤ p.r * p.lastPrime := hsum hmax
    _ ≤ p.r * (32 * p.r ^ 2) := Nat.mul_le_mul_left _ (grid_lastPrime_le p hb)
    _ = _ := by ring

end LevelledHE.Lib.GRead

end
