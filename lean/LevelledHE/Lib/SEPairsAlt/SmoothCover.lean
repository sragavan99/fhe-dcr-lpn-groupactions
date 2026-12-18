module

public import LevelledHE.Lib.SEPairsAlt.SmoothSeparation
public import Mathlib.Data.Finset.Pi

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open scoped BigOperators

/-- A base succeeds if one of the first `t` squaring levels supplies a proper divisor. -/
def BaseSplits (t n m a : ℕ) : Prop :=
  ∃ j < t, ProperFactor n (factorAtPower n a (2 ^ j * m))

private theorem baseSplits_add_mul {t n m a : ℕ} (ha : BaseSplits t n m a) (i : ℕ) :
    BaseSplits t n m (a + i * n) := by
  obtain ⟨j, hj, ha⟩ := ha
  refine ⟨j, hj, ?_⟩
  have hmod : (a + i * n) ≡ a [MOD n] := by simp [Nat.ModEq]
  have eq : (a + i * n) ^ (2 ^ j * m) % n = a ^ (2 ^ j * m) % n := hmod.pow _
  simpa only [factorAtPower, eq] using ha

open Classical in
/-- A constant fraction of the fixed-width words split each eligible modulus.
The proof injects a large set of units, with separate lifts of each residue, into the words
satisfying the squaring test. -/
theorem abundant_bases_ordered {p q m t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpt : p < 2 ^ t) (hqt : q < 2 ^ t)
    (hm : Odd m) (hpm : ordCompl[2] (p - 1) ∣ m) (hqm : ordCompl[2] (q - 1) ∣ m)
    (horder : (q - 1).factorization 2 ≤ (p - 1).factorization 2) :
    2 ^ (4 * t) ≤
      16 * (Finset.univ.filter (fun a : Fin (2 ^ (4 * t)) => BaseSplits t (p * q) m a)).card := by
  let N := p * q
  let R := 2 ^ (4 * t)
  let L := R / N
  have hn : 0 < N := Nat.mul_pos hp.pos hq.pos
  let : NeZero N := ⟨hn.ne'⟩
  have hNR : N ≤ R := by
    calc
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul hpt.le hqt.le
      _ = 2 ^ (t + t) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hNL : N ≤ N * L := by
    have hL : 1 ≤ L := Nat.div_pos hNR hn
    simpa only [mul_one] using Nat.mul_le_mul_left N hL
  have hRNL : R ≤ 2 * (N * L) := by
    have hr := Nat.mod_lt R hn
    have he := Nat.mod_add_div R N
    change R % N + N * L = R at he
    omega
  obtain ⟨j, hj, hH, hsplit⟩ := smooth_separation_ordered hp hq hpq hp2 hq2 hpt hm hpm hqm horder
  let H := ZMod.powEqOneOrNegOne N (2 ^ j * m)
  let Good := {a : (ZMod N)ˣ // a ∉ H}
  have hHcard := Subgroup.two_mul_card_le_of_ne_top (H := H) hH
  rw [Nat.card_eq_fintype_card (α := H), Nat.card_eq_fintype_card (α := (ZMod N)ˣ),
    ZMod.card_units_eq_totient] at hHcard
  have hGood : N.totient ≤ 2 * Fintype.card Good := by
    change N.totient ≤ 2 * Fintype.card {a : (ZMod N)ˣ // ¬ a ∈ H}
    rw [Fintype.card_subtype_compl (· ∈ H), ZMod.card_units_eq_totient]
    omega
  have htot : N ≤ 4 * N.totient := by
    change p * q ≤ 4 * (p * q).totient
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
      Nat.totient_prime hq]
    calc
      _ ≤ (2 * (p - 1)) * (2 * (q - 1)) :=
        Nat.mul_le_mul (by have := hp.one_lt; omega) (by have := hq.one_lt; omega)
      _ = _ := by ring
  let Sol := {a : Fin R // BaseSplits t N m a}
  let lift (a : Good × Fin L) : Sol := by
    let r := ((a.1.val : (ZMod N)ˣ) : ZMod N).val
    have hr : r < N := ZMod.val_lt _
    have hi : r + (a.2 : ℕ) * N < R := calc
      _ < N + (a.2 : ℕ) * N := Nat.add_lt_add_right hr _
      _ = ((a.2 : ℕ) + 1) * N := by ring
      _ ≤ L * N := Nat.mul_le_mul_right _ a.2.isLt
      _ ≤ R := Nat.div_mul_le_self _ _
    exact ⟨⟨r + (a.2 : ℕ) * N, hi⟩, baseSplits_add_mul ⟨j, hj, hsplit a.1 a.1.property⟩ _⟩
  have hinj : Function.Injective lift := by
    intro a b hab
    have he : ((a.1.val : (ZMod N)ˣ) : ZMod N).val + (a.2 : ℕ) * N =
        ((b.1.val : (ZMod N)ˣ) : ZMod N).val + (b.2 : ℕ) * N :=
      congrArg (fun z : Sol => z.val.val) hab
    have hr (a : Good) : ((a.val : (ZMod N)ˣ) : ZMod N).val < N := ZMod.val_lt _
    have hval := congrArg (fun k : ℕ => k % N) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr a.1), Nat.mod_eq_of_lt (hr b.1)] at hval
    have ha : a.1 = b.1 := Subtype.ext (Units.ext (ZMod.val_injective _ hval))
    have hm : (a.2 : ℕ) * N = (b.2 : ℕ) * N := by omega
    exact Prod.ext ha (Fin.ext (Nat.eq_of_mul_eq_mul_right hn hm))
  have size := Fintype.card_le_of_injective lift hinj
  rw [Fintype.card_prod, Fintype.card_fin] at size
  have hSol : Fintype.card Sol = (Finset.univ.filter (fun a : Fin R => BaseSplits t N m a)).card :=
    Fintype.card_subtype _
  rw [hSol] at size
  change R ≤ 16 * (Finset.univ.filter (fun a : Fin R => BaseSplits t N m a)).card
  calc
    R ≤ 2 * (N * L) := hRNL
    _ ≤ 16 * (Fintype.card Good * L) := by
      have h : N ≤ 8 * Fintype.card Good := by omega
      have hn := Nat.mul_le_mul_right L h
      nlinarith only [hn]
    _ ≤ _ := Nat.mul_le_mul_left _ size

open Classical in
theorem abundant_smooth_bases {p q B t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpt : p < 2 ^ t) (hqt : q < 2 ^ t)
    (hsmP : ∀ r, r.Prime → r ∣ p - 1 → r ≤ B) (hsmQ : ∀ r, r.Prime → r ∣ q - 1 → r ≤ B) :
    2 ^ (4 * t) ≤ 16 * (Finset.univ.filter (fun a : Fin (2 ^ (4 * t)) =>
      BaseSplits t (p * q) (smoothOddExponent B t) a)).card := by
  have hP := ordCompl_dvd_smoothOddExponent (by have := hp.one_lt; omega)
    ((Nat.sub_le p 1).trans_lt hpt) hsmP
  have hQ := ordCompl_dvd_smoothOddExponent (by have := hq.one_lt; omega)
    ((Nat.sub_le q 1).trans_lt hqt) hsmQ
  rcases le_total ((q - 1).factorization 2) ((p - 1).factorization 2) with h | h
  · exact abundant_bases_ordered hp hq hpq hp2 hq2 hpt hqt (smoothOddExponent_odd B t) hP hQ h
  · rw [mul_comm p q]
    exact abundant_bases_ordered hq hp hpq.symm hq2 hp2 hqt hpt (smoothOddExponent_odd B t) hQ hP h


private theorem scaled_failure_count {R b k : ℕ} (hb : 16 * b ≤ 15 * R) :
    2 ^ k * b ^ (16 * k) ≤ R ^ (16 * k) := by
  have hpow := Nat.pow_le_pow_left hb 16
  rw [mul_pow, mul_pow] at hpow
  have hstep : 2 * b ^ 16 ≤ R ^ 16 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16 ^ 16)
    calc
      _ = 2 * (16 ^ 16 * b ^ 16) := by ring
      _ ≤ 2 * (15 ^ 16 * R ^ 16) := Nat.mul_le_mul_left _ hpow
      _ = (2 * 15 ^ 16) * R ^ 16 := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  calc
    _ = (2 * b ^ 16) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ (R ^ 16) ^ k := Nat.pow_le_pow_left hstep _
    _ = _ := (pow_mul _ _ _).symm

open Classical in
/-- A list of `16 * k` words hits every predicate in a family of fewer than `2^k`
predicates, if each predicate holds on at least one sixteenth of the words.
Counting the sequences in each failure event gives the finite union bound. -/
theorem exists_common_bases {R k : ℕ} (hR : 0 < R) {S : Finset ℕ}
    (hS : S.card < 2 ^ k) (Good : ℕ → Fin R → Prop)
    (hGood : ∀ n ∈ S, R ≤ 16 * (Finset.univ.filter (Good n)).card) :
    ∃ seq : Fin (16 * k) → Fin R, ∀ n ∈ S, ∃ i, Good n (seq i) := by
  classical
  let Fail (n : ℕ) : Finset (Fin (16 * k) → Fin R) :=
    Finset.univ.filter fun seq => ∀ i, ¬ Good n (seq i)
  have hfail (n : ℕ) (hn : n ∈ S) : 2 ^ k * (Fail n).card ≤ R ^ (16 * k) := by
    let b := R - (Finset.univ.filter (Good n)).card
    have hle : (Finset.univ.filter (Good n)).card ≤ R := by
      simpa using Finset.card_filter_le Finset.univ (Good n)
    have hb : 16 * b ≤ 15 * R := by dsimp only [b]; have := hGood n hn; omega
    let badEquiv : {seq : Fin (16 * k) → Fin R // ∀ i, ¬ Good n (seq i)} ≃
        (Fin (16 * k) → {a : Fin R // ¬ Good n a}) :=
      { toFun := fun seq i => ⟨seq.val i, seq.property i⟩
        invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hbad : (Fail n).card = b ^ (16 * k) := by
      change (Finset.univ.filter (fun seq : Fin (16 * k) → Fin R => ∀ i, ¬ Good n (seq i))).card = _
      rw [← Fintype.card_subtype, Fintype.card_congr badEquiv, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
    rw [hbad]
    exact scaled_failure_count hb
  let U := S.biUnion Fail
  have hunion : 2 ^ k * U.card ≤ S.card * R ^ (16 * k) := calc
    _ ≤ 2 ^ k * ∑ n ∈ S, (Fail n).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ n ∈ S, 2 ^ k * (Fail n).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _n ∈ S, R ^ (16 * k) := Finset.sum_le_sum hfail
    _ = _ := by simp
  have hlt : U.card < R ^ (16 * k) := Nat.lt_of_mul_lt_mul_left
    (hunion.trans_lt (Nat.mul_lt_mul_of_pos_right hS (pow_pos hR _)))
  have hex : ∃ seq : Fin (16 * k) → Fin R, seq ∉ U := by
    by_contra! hall
    have hu : U = Finset.univ := Finset.eq_univ_of_forall hall
    simp only [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, lt_self_iff_false] at hlt
  obtain ⟨seq, hseq⟩ := hex
  refine ⟨seq, fun n hn => ?_⟩
  by_contra! hnone
  exact hseq (Finset.mem_biUnion.mpr ⟨n, hn, by simpa [Fail] using hnone⟩)

open Classical in
/-- There is a single list of linearly many fixed-width bases that splits every distinct
odd semiprime of the given size whose prime predecessors have the stated smoothness.
This finite choice can be hardwired into a polynomial-size circuit. -/
theorem exists_smooth_bases (B t : ℕ) :
    ∃ seq : Fin (16 * (2 * t + 1)) → Fin (2 ^ (4 * t)), ∀ p q : ℕ,
      p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 → p < 2 ^ t → q < 2 ^ t →
      (∀ r, r.Prime → r ∣ p - 1 → r ≤ B) →
      (∀ r, r.Prime → r ∣ q - 1 → r ≤ B) →
      ∃ i, BaseSplits t (p * q) (smoothOddExponent B t) (seq i) := by
  classical
  let Eligible (n : ℕ) : Prop := ∃ p q : ℕ, n = p * q ∧
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ≠ 2 ∧ q ≠ 2 ∧ p < 2 ^ t ∧ q < 2 ^ t ∧
    (∀ r, r.Prime → r ∣ p - 1 → r ≤ B) ∧ (∀ r, r.Prime → r ∣ q - 1 → r ≤ B)
  let S := (Finset.range (2 ^ (2 * t))).filter Eligible
  have hS : S.card < 2 ^ (2 * t + 1) := calc
    _ ≤ 2 ^ (2 * t) := by simpa using Finset.card_filter_le (Finset.range (2 ^ (2 * t))) Eligible
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hgood (n : ℕ) (hn : n ∈ S) : 2 ^ (4 * t) ≤
      16 * (Finset.univ.filter (fun a : Fin (2 ^ (4 * t)) =>
        BaseSplits t n (smoothOddExponent B t) a)).card := by
    obtain ⟨p, q, rfl, hp, hq, hpq, hp2, hq2, hpt, hqt, hsmP, hsmQ⟩ := (Finset.mem_filter.mp hn).2
    exact abundant_smooth_bases hp hq hpq hp2 hq2 hpt hqt hsmP hsmQ
  obtain ⟨seq, hseq⟩ := exists_common_bases (by positivity) hS _ hgood
  refine ⟨seq, fun p q hp hq hpq hp2 hq2 hpt hqt hsmP hsmQ => hseq (p * q) ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨p, q, rfl, hp, hq, hpq,
    hp2, hq2, hpt, hqt, hsmP, hsmQ⟩⟩
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hpt hqt

end LevelledHE.Lib.SEPairsAlt

end
