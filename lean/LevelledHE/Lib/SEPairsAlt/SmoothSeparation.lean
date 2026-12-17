module

public import LevelledHE.Lib.SEPairsAlt.SmoothExponent
public import CslibFrontier.Foundations.NumberTheory.Primality.StrongLiars
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open ZMod

/-- The candidate factor obtained by inspecting one power in the squaring sequence.
The added modulus makes the subtraction total even for the zero residue. -/
def factorAtPower (n a e : ℕ) : ℕ :=
  Nat.gcd (a ^ e % n + n - 1) n

def ProperFactor (n d : ℕ) : Prop := 1 < d ∧ d < n ∧ d ∣ n

private theorem twoPart_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < (p - 1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by have := hp.one_lt; omega)
    (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd

private theorem twoPart_lt {n t : ℕ} (hn : 0 < n) (ht : n < 2 ^ t) :
    n.factorization 2 < t := by
  have h : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((Nat.le_of_dvd hn h).trans_lt ht)

private theorem half_multiple {n m j : ℕ} (hj : n.factorization 2 ≤ j + 1)
    (hm : ordCompl[2] n ∣ m) :
    n ∣ 2 * (2 ^ j * m) := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n 2, ← mul_assoc, ← pow_succ']
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hj) hm

private theorem not_dvd_half {n m j : ℕ} (hn : 0 < n) (hm : Odd m)
    (hs : n.factorization 2 = j + 1) : ¬ n ∣ 2 ^ j * m := by
  intro h
  have hpow : 2 ^ (j + 1) ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr hs.ge
  have hd : 2 ^ (j + 1) ∣ 2 ^ j * m := hpow.trans h
  rw [pow_succ] at hd
  have hh : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) _) hd
  obtain ⟨k, hk⟩ := hm
  omega

private theorem unit_pow_sq_eq_one {p e : ℕ} (hp : p.Prime) (he : p - 1 ∣ 2 * e)
    (u : (ZMod p)ˣ) : ((u : ZMod p) ^ e) ^ 2 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : (u : ZMod p) ≠ 0 := Units.ne_zero u
  obtain ⟨k, hk⟩ := he
  rw [← pow_mul, mul_comm e 2, hk, pow_mul, ZMod.pow_card_sub_one_eq_one hu, one_pow]

private theorem unit_pow_neg_one {p e : ℕ} (hp : p.Prime) (he : p - 1 ∣ 2 * e)
    (hne : ¬ p - 1 ∣ e) :
    ∃ u : (ZMod p)ˣ, (u : ZMod p) ^ e = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  refine ⟨u, (sq_eq_one_iff.mp (unit_pow_sq_eq_one hp he u)).resolve_left ?_⟩
  intro heq
  exact hne (hu ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using heq)))

private theorem properFactor_of_cast {n d d' a e : ℕ}
    (hn : 0 < n) (hd : d ∣ n) (hd' : d' ∣ n) (hd1 : 1 < d)
    (hyes : ((a : ZMod d) ^ e) = 1) (hno : ((a : ZMod d') ^ e) ≠ 1) :
    ProperFactor n (factorAtPower n a e) := by
  let b := a ^ e % n + n - 1
  have hcast (k : ℕ) (hk : k ∣ n) : (b : ZMod k) = (a : ZMod k) ^ e - 1 := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have h1 : ((a ^ e % n : ℕ) : ZMod k) = (a : ZMod k) ^ e := by
      rw [← map_natCast (ZMod.castHom hk (ZMod k)), ZMod.natCast_mod, Nat.cast_pow,
        map_pow, map_natCast]
    rw [h1, (ZMod.natCast_eq_zero_iff _ _).mpr hk, add_zero]
  have hdiv : d ∣ b := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [hcast d hd, hyes, sub_self])
  have hndiv : ¬ d' ∣ b := fun h =>
    hno (sub_eq_zero.mp ((hcast d' hd').symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)))
  change 1 < b.gcd n ∧ b.gcd n < n ∧ b.gcd n ∣ n
  have hgd := Nat.gcd_dvd_right b n
  have hgpos := Nat.gcd_pos_of_pos_right b hn
  refine ⟨hd1.trans_le (Nat.le_of_dvd hgpos (Nat.dvd_gcd hdiv hd)), ?_, hgd⟩
  apply lt_of_le_of_ne (Nat.le_of_dvd hn hgd)
  intro he
  exact hndiv (hd'.trans (he ▸ Nat.gcd_dvd_left b n))

/-- For distinct odd primes, there is a squaring step at which the unsuccessful units lie in
a proper subgroup. The separating element is supplied by the Chinese remainder theorem.
The subgroup argument follows `ZMod.exists_subgroup_ne_top_isStrongLiar`, using the supplied
odd multiple of the prime predecessors in place of the ordinary primality-test exponent. -/
theorem smooth_separation_ordered {p q m t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpt : p < 2 ^ t)
    (hm : Odd m) (hpm : ordCompl[2] (p - 1) ∣ m) (hqm : ordCompl[2] (q - 1) ∣ m)
    (horder : (q - 1).factorization 2 ≤ (p - 1).factorization 2) :
    ∃ j < t, (ZMod.powEqOneOrNegOne (p * q) (2 ^ j * m)) ≠ ⊤ ∧
      ∀ a : (ZMod (p * q))ˣ, a ∉ ZMod.powEqOneOrNegOne (p * q) (2 ^ j * m) →
        ProperFactor (p * q) (factorAtPower (p * q) (a : ZMod (p * q)).val (2 ^ j * m)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let N := p * q
  have hn : 0 < N := Nat.mul_pos hp.pos hq.pos
  let : NeZero N := ⟨hn.ne'⟩
  let j := (p - 1).factorization 2 - 1
  let e := 2 ^ j * m
  have hj : (p - 1).factorization 2 = j + 1 := by
    dsimp only [j]
    have := twoPart_pos hp hp2
    omega
  have hjt : j < t := by
    have h := twoPart_lt (n := p - 1) (t := t) (by have := hp.one_lt; omega)
      ((Nat.sub_le _ _).trans_lt hpt)
    omega
  have hep : p - 1 ∣ 2 * e := half_multiple hj.le hpm
  have heq : q - 1 ∣ 2 * e := half_multiple (horder.trans hj.le) hqm
  have hen : ¬ p - 1 ∣ e := not_dvd_half (by have := hp.one_lt; omega) hm hj
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let fp := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let fq := ZMod.castHom (dvd_mul_left q p) (ZMod q)
  obtain ⟨b, hb⟩ := unit_pow_neg_one hp hep hen
  obtain ⟨u, hup, huq⟩ := ZMod.exists_unit_castHom_eq hcop b 1
  change fp (u : ZMod N) = b at hup
  change fq (u : ZMod N) = (1 : ZMod q) at huq
  refine ⟨j, hjt, ?_, ?_⟩
  · intro htop
    have hu : u ∈ ZMod.powEqOneOrNegOne N e := htop ▸ Subgroup.mem_top u
    rcases (ZMod.mem_powEqOneOrNegOne.mp hu) with he | he
    · have h := congrArg (fun z : (ZMod N)ˣ => fp (z : ZMod N)) he
      simp only [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, hup, hb] at h
      exact ZMod.neg_one_ne_one_of_odd (hp.odd_of_ne_two hp2) hp.one_lt h
    · have h := congrArg (fun z : (ZMod N)ˣ => fq (z : ZMod N)) he
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        map_pow, map_one, map_neg, huq, one_pow] at h
      exact ZMod.neg_one_ne_one_of_odd (hq.odd_of_ne_two hq2) hq.one_lt h.symm
  · intro a ha
    let aNat := (a : ZMod N).val
    have hpa : (aNat : ZMod p) = fp (a : ZMod N) := by
      rw [← map_natCast fp, ZMod.natCast_zmod_val]
    have hqa : (aNat : ZMod q) = fq (a : ZMod N) := by
      rw [← map_natCast fq, ZMod.natCast_zmod_val]
    have hpp := sq_eq_one_iff.mp (unit_pow_sq_eq_one hp hep (Units.map fp.toMonoidHom a))
    have hqq := sq_eq_one_iff.mp (unit_pow_sq_eq_one hq heq (Units.map fq.toMonoidHom a))
    change fp (a : ZMod N) ^ e = 1 ∨ fp (a : ZMod N) ^ e = -1 at hpp
    change fq (a : ZMod N) ^ e = 1 ∨ fq (a : ZMod N) ^ e = -1 at hqq
    have hsame {z : ZMod N} (hpz : fp (a : ZMod N) ^ e = fp z)
        (hqz : fq (a : ZMod N) ^ e = fq z) : (a : ZMod N) ^ e = z := by
      apply (ZMod.chineseRemainder hcop).injective
      rw [ZMod.chineseRemainder_apply, ZMod.chineseRemainder_apply]
      exact Prod.ext ((map_pow fp _ _).trans hpz) ((map_pow fq _ _).trans hqz)
    rcases hpp with hp' | hp' <;> rcases hqq with hq' | hq'
    · exfalso
      apply ha
      exact ZMod.mem_powEqOneOrNegOne.mpr (Or.inl (Units.ext
        (hsame (hp'.trans (map_one fp).symm) (hq'.trans (map_one fq).symm))))
    · apply properFactor_of_cast hn (dvd_mul_right p q) (dvd_mul_left q p) hp.one_lt
      · rw [hpa, hp']
      · rw [hqa, hq']
        exact ZMod.neg_one_ne_one_of_odd (hq.odd_of_ne_two hq2) hq.one_lt
    · apply properFactor_of_cast hn (dvd_mul_left q p) (dvd_mul_right p q) hq.one_lt
      · rw [hqa, hq']
      · rw [hpa, hp']
        exact ZMod.neg_one_ne_one_of_odd (hp.odd_of_ne_two hp2) hp.one_lt
    · exfalso
      apply ha
      have hpn : fp (-1 : ZMod N) = -1 := by simp
      have hqn : fq (-1 : ZMod N) = -1 := by simp
      exact ZMod.mem_powEqOneOrNegOne.mpr (Or.inr (Units.ext
        (hsame (hp'.trans hpn.symm) (hq'.trans hqn.symm))))

end LevelledHE.Lib.SEPairsAlt

end
