module

public import LevelledHE.Defs.Gates
public import LevelledHE.Statements.lem_paillier
import LevelledHE.Sanity.Paillier
import Mathlib.Tactic.Positivity

/-! Paillier plaintexts of the slot product. -/

@[expose] public section

namespace LevelledHE.Lib.Slots

open LevelledHE

variable {π : TransitionParams}

/-- The size of a legal modulus is at least the positive lower bound used in the slot estimates. -/
theorem nstar_bounds (hπ : π.Admissible) {N : ℕ} (hN : IsModulus π.t N) :
    0 < (Nstar π.t : ℝ) ∧ (Nstar π.t : ℝ) ≤ N := by
  refine ⟨?_, ?_⟩
  · unfold Nstar
    positivity
  · have ht := hπ.t_ge
    exact_mod_cast (Sanity.Paillier.nstar_le_of_isModulus (by omega) hN).1

/-- The plaintext selected by the definition is valid whenever a plaintext exists. -/
theorem isPlaintext_plaintext {N : ℕ} {c : ZMod (N ^ 2)} (h : ∃ μ, IsPlaintext N c μ) :
    IsPlaintext N c (plaintext N c) := by
  classical
  rw [plaintext, dite_eq_left h]
  exact Nat.find_spec h

private theorem res_lt_modulus {N : ℕ} (hN : 0 < N) (a : ℤ) : res a N < N := by
  have hn : (0 : ℤ) < N := by exact_mod_cast hN
  have hm := Int.emod_lt_of_pos a hn
  unfold res
  omega

private theorem res_cast_zmod {N : ℕ} (hN : 0 < N) (a : ℤ) : (res a N : ZMod N) = a := by
  have hn : (0 : ℤ) < N := by exact_mod_cast hN
  rw [res, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hn)), ZMod.intCast_mod]

/-- A product of valid Paillier encryptions with reduced exponents has the weighted sum of their
plaintexts, reduced modulo the plaintext modulus. -/
private theorem prod_pow_res_plaintext {ι : Type*} {t N : ℕ}
    (paillier : Statements.lem_paillier) (ht : 3 ≤ t) (hN : IsModulus t N)
    (s : Finset ι) (c : ι → ZMod (N ^ 2)) (a : ι → ℤ) (m : ι → ℕ)
    (hc : ∀ i ∈ s, IsUnit (c i)) (hm : ∀ i ∈ s, plaintext N (c i) = m i) :
    IsUnit (∏ i ∈ s, c i ^ res (a i) N) ∧
      plaintext N (∏ i ∈ s, c i ^ res (a i) N) = res (∑ i ∈ s, a i * m i) N := by
  classical
  have hpos : 0 < N := by
    obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := hN
    exact Nat.mul_pos hp.pos hq.pos
  have hunique := (paillier t N ht hN).2.1
  have hmul := (paillier t N ht hN).2.2.2.2.2.1
  have hspec : ∀ s' ⊆ s, ∃ μ : ℕ,
      IsUnit (∏ i ∈ s', c i ^ res (a i) N) ∧
      IsPlaintext N (∏ i ∈ s', c i ^ res (a i) N) μ ∧
      (μ : ZMod N) = ∑ i ∈ s', (a i : ZMod N) * m i := by
    intro s' hsub
    induction s' using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, ?_, by simp⟩
      simpa only [Finset.prod_empty] using
        (show IsPlaintext N 1 0 from ⟨hpos, 1, isUnit_one, by simp⟩)
    | @insert i s' hi ih =>
      have hiS : i ∈ s := hsub (Finset.mem_insert_self _ _)
      have hs' : s' ⊆ s := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      obtain ⟨μ, hsu, hsp, hsval⟩ := ih hs'
      let ci := (hc i hiS).unit
      let cs := hsu.unit
      have hic : (ci : ZMod (N ^ 2)) = c i := (hc i hiS).unit_spec
      have hcs : (cs : ZMod (N ^ 2)) = ∏ j ∈ s', c j ^ res (a j) N := hsu.unit_spec
      have hpci : IsPlaintext N ci (m i) := by
        rw [hic, ← hm i hiS]
        exact isPlaintext_plaintext (hunique ci).exists
      have hpcs : IsPlaintext N cs μ := hcs ▸ hsp
      let e := res (a i) N
      let μi := res ((e : ℤ) * m i) N
      have hpow : IsPlaintext N ((ci ^ e : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)) μi := by
        simpa only [zpow_natCast] using (hmul ci ci (m i) (m i) hpci hpci).2 (e : ℤ) |>.1
      have hprodc := (hmul (ci ^ e) cs μi μ hpow hpcs).1
      refine ⟨(μi + μ) % N, ?_, ?_, ?_⟩
      · rw [Finset.prod_insert hi]
        exact ((hc i hiS).pow _).mul hsu
      · simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hic, hcs, Finset.prod_insert hi]
          using hprodc
      · rw [Finset.sum_insert hi, ZMod.natCast_mod, Nat.cast_add, hsval]
        congr 1
        dsimp only [μi, e]
        rw [res_cast_zmod hpos, Int.cast_mul, Int.cast_natCast, res_cast_zmod hpos, Int.cast_natCast]
  obtain ⟨μ, hu, hp, hμ⟩ := hspec s le_rfl
  refine ⟨hu, ?_⟩
  have hone := isPlaintext_plaintext ⟨μ, hp⟩
  obtain ⟨x, -, hx⟩ := hunique hu.unit
  have hpμ : plaintext N (∏ i ∈ s, c i ^ res (a i) N) = μ := by
    rw [← hu.unit_spec] at hp hone
    exact (hx _ hone).trans (hx _ hp).symm
  rw [hpμ]
  have hcast : (μ : ZMod N) = (res (∑ i ∈ s, a i * m i) N : ZMod N) := by
    simpa only [res_cast_zmod hpos, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hμ
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast_of_lt hp.1, ZMod.val_natCast_of_lt (res_lt_modulus hpos _)] using hval

/-- The slot output is a unit and its plaintext is the reduced sum of the rounded monomials. -/
theorem slotOutput_plaintext (paillier : Statements.lem_paillier) (hπ : π.Admissible)
    {key : TransitionKey π} (hk : key.Valid) (gate : SlotGate) (coins : SlotCoins π) :
    IsUnit ((slotOutput key.pub gate coins : ℕ) : ZMod (key.pub.N' ^ 2)) ∧
      plaintext key.pub.N' (slotOutput key.pub gate coins) =
        res (∑ I ∈ dictionary π,
          roundDown ((key.pub.N' : ℚ) * slotCoeff key.pub gate coins I) *
          (if ∀ v ∈ I, truePoint key.mask v then 1 else 0)) key.pub.N' := by
  have ht : 3 ≤ π.t := by have := hπ.t_ge; omega
  have hpos : 0 < key.pub.N' := by
    have h := (nstar_bounds hπ hk.modulus').1.trans_le (nstar_bounds hπ hk.modulus').2
    exact_mod_cast h
  let : NeZero (key.pub.N' ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt hpos)⟩
  simpa only [slotOutput, evalMonomials, ZMod.natCast_zmod_val, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using
    prod_pow_res_plaintext paillier ht hk.modulus'
      (dictionary π)
      (fun I => (key.pub.monomials I : ZMod (key.pub.N' ^ 2)))
      (fun I => roundDown ((key.pub.N' : ℚ) * slotCoeff key.pub gate coins I))
      (fun I => if ∀ v ∈ I, truePoint key.mask v then 1 else 0)
      hk.monomial_unit hk.monomial_plaintext

end LevelledHE.Lib.Slots

end
