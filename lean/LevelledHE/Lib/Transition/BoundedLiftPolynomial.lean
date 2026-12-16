module

public import LevelledHE.Statements.lem_residue_poly
public import LevelledHE.Lib.Transition.FieldDegree
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Degree and evaluation of the checksum selectors in the decryption polynomial.

The selector evaluation adapts the first version's `LevelledHE.Lib.BoundedLift.Polynomial`. -/

@[expose] public section

namespace LevelledHE.Lib.Transition

open MvPolynomial
open scoped Matrix

variable {π : TransitionParams} {key : TransitionKey π}
  {c : ZMod (key.pub.N ^ 2)} {coins : DecCoins π}

/-- At most one selector factor depends on the given field. -/
theorem decPoly_fieldDegree_le (hres : Statements.lem_residue_poly) (hπ : π.Admissible)
    (hkey : key.Valid) (r : ℕ) (hr : r ∈ π.R) :
    fieldDegree (decPoly key.pub c coins) r ≤ 2 * π.W r := by
  classical
  unfold decPoly
  refine (fieldDegree_sub _ _ _).trans ?_
  rw [fieldDegree_C, max_zero]
  apply fieldDegree_sum
  intro P _
  unfold betaP
  apply fieldDegree_sum
  intro s _
  let factors (u : π.R) := residuePoly π u (s % u) (decRead key.pub c P u coins)
  have hdegree (u : π.R) :
      (factors u).totalDegree ≤ 2 * π.W u ∧ ∀ v ∈ (factors u).vars, v.r = u :=
    ((hres π hπ key hkey u u.property (fun i => (checksumWeights π key.pub.N c P i : ZMod u))
      (s % u) (Nat.mod_lt _ (hπ.oddPrime_R u u.property).1.pos)).2.2.2.1 (coins P u)).1
  refine (fieldDegree_mul _ _ _).trans ?_
  rw [fieldDegree_C, zero_add]
  exact (fieldDegree_prod (Finset.univ : Finset π.R) factors r).trans (by
    rw [Finset.sum_eq_single_of_mem (⟨r, hr⟩ : π.R) (Finset.mem_univ _)]
    · exact (fieldDegree_le_totalDegree _ _).trans (hdegree ⟨r, hr⟩).1
    · intro u _ hne
      exact fieldDegree_eq_zero_of_vars fun v hv hvr =>
        hne (Subtype.ext ((hdegree u).2 v hv |>.symm.trans hvr)))

private theorem eq_of_modEq_at_primes {S : Finset ℕ} {a b : ℕ}
    (hprime : ∀ r ∈ S, r.Prime)
    (ha : a < ∏ r ∈ S, r) (hb : b < ∏ r ∈ S, r)
    (hmod : ∀ r ∈ S, a ≡ b [MOD r]) : a = b := by
  have hcop : (S : Set ℕ).Pairwise (fun p q => IsCoprime (p : ℤ) q) :=
    fun p hp q hq hpq => ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq).isCoprime
  have hdiv : (∏ r ∈ S, (r : ℤ)) ∣ (b : ℤ) - a :=
    Finset.prod_dvd_of_coprime (t := S) (s := fun r : ℕ => (r : ℤ)) hcop fun r hr => (hmod r hr).dvd
  rw [← Nat.cast_prod] at hdiv
  exact (Nat.modEq_iff_dvd.mpr hdiv).eq_of_lt_of_lt ha hb

private theorem checksum_cast_eq_dotProduct (P r : ℕ) :
    (checksum π key.pub.N c P (exponentBits π key.pub.N) : ZMod r) =
      (fun i => (checksumWeights π key.pub.N c P i : ZMod r)) ⬝ᵥ
        (fun i => if exponentBits π key.pub.N i then 1 else 0) := by
  simp only [checksum, dotProduct, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases exponentBits π key.pub.N i <;> simp

theorem boolEval_betaP_of_interval (hres : Statements.lem_residue_poly)
    (hπ : π.Admissible) (hkey : key.Valid) (P : π.P)
    (hS : checksum π key.pub.N c P (exponentBits π key.pub.N) ≤ π.T)
    (hgood : ∀ r : π.R, IntervalEvent key r (decRead key.pub c P r coins)) :
    boolEval (truePoint key.mask) (betaP key.pub c P coins) =
      (tab π key.pub.N P (checksum π key.pub.N c P (exponentBits π key.pub.N)) : ℤ) := by
  let S := checksum π key.pub.N c P (exponentBits π key.pub.N)
  have hfactor (s : ℕ) (r : π.R) :
      boolEval (truePoint key.mask) (residuePoly π r (s % r) (decRead key.pub c P r coins)) =
        if S ≡ s [MOD (r : ℕ)] then 1 else 0 := by
    have h := (hres π hπ key hkey r r.property (fun i => (checksumWeights π key.pub.N c P i : ZMod r))
      (s % r) (Nat.mod_lt _ (hπ.oddPrime_R r r.property).1.pos)).2.2.2.2 (coins P r) (hgood r)
    simpa only [decRead, S, ← checksum_cast_eq_dotProduct (key := key) (c := c), ZMod.natCast_mod,
      ZMod.natCast_eq_natCast_iff] using h
  have hprod (s : ℕ) (hs : s ∈ Finset.range (π.T + 1)) :
      (∏ r : π.R, boolEval (truePoint key.mask)
        (residuePoly π r (s % r) (decRead key.pub c P r coins))) = if s = S then 1 else 0 := by
    simp only [hfactor, Fintype.prod_boole]
    have heq : (∀ r : π.R, S ≡ s [MOD (r : ℕ)]) ↔ s = S := by
      refine ⟨fun h => ?_, fun h => h ▸ fun _ => Nat.ModEq.refl _⟩
      exact (eq_of_modEq_at_primes (fun r hr => (hπ.oddPrime_R r hr).1)
        (hS.trans_lt hπ.T_lt) ((Nat.le_of_lt_succ (Finset.mem_range.mp hs)).trans_lt hπ.T_lt)
        (fun r hr => h ⟨r, hr⟩)).symm
    simp only [heq]
  change boolEval (truePoint key.mask) (betaP key.pub c P coins) = (tab π key.pub.N P S : ℤ)
  simp only [betaP, boolEval, map_sum, map_mul, eval_C, map_prod]
  change (∑ s ∈ Finset.range (π.T + 1), (tab π key.pub.N P s : ℤ) *
      ∏ r : π.R, boolEval (truePoint key.mask)
        (residuePoly π r (s % r) (decRead key.pub c P r coins))) = _
  have hmem : S ∈ Finset.range (π.T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hS)
  rw [Finset.sum_eq_single_of_mem S hmem]
  · rw [hprod S hmem, ite_eq_left rfl, mul_one]
  · intro s hs hne
    rw [hprod s hs, ite_eq_right hne, mul_zero]

end LevelledHE.Lib.Transition

end
