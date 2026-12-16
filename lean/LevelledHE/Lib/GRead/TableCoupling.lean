module

public import LevelledHE.Lib.GRead.LaneLaw
public import LevelledHE.Lib.GRead.PrimeGrid
import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Lib.Samplers Cslib Cslib.Probability
open scoped ENNReal

/-- The unbounded residue law, with an irrelevant zero default for an invalid modulus. -/
noncomputable def uniformResidueDraw (prime : ℕ) : PMF (Option ℕ) :=
  if h : 0 < prime then
    (PMF.uniformOfFinset (Finset.range prime) ⟨0, Finset.mem_range.mpr h⟩).map some
  else PMF.pure none

private theorem actionError_ennreal (b : ℕ) :
    ENNReal.ofReal (actionError b) = ((2 : ℝ≥0∞) ^ (b ^ 2))⁻¹ := by
  rw [actionError, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Conditional on success the draw is uniform, and exhausting its cap costs at most
the action error at the same bit length. -/
theorem residueDraw_closeTo_uniform (b prime : ℕ) (hp : 2 ≤ prime) :
    CloseTo (ProbComp.eval (residueDrawSampler b prime).run) (uniformResidueDraw prime)
      (ENNReal.ofReal (actionError b)) := by
  let S := residueDrawSampler b prime
  let n := Nat.clog 2 prime
  let source := Finset.range (2 ^ n)
  let good := Finset.range prime
  let w := ((2 : ℝ≥0∞) ^ n)⁻¹
  have hw₀ : w ≠ 0 := by simp [w]
  have hw₁ : w ≠ ⊤ := by simp [w]
  have hattempt (x : ℕ) : ProbComp.eval S.attempt x = if x ∈ source then w else 0 := by
    simpa only [S, source, w, residueDrawSampler, Finset.mem_range] using Sanity.Samplers.eval_fairNumber n x
  have hgood (x : ℕ) : x ∈ good ↔ x ∈ source ∧ S.good x := by
    simp only [S, good, source, residueDrawSampler, Finset.mem_range]
    exact ⟨fun hx => ⟨hx.trans_le (Nat.le_pow_clog (by decide) _), hx⟩, And.right⟩
  have hpos : 0 < prime := by omega
  have hne : good.Nonempty := ⟨0, Finset.mem_range.mpr hpos⟩
  have hs := successProb_of_uniform S source good w hw₀ hattempt hgood
  have hsHalf : (1 / 2 : ℝ≥0∞) ≤ S.successProb := by
    rw [hs]
    simp only [w, good, Finset.card_range, ← div_eq_mul_inv]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    have hn : 0 < n := Nat.clog_pos (by decide) (by omega)
    have hn' : 2 ^ (n - 1) ≤ prime := (Nat.pow_pred_clog_lt_self 2 (by omega)).le
    have hpow : (2 : ℝ≥0∞) ^ n = 2 * 2 ^ (n - 1) := by
      nth_rw 1 [show n = n - 1 + 1 from (Nat.sub_add_cancel hn).symm]
      rw [pow_succ']
    rw [hpow, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact_mod_cast hn'
  have hexhaust : S.exhaustion ≤ ENNReal.ofReal (actionError b) := by
    rw [exhaustion_eq, actionError_ennreal, ENNReal.inv_pow]
    change (1 - S.successProb) ^ (b ^ 2) ≤ _
    apply pow_le_pow_left'
    simpa only [ENNReal.one_sub_inv_two, one_div] using tsub_le_tsub_left hsHalf 1
  obtain ⟨hzero, hscalar⟩ :=
    Sanity.Samplers.exact_of_uniform S source good w hw₀ hw₁ hattempt hgood hne
  have hexact : S.exact = uniformResidueDraw prime := by
    unfold uniformResidueDraw
    rw [dite_eq_left hpos]
    ext x
    cases x with
    | none =>
      rw [hzero]
      symm
      exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ (fun _ _ h => by cases h)
    | some x =>
      rw [hscalar, PMF.map_apply, tsum_eq_single x]
      · rw [ite_eq_left rfl]
        refine Eq.trans ?_ (Cslib.Probability.PMF.uniformOfFinset_apply good hne x).symm
        by_cases hx : x ∈ good <;> simp only [hx, ite_true, ite_false]
      · intro y hy
        exact ite_eq_right (fun h => hy (Option.some.inj h).symm)
  rw [← hexact]
  exact (closeTo_run_exact S).mono hexhaust

private theorem consDraw_closeTo {A : Type} {p q : PMF (Option A)} {s t : PMF (Option (List A))}
    {ε δ : ℝ≥0∞} (hp : CloseTo p q ε) (hs : CloseTo s t δ) :
    CloseTo (consDraw p s) (consDraw q t) (ε + δ) := by
  apply hp.bind
  intro a _
  cases a with
  | none => exact (CloseTo.refl _).mono zero_le
  | some x => exact hs.map _

private theorem repeatedDraws_closeTo {A : Type} {p q : PMF (Option A)} {ε : ℝ≥0∞}
    (h : CloseTo p q ε) (n : ℕ) :
    CloseTo (repeatedDraws p n) (repeatedDraws q n) (n * ε) := by
  induction n with
  | zero => simpa only [repeatedDraws, Nat.cast_zero, zero_mul] using CloseTo.refl (PMF.pure (some []))
  | succ n ih =>
    simpa only [repeatedDraws, Nat.cast_succ, add_mul, one_mul, add_comm] using consDraw_closeTo h ih

private theorem cappedTableDraw_closeTo (b : ℕ) (primes : List ℕ) (hp : ∀ p ∈ primes, 2 ≤ p) :
    CloseTo (tableDrawLaw (fun prime => ProbComp.eval (residueDrawSampler b prime).run) primes)
      (tableDrawLaw uniformResidueDraw primes) (primes.sum * ENNReal.ofReal (actionError b)) := by
  induction primes with
  | nil => simpa only [tableDrawLaw, List.sum_nil, Nat.cast_zero, zero_mul] using
      CloseTo.refl (PMF.pure (some []))
  | cons prime rest ih =>
    have h := repeatedDraws_closeTo (residueDraw_closeTo_uniform b prime (hp _ List.mem_cons_self)) prime
    have hs := ih (fun p h => hp p (List.mem_cons_of_mem prime h))
    simpa only [tableDrawLaw, List.sum_cons, Nat.cast_add, add_mul] using consDraw_closeTo h hs

/-- The ideal table law uses independent uniform valid residues without a cap. -/
noncomputable def idealLaneLaw (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (ρ : P2.Density (P2.QWord 1)) : PMF (Lane p) :=
  (tableDrawLaw uniformResidueDraw p.primes).bind (fun
    | none => PMF.pure (zeroLane p)
    | some rows =>
      (PMF.uniformOfFintype (Fin 4)).bind fun theta =>
        (quarterTurnLaw p D ρ theta).map (laneWithRows p D.order header.val rows theta))

/-- The total truncation loss is bounded by the per-draw loss times the number of rows. -/
theorem formLaneLaw_closeTo_idealLaneLaw (p : Grid) (D : GroupAction p.b)
    (header : D.Group) (ρ : P2.Density (P2.QWord 1)) :
    CloseTo (formLaneLaw p D header ρ) (idealLaneLaw p D header ρ)
      (ENNReal.ofReal (actionError p.b * p.primes.sum)) := by
  have hp : ∀ prime ∈ p.primes, 2 ≤ prime := by
    intro prime h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    exact (grid_prime p ⟨i, hi⟩).two_le
  have h := cappedTableDraw_closeTo p.b p.primes hp
  rw [formLaneLaw_eq_tableDrawLaw]
  unfold idealLaneLaw
  rw [ENNReal.ofReal_mul (by unfold actionError; positivity), ENNReal.ofReal_natCast, mul_comm]
  exact h.bind_left _

end LevelledHE.Lib.GRead

end
