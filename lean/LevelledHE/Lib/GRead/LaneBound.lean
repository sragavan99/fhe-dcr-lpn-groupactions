module

public import LevelledHE.Lib.GRead.StochasticRounding
public import LevelledHE.Lib.GRead.ReadAngle
import CslibFrontier.Probability.PMF.UniformEval

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.Probability
open P2 (bitNat equatorialDensity groupTurns)

private def tableTotal (p : Grid) (s : ℕ) (draws : ResidueTables p.primes) : ℕ :=
  ∑ k : Fin p.r, (laneTableEntry p k (laneRow p s k) (draws k (laneRow p s k)).val).val

private theorem laneWithRows_read (p : Grid) (order header actor : ℕ)
    (draws : ResidueTables p.primes) (theta : Fin 4) (outcome : Bool) :
    (laneWithRows p order header (residueTableRows draws) theta outcome).read actor =
      (outcome ^^ gridMSB p.U (laneOffset p.U theta + tableTotal p (laneWeightSum p order header actor) draws)) := by
  change (outcome ^^ gridMSB p.U (laneOffset p.U theta +
    (List.ofFn fun k => ((laneWithRows p order header (residueTableRows draws) theta outcome).tableValue actor k).val).sum)) = _
  apply congrArg (fun total : ℕ => outcome ^^ gridMSB p.U (laneOffset p.U theta + total))
  rw [List.sum_ofFn, tableTotal]
  apply Finset.sum_congr rfl
  intro k _
  have hf : (laneWithRows p order header (residueTableRows draws) theta outcome).form actor =
      laneWeightSum p order header actor := by
    simp only [Lane.form, laneWithRows, List.sum_ofFn, laneWeightSum]
  change ((laneWithRows p order header (residueTableRows draws) theta outcome).tables k
    (laneRow p ((laneWithRows p order header (residueTableRows draws) theta outcome).form actor) k)).val = _
  rw [hf]
  change (laneTableEntry p k (laneRow p (laneWeightSum p order header actor) k)
    (((residueTableRows draws)[k.val]?.getD [])[((laneRow p (laneWeightSum p order header actor) k).val)]?.getD 0)).val =
    _
  exact congrArg (fun d => (laneTableEntry p k (laneRow p (laneWeightSum p order header actor) k) d).val)
    (residueTableRows_get draws k (laneRow p (laneWeightSum p order header actor) k))

private theorem xor_test_map (μ : PMF Bool) (bit top : Bool) :
    (μ.map (fun outcome => (outcome ^^ top) == bit)) true = μ (bit ^^ top) := by
  rw [PMF.map_apply, tsum_eq_single (bit ^^ top)]
  · cases bit <;> cases top <;> simp
  · intro other h
    apply ite_eq_right
    intro he
    exact h (by revert h he; cases bit <;> cases top <;> cases other <;> simp)

private theorem laneReadProbability_ideal (p : Grid) (D : GroupAction p.b) (actor header : D.Group)
    (bit : Bool) (φ : ℝ) :
    letI : ∀ k : Fin p.primes.length, NeZero (p.primes.get k) := fun k => ⟨(p.prime_pos k).ne'⟩
    laneReadProbability (idealLaneLaw p D header (equatorialDensity φ)) actor.val bit =
      ∑ draws : ResidueTables p.primes, ((PMF.uniformOfFintype (ResidueTables p.primes)) draws).toReal *
        ((∑ theta : Fin 4, (quarterTurnLaw p D (equatorialDensity φ) theta
          (bit ^^ gridMSB p.U (laneOffset p.U theta +
            tableTotal p (laneWeightSum p D.order header.val actor.val) draws))).toReal) / 4) := by
  unfold laneReadProbability
  rw [idealLaneLaw_eq_uniformRows, PMF.map_bind, PMF.bind_apply_toReal]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.uniformOfFintype_bind_apply_toReal, Fintype.card_fin, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro draws _
  congr 2
  apply Finset.sum_congr rfl
  intro theta _
  simp_rw [laneWithRows_read]
  rw [xor_test_map]

/-- The standalone success bound with unlimited residue draws. -/
theorem idealLane_read_bound (p : Grid) (hb : 1 ≤ p.b) (D : GroupAction p.b)
    (actor header : D.Group) (bit : Bool) (φ ζ : ℝ) (period : ℤ)
    (hφ : φ = groupTurns (header * actor) + (bitNat bit : ℝ) / 2 + ζ + period) :
    3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15 + 1 / (2 : ℝ) ^ 13) ≤
      laneReadProbability (idealLaneLaw p D header (equatorialDensity φ)) actor.val bit := by
  let : ∀ k : Fin p.primes.length, NeZero (p.primes.get k) := fun k => ⟨(p.prime_pos k).ne'⟩
  let μ := PMF.uniformOfFintype (ResidueTables p.primes)
  let s := laneWeightSum p D.order header.val actor.val
  obtain ⟨e, wind₁, he, h₁⟩ := lane_first_grid p D actor header
  have hrow (draws : ResidueTables p.primes) :
      3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15 + |tableTurnError p s draws|) ≤
        (∑ theta : Fin 4, (quarterTurnLaw p D (equatorialDensity φ) theta
          (bit ^^ gridMSB p.U (laneOffset p.U theta + tableTotal p s draws))).toReal) / 4 := by
    obtain ⟨wind₂, h₂⟩ := table_turns p s draws
    let δ := ζ - e - tableTurnError p s draws
    have hperiod : φ = (tableTotal p s draws : ℝ) / p.U + (bitNat bit : ℝ) / 2 + δ +
        (period - wind₁ - wind₂ : ℤ) := by
      have htotal : (tableTotal p s draws : ℝ) / p.U =
          (s : ℝ) / p.Q + tableTurnError p s draws + wind₂ := by
        simpa only [tableTotal, Nat.cast_sum] using h₂
      rw [htotal, Int.cast_sub, Int.cast_sub, hφ]
      unfold δ
      change (s : ℝ) / p.Q = _ at h₁
      linarith only [h₁]
    have hδ : |δ| ≤ |ζ| + 1 / (2 : ℝ) ^ 15 + |tableTurnError p s draws| := calc
      |δ| ≤ |ζ - e| + |tableTurnError p s draws| := abs_sub _ _
      _ ≤ |ζ| + 1 / (2 : ℝ) ^ 15 + |tableTurnError p s draws| := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add_right he _)
    refine le_trans ?_ (angle_success_average p hb D (tableTotal p s draws) bit φ δ _ hperiod)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hδ Real.pi_pos.le) _
  rw [laneReadProbability_ideal]
  have hsum := Finset.sum_le_sum (fun draws (_ : draws ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hrow draws) (show 0 ≤ (μ draws).toReal from ENNReal.toReal_nonneg))
  refine le_trans ?_ hsum
  have hrew (draws : ResidueTables p.primes) :
      (μ draws).toReal * (3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15 + |tableTurnError p s draws|)) =
        (μ draws).toReal * (3 / 4 - Real.pi * (|ζ| + 1 / (2 : ℝ) ^ 15)) -
          Real.pi * ((μ draws).toReal * |tableTurnError p s draws|) := by ring
  simp only [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    PMF.sum_toReal, one_mul]
  have hmean := mul_le_mul_of_nonneg_left (mean_abs_tableTurnError p s) Real.pi_pos.le
  linarith only [hmean]

end LevelledHE.Lib.GRead

end
