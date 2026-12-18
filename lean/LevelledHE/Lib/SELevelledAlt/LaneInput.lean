module

public import LevelledHE.Defs.SE.LevelledMachines
public import LevelledHE.Lib.SEInfraAlt.DecPolyTiming
import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.SEClosed.Codecs
import LevelledHE.Lib.SEPairs.Parameters
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Encoding Polynomial Turing.MultiTapeTM SE

/-- A successful parser reads the declared table shape and reduces every pair. -/
theorem parsed_evalKey_shape {p : SE.SchemeParams} {word : List Bool} {key : SE.EvalKey}
    (hk : readEvalKey p word = some key) :
    IsKeyModulus p.toTransitionParams key.N ∧ key.transitions.length = p.M key.L - 1 ∧
      ∀ row ∈ key.transitions, row.length = p.J ∧ ∀ c ∈ row, PairInRange key.N c := by
  unfold readEvalKey at hk
  dsimp only at hk
  split at hk
  · contradiction
  split at hk
  · contradiction
  split at hk
  · contradiction
  rename_i hN
  change some _ = some key at hk
  injection hk with hk
  subst key
  refine ⟨not_not.mp hN, by simp, ?_⟩
  intro row hrow
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
  refine ⟨by simp [readPairArray], ?_⟩
  intro c hc
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
  have hn := SEPairs.keyModulus_pos (not_not.mp hN)
  exact ⟨Nat.mod_lt _ (pow_pos hn _), Nat.mod_lt _ (pow_pos hn _)⟩

set_option maxHeartbeats 800000 in
/-- At a parsed levelled layer, a correctly sized list of power-of-two
operand bundles can use the same machine as the closed self-transition. -/
theorem parsedLayer_invocation {lam i : ℕ} {word : List Bool} {key : SE.EvalKey}
    {nand : Bool} {operands : List (List SE.Pair)} (hsetup : SE.SetupTests lam)
    (hk : readEvalKey (SE.params lam) word = some key) (hi : i < key.L)
    (hcount : operands.length = (if nand then 2 else 1))
    (hoperands : ∀ B ∈ operands, (∃ j, B.length = 2 ^ j) ∧ ∀ c ∈ B, PairInRange key.N c) :
    (⟨lam, key.N, key.layerTables (SE.params lam) i, nand, operands⟩ : SE.LaneInput) ∈
      LaneInvocationSupported := by
  obtain ⟨hmod, hfull, hrows⟩ := parsed_evalKey_shape hk
  let p := SE.params lam
  have hblocklen : (key.layerTables p i).length = p.Gamma + 1 := by
    rw [SE.EvalKey.layerTables, List.length_take, List.length_drop, hfull, SE.SchemeParams.M]
    apply min_eq_left
    change p.Gamma + 1 ≤ 1 + key.L * (p.Gamma + 1) - 1 - i * (p.Gamma + 1)
    have hstep : (i + 1) * (p.Gamma + 1) ≤ key.L * (p.Gamma + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  refine ⟨hsetup, hmod, hblocklen, ?_, hcount, hoperands⟩
  intro row hr
  have hrow : row ∈ key.transitions := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  refine ⟨(hrows row hrow).1, ?_⟩
  intro c hc
  have hwidth := SEClosed.pair_field_bound hmod
  have hrange := (hrows row hrow).2 c hc
  exact ⟨hrange.1.trans hwidth, hrange.2.trans hwidth⟩

/-- The ordinary layer support is included in the common invocation support. -/
theorem laneSupported_invocation {L : ℕ} {a : SE.LaneInput} (ha : a ∈ LaneSupported L) :
    a ∈ LaneInvocationSupported := by
  obtain ⟨lam, N, tables, nand, operands⟩ := a
  change SE.SetupTests lam ∧
    (∃ word key i, SE.readEvalKey (SE.params lam) word = some key ∧ key.L = L ∧ i < L ∧
      N = key.N ∧ tables = key.layerTables (SE.params lam) i) ∧
    operands.length = (if nand then 2 else 1) ∧
    (∀ B ∈ operands, (B.length = 1 ∨ B.length = LevelledHE.nuL lam L) ∧
      ∀ c ∈ B, SE.PairInRange N c) at ha
  obtain ⟨hsetup, ⟨word, key, i, hk, rfl, hi, rfl, rfl⟩, hcount, hoperands⟩ := ha
  apply parsedLayer_invocation hsetup hk hi hcount
  intro B hB
  obtain ⟨hpow, hrange⟩ := hoperands B hB
  refine ⟨?_, hrange⟩
  rcases hpow with h | h
  · exact ⟨0, h⟩
  · exact ⟨_, h⟩

/-- The encoded local input is polynomial in the unary security parameter and
the encoded operand length. This bounds a single block even when the key has
arbitrarily many layers, by the same encoding argument as Part I's lane cost. -/
theorem laneInput_length_le :
    ∃ p : Polynomial ℕ, ∀ a ∈ LaneInvocationSupported,
      (encSELaneInput a).length ≤ p.eval (a.lam + (encPairLists a.operands).length) := by
  have ht := SEInfraAlt.readParamsT_unary
  have hΓ : ComputableInPolyTime (fun lam => (SE.params lam).Gamma) encUnary encUnary :=
    SECircuit.paramGamma_unary.comp Efficiency.unary_logLam
  obtain ⟨t, ht⟩ := ht.exists_polynomial_eval_length_le X
  obtain ⟨g, hg⟩ := hΓ.exists_polynomial_eval_length_le X
  let k : Polynomial ℕ := 2 * (X + 2)
  let row := k * (2 * (12 * t + 1) + 1)
  let tables := (g + 1) * (2 * row + 1)
  refine ⟨3 * X + 8 * t + 2 * tables + 6, ?_⟩
  intro a ha
  obtain ⟨hsetup, hN, htlen, hrows, _, _⟩ := ha
  let n := a.lam + (encPairLists a.operands).length
  have hn : a.lam ≤ n := Nat.le_add_right ..
  have ht' : (SE.params a.lam).t ≤ t.eval n := by
    apply Nat.le_trans _ (Polynomial.eval_mono t hn)
    simpa only [eval_X, encUnary_apply, List.length_replicate] using ht a.lam
  have hg' : (SE.params a.lam).Gamma ≤ g.eval n := by
    apply Nat.le_trans _ (Polynomial.eval_mono g hn)
    simpa only [eval_X, encUnary_apply, List.length_replicate] using hg a.lam
  have hNlen : (encNat a.N).length ≤ 4 * t.eval n :=
    (length_encNat_le_of_lt_two_pow (SEClosed.modulus_field_bound hN)).trans
      (Nat.mul_le_mul_left 4 ht')
  have hJ : (SE.params a.lam).J ≤ k.eval n := by
    simp only [k, eval_mul, eval_add, eval_ofNat, eval_X]
    exact (SEInfraAlt.seDictionaryBudget_le hsetup).trans (by omega)
  have hrowlen (r : List SE.Pair) (hr : r ∈ a.tables) : (encList SE.encSEPair r).length ≤ row.eval n := by
    obtain ⟨hrlen, hrange⟩ := hrows r hr
    have hp (c : SE.Pair) (hc : c ∈ r) : (SE.encSEPair c).length ≤ 12 * t.eval n + 1 := by
      have hcf := (length_encNat_le_of_lt_two_pow (hrange c hc).1).trans (Nat.mul_le_mul_left 4 ht')
      have hcs := (length_encNat_le_of_lt_two_pow (hrange c hc).2).trans (Nat.mul_le_mul_left 4 ht')
      simp only [SE.encSEPair, length_encProd]
      omega
    simp only [row, eval_mul, eval_add, eval_ofNat, eval_one]
    exact (length_encList_le SE.encSEPair r hp).trans (Nat.mul_le_mul (hrlen ▸ hJ) le_rfl)
  have htables : (encPairLists a.tables).length ≤ tables.eval n := by
    simp only [tables, eval_mul, eval_add, eval_ofNat, eval_one]
    exact (length_encList_le (encList SE.encSEPair) a.tables hrowlen).trans
      (Nat.mul_le_mul (htlen ▸ Nat.add_le_add_right hg' 1) le_rfl)
  have hbit : (encBool a.nand).length = 1 := by cases a.nand <;> rfl
  change (encSELaneInput a).length ≤ _
  simp only [encSELaneInput_apply, encSELaneInputFields, length_encProd, encUnary_apply,
    List.length_replicate, hbit, eval_add, eval_mul, eval_ofNat, eval_X]
  change _ ≤ 3 * n + 8 * t.eval n + 2 * tables.eval n + 6
  dsimp only [n] at hn hNlen htables ⊢
  omega

end LevelledHE.Lib.SELevelledAlt

end
