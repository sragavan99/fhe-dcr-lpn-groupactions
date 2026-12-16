module

public import LevelledHE.Lib.Evidence.AcyclicMachines
public import LevelledHE.Lib.FHE.CycleSecurity
public import LevelledHE.Lib.Security.Counting
public import LevelledHE.Lib.Secure.Adaptive
import LevelledHE.Lib.FHE.ClosedKeyShape
import LevelledHE.Lib.Efficiency.CoinPreparation
import LevelledHE.Lib.Efficiency.FieldBounds
import LevelledHE.Lib.Security.Capped
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Probability.PMF.Bind
import LevelledHE.Sanity.Levelled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter ComputableInPolyTime
open scoped NNReal ENNReal

/-- The advantage of a fixed advised test for two adjacent acyclic views. -/
noncomputable def acyclicStepGap (S : LevelledSetup)
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (advice : ℕ → List Bool) (lam h : ℕ) (b : Bool) : ℝ≥0 :=
  Game.advantage
    (distinguishingGame (S.acyclicGame lam h b) (fun word => D ((lam, advice lam), word)))
    (distinguishingGame (S.acyclicGame lam (h + 1) b) (fun word => D ((lam, advice lam), word)))

theorem acyclicFieldCount_polyBounded (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (rList (S.tp lam)).length) := by
  simpa only [Efficiency.rList_tp_eq] using Efficiency.polynomiallyBounded_Rlist_length S

private theorem prefixGap_le (games : ℕ → Game) (m : ℕ) (ε : ℝ≥0)
    (h : ∀ k < m, Game.advantage (games k) (games (k + 1)) ≤ ε) :
    Game.advantage (games 0) (games m) ≤ (m : ℝ≥0) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ ≤ Game.advantage (games 0) (games m) + Game.advantage (games m) (games (m + 1)) :=
        Game.advantage_triangle _ _ _
      _ ≤ (m : ℝ≥0) * ε + ε :=
        add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self _))
      _ = _ := by push_cast; rw [add_mul, one_mul]

/-- Sum the field and challenge errors in each chain and use equality at the two terminal laws. -/
theorem acyclic_exact_secure_of_steps (hAsymptotics : Statements.lem_param_asymptotics)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hsteps : ∀ (D : (ℕ × List Bool) × List Bool → ProbComp Bool),
      IsPPTOn encAdvisedInput encBool D → ∀ advice : ℕ → List Bool,
      PolynomiallyBounded (fun lam => (advice lam).length) →
      (∃ e : ℕ → ℝ≥0, Negligible e ∧
        ∀ lam, S.Tests lam → ∀ b h, h < (rList (S.tp lam)).length →
          acyclicStepGap S D advice lam h b ≤ e lam) ∧
      (∃ lam₀ : ℕ, ∀ lam ≥ lam₀, S.Tests lam → ∀ b,
        (acyclicStepGap S D advice lam (rList (S.tp lam)).length b : ℝ) ≤
          (2 : ℝ) ^ (-dcrExponent εD (S.prm lam).t))) :
    NonuniformlyIndistinguishable (fun lam => S.acyclicGame lam 0 false)
      (fun lam => S.acyclicGame lam 0 true) := by
  intro advice hadv D hD
  obtain ⟨⟨e, hne, he⟩, ⟨n₀, hd⟩⟩ := hsteps D hD advice hadv
  let fields n := (rList (S.tp n)).length
  let dcrError n := Real.toNNReal ((2 : ℝ) ^ (-dcrExponent εD (S.prm n).t))
  let totalError n := (fields n : ℝ≥0) * e n + dcrError n
  have htot : Negligible totalError :=
    (hne.polynomiallyBounded_mul (acyclicFieldCount_polyBounded S)).add
      (Security.negligible_paillier_step hAsymptotics S ht)
  apply negligible_of_eventually_le (htot.add htot)
  filter_upwards [Security.tests_eventually hAsymptotics S ht,
    eventually_ge_atTop n₀] with n hn hn₀
  let G k b := distinguishingGame (S.acyclicGame n k b) (fun word => D ((n, advice n), word))
  have hcut b : Game.advantage (G 0 b) (G (fields n) b) ≤ (fields n : ℝ≥0) * e n :=
    prefixGap_le (fun k => G k b) (fields n) (e n) (fun k hk => he n hn b k hk)
  have hlast b : Game.advantage (G (fields n) b) (G (fields n + 1) b) ≤ dcrError n := by
    apply NNReal.coe_le_coe.mp
    rw [show (dcrError n : ℝ) = (2 : ℝ) ^ (-dcrExponent εD (S.prm n).t) from
      Real.coe_toNNReal _ (Real.rpow_nonneg (by norm_num) _)]
    exact hd n hn₀ hn b
  have hb b : Game.advantage (G 0 b) (G (fields n + 1) b) ≤ totalError n :=
    (Game.advantage_triangle _ _ _).trans (add_le_add (hcut b) (hlast b))
  have hterminal : G (fields n + 1) false = G (fields n + 1) true :=
    congrArg (fun law => distinguishingGame law (fun word => D ((n, advice n), word)))
      (acyclicGame_terminal S n)
  calc
    Game.advantage (G 0 false) (G 0 true) ≤
        Game.advantage (G 0 false) (G (fields n + 1) false) +
        Game.advantage (G (fields n + 1) false) (G 0 true) :=
      Game.advantage_triangle _ _ _
    _ ≤ totalError n + totalError n := by
      rw [hterminal, Game.advantage_comm (G (fields n + 1) true)]
      exact add_le_add (hterminal ▸ hb false) (hb true)

private theorem acyclicCappedGame_indistinguishable_initial (hs : Statements.lem_samplers)
    (ha : Statements.lem_admissible) (hAsymptotics : Statements.lem_param_asymptotics)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (b : Bool) :
    NonuniformlyIndistinguishable (fun lam => S.acyclicCappedGame lam b)
      (fun lam => S.acyclicGame lam 0 b) := by
  intro advice _ A _
  have hdecay := FHE.cycle_samplingError_eventually_le ha hAsymptotics S ht
  let e n := Real.toNNReal (keyCycleSamplingError (S.prm n) n)
  have hne : Negligible e :=
    negligible_of_eventually_le FHE.negligible_two_rpow_cycle_logSquare
      (hdecay.mono fun _ hn => Real.toNNReal_mono hn)
  apply negligible_of_eventually_le hne
  filter_upwards [Security.tests_eventually hAsymptotics S ht] with n hn
  apply FHE.distinguishing_advantage_le_close
  have he : (e n : ℝ≥0∞) = ENNReal.ofReal (keyCycleSamplingError (S.prm n) n) := rfl
  rw [he]
  exact acyclicCappedGame_closeTo hs S n hn b

/-- Capped sampling adds only the negligible key-cycle sampler error at either fixed bit. -/
theorem acyclic_capped_secure (hs : Statements.lem_samplers)
    (ha : Statements.lem_admissible) (hAsymptotics : Statements.lem_param_asymptotics)
    {εD δ εL : ℝ} (S : LevelledSetup) (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hExact : NonuniformlyIndistinguishable (fun lam => S.acyclicGame lam 0 false)
      (fun lam => S.acyclicGame lam 0 true)) :
    NonuniformlyIndistinguishable (fun lam => S.acyclicCappedGame lam false)
      (fun lam => S.acyclicCappedGame lam true) :=
  (acyclicCappedGame_indistinguishable_initial hs ha hAsymptotics S ht false).trans
    (hExact.trans (acyclicCappedGame_indistinguishable_initial hs ha hAsymptotics S ht true).symm)

private theorem acyclicEncryptWord_eq (S : LevelledSetup) (lam : ℕ)
    {keys : (PublicKey × List Bool) × SecretKey} (hkeys : AcyclicKeyShape S lam keys) (b : Bool) :
    acyclicEncryptWord S lam keys.1.2 b = (S.closedEnc lam keys.1.1 b).run := by
  classical
  cases hkeys with
  | clear ht =>
    simp only [acyclicEncryptWord, LevelledSetup.closedEnc, LevelledSetup.enc, ite_eq_right ht]
  | dummy _ =>
    have hzero := Sanity.Levelled.natOfBits_writeBits
      (k := 4 * (S.prm lam).t) (c := 0) (by positivity)
    dsimp only [acyclicEncryptWord]
    rw [List.take_of_length_le (Sanity.Levelled.length_writeBits (4 * (S.prm lam).t) 0).le, hzero]
  | ordinary _ _ _ _ hN =>
    dsimp only [acyclicEncryptWord, encAcyclicPublicKey, encClosedTransitionData, LevelledSetup.tp,
      SchemeParams.toTransitionParams]
    rw [List.append_assoc, List.take_left' (Sanity.Levelled.length_writeBits _ _),
      Sanity.Levelled.natOfBits_writeBits (FHE.modulus_lt_four_width hN)]

private def splitAcyclicView (width : ℕ) (word : List Bool) : List Bool :=
  let n := word.length - width
  encProd encBits encBits (word.take n, word.drop n)

private theorem splitAcyclicView_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => splitAcyclicView a.1 a.2)
      (encProd encUnary encBits) encBits := by
  have hw := fst encUnary encBits
  have hb := snd encUnary encBits
  have hp := unary_sub' (length_bits.comp hb) hw
  exact encoding_comp ((bitsTakeWithInput hb hp).prod (bitsDropWithInput hb hp))

private theorem fixedBitView_eq_acyclicCappedGame_map (S : LevelledSetup) (b : Bool) (lam : ℕ) :
    Secure.fixedBitView (acyclicKeyWords S) (acyclicEncryptWord S) b lam =
      (S.acyclicCappedGame lam b).map (splitAcyclicView (Main.freshWidth S lam)) := by
  simp only [Secure.fixedBitView, acyclicKeyWords, LevelledSetup.acyclicCappedGame,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind]
  apply PMF.bind_congr_on_support
  rintro keys hk
  rw [acyclicEncryptWord_eq S lam (acyclicKeyShape_of_mem S lam hk) b]
  change _ = (S.closedEnc lam keys.1.1 b).run.eval.map
    (fun ct => splitAcyclicView (Main.freshWidth S lam) (keys.1.2 ++ ct))
  apply PMF.map_congr_on_support
  intro ct hc
  have hlen := Main.length_raw_enc S lam keys.1.1 b ct hc
  simp only [splitAcyclicView, List.length_append,
    ← hlen, Nat.add_sub_cancel, List.take_left, List.drop_left]

/-- The capped fixed-bit view carries the full public word and a fixed-width challenge. Splitting
it at that width gives the adaptive chosen-pair IND-CPA game. -/
theorem acyclic_indcpa_of_capped_secure (S : LevelledSetup)
    (hCapped : NonuniformlyIndistinguishable (fun lam => S.acyclicCappedGame lam false)
      (fun lam => S.acyclicCappedGame lam true)) :
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (acyclicKeyWords S)
      (acyclicEncryptWord S) := by
  classical
  have hWidth : PolynomiallyBounded (Main.freshWidth S) := by
    apply (((PolynomiallyBounded.const 4).mul (Efficiency.polynomiallyBounded_t S)).add
      (PolynomiallyBounded.const 1)).mono_of_le
    intro n
    change Main.freshWidth S n ≤ 4 * (S.prm n).t + 1
    by_cases hn : S.Tests n
    · rw [Main.freshWidth, ite_eq_left hn]
      exact Nat.le_succ _
    · rw [Main.freshWidth, ite_eq_right hn]
      exact Nat.le_add_left _ _
  apply Secure.nonuniform_indcpa_of_fixed_bits
  rw [funext (fixedBitView_eq_acyclicCappedGame_map S false),
    funext (fixedBitView_eq_acyclicCappedGame_map S true)]
  exact FHE.nonuniformlyIndistinguishable_map_with_parameter hCapped hWidth
    splitAcyclicView_polyTime

end LevelledHE.Lib.Evidence

end
