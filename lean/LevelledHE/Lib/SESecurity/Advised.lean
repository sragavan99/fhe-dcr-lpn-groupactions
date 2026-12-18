module

public import LevelledHE.Lib.SESecurity.ViewShape
public import LevelledHE.Lib.SEInfra.AdvisedCircuit
public import LevelledHE.Statements.lem_se_tests
import LevelledHE.Lib.Efficiency.SizeBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open SE

theorem polynomiallyBounded_t : PolynomiallyBounded (fun lam => (SE.params lam).t) :=
  Efficiency.polynomiallyBounded_logLam.pow 4

theorem polynomiallyBounded_levelledViewWidth (hTests : LevelledHE.Statements.lem_se_tests)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    PolynomiallyBounded (fun lam => levelledViewWidth (SE.params lam) (L lam)) := by
  have ht := polynomiallyBounded_t
  have hΓ : PolynomiallyBounded (fun lam => (SE.params lam).Gamma) := by
    change PolynomiallyBounded (fun lam => paramΓ (SE.params lam).t)
    have h : PolynomiallyBounded (fun lam => 9 * (64 * ((SE.params lam).t + 1)) ^ 3 + 1) := by
      fun_prop
    apply h.mono_of_le
    intro lam
    dsimp only
    unfold paramΓ
    gcongr
    exact Efficiency.clog_two_le_self _
  have hM : PolynomiallyBounded (fun lam => (SE.params lam).M (L lam)) := by
    simp only [SE.SchemeParams.M]
    fun_prop
  have hJ : PolynomiallyBounded (fun lam => (SE.params lam).J) := by
    have hN : PolynomiallyBounded (fun lam : ℕ => 2 * (lam + 2 + 1)) := by fun_prop
    apply hN.mono
    filter_upwards [eventually_ge_atTop SE.setupCutoff] with lam hl
    have h := (hTests.2.1 _ hl).dictionary_budget
    change (SE.params lam).J ≤ 2 ^ logLam lam at h
    exact h.trans (Efficiency.two_pow_clog_le (lam + 2))
  unfold levelledViewWidth evalKeyWidth
  fun_prop

theorem exists_advisedTest_for_PPT
    {F : (ℕ × List Bool) × List Bool → ProbComp Bool} (hF : IsPPTOn encAdvisedInput encBool F)
    (hTest : Statements.lem_se_tests) (hChain : Statements.lem_se_chain)
    (P : PrimeSampler) (L : ℕ → ℕ) (hL : PolynomiallyBounded L)
    (advice : ℕ → List Bool) (ha : PolynomiallyBounded (fun lam => (advice lam).length)) :
    ∃ D : AdvisedTest, D.run = F ∧ PolynomialLevelledTest P D L advice := by
  obtain ⟨time, htP, ht⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hF
  let D : AdvisedTest := ⟨F, time, ht⟩
  have hW := polynomiallyBounded_levelledViewWidth hTest L hL
  let len (lam : ℕ) := 4 * lam + 2 * (advice lam).length +
    levelledViewWidth (SE.params lam) (L lam) + 4
  have hlen : PolynomiallyBounded len := by dsimp only [len]; fun_prop
  obtain ⟨c, d, hc⟩ := htP.exists_le
  have hg : PolynomiallyBounded (fun lam => (advice lam).length + c * (len lam + 1) ^ d) :=
    by fun_prop
  obtain ⟨p, hp⟩ := hg.exists_polynomial_le
  refine ⟨D, rfl, p, fun lam => ?_⟩
  constructor
  · exact_mod_cast (Nat.le_add_right _ _).trans (hp lam).2
  · intro w hw
    have hword : w.length ≤ levelledViewWidth (SE.params lam) (L lam) := by
      obtain hb | hb := hw
      all_goals
        have hh := length_of_mem_levelledViewLaw hChain P lam (L lam) _ hb
        rw [hh]
        split
        · exact le_rfl
        · unfold levelledViewWidth
          omega
    have hwLen : (encAdvisedInput ((lam, advice lam), w)).length ≤ len lam := by
      simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
        encBits_apply, List.length_replicate, len]
      omega
    have ht' := (hc ((lam, advice lam), w)).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hwLen) d))
    exact_mod_cast ht'.trans ((Nat.le_add_left _ _).trans (hp lam).2)

/-- Clock the supported machine, compile a Boolean circuit family, and fix a
maximizing tape separately at each security parameter. -/
theorem exists_levelledCircuitFamily_of_advisedTest (hTests : Statements.lem_se_tests)
    (hChain : Statements.lem_se_chain) (P : PrimeSampler) (L : ℕ → ℕ) (hL : PolynomiallyBounded L)
    (A : AdvisedTest) (advice : ℕ → List Bool) (hA : PolynomialLevelledTest P A L advice) :
    ∃ D : (lam : ℕ) → BinaryBooleanCircuit (levelledViewWidth (SE.params lam) (L lam)) 1,
      PolynomiallyBounded (fun lam => booleanCircuitSize (D lam)) ∧
      ∀ lam, SE.SetupTests lam → (levelledAdvantage P A lam (L lam) (advice lam) : ℝ) ≤
        circuitAdvantage (D lam) (levelledViewLaw P lam (L lam) false)
          (levelledViewLaw P lam (L lam) true) := by
  obtain ⟨p, hp⟩ := hA
  let w lam := levelledViewWidth (SE.params lam) (L lam)
  let F (lam : ℕ) (b : Bool) := levelledViewLaw P lam (L lam) b
  let words lam := (F lam false).support ∪ (F lam true).support
  let cfg (lam : ℕ) := ((lam, advice lam), w lam)
  let configEnc := encProd (encProd encUnary encBits) encUnary
  let supported (lam : ℕ) : Set ((ℕ × List Bool) × List Bool) :=
    {a | a.1 = (lam, advice lam) ∧ a.2 ∈ words lam}
  let g x := (p.sum fun _ c => c) * (x + 1) ^ p.natDegree
  have hg : PolynomiallyBounded g := by dsimp only [g]; fun_prop
  have hBound (lam : ℕ) (a : (ℕ × List Bool) × List Bool) (ha : a ∈ supported lam) :
      A.time a ≤ g (encAdvisedInput a).length := by
    rcases a with ⟨⟨m, adv⟩, word⟩
    obtain ⟨he, hw⟩ := ha
    cases he
    have ht := (hp lam).2 word hw
    have ht' : A.time ((lam, advice lam), word) ≤ p.eval lam := by exact_mod_cast ht
    apply ht'.trans
    apply Lib.Main.eval_le_poly_envelope p
    simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
      encBits_apply, List.length_replicate]
    omega
  obtain ⟨coins, C, _, q, _, _, hC, hLaw⟩ := Lib.SEInfra.exists_advisedCircuitFamily A hg hBound
    (enc := configEnc) (ComputableInPolyTime.snd (encProd encUnary encBits) encUnary)
    (ComputableInPolyTime.fst (encProd encUnary encBits) encUnary)
  have hchoose (lam : ℕ) :
      ∃ D : BinaryBooleanCircuit (w lam) 1, D.size ≤ (C (cfg lam)).size + 2 ∧
        (SE.SetupTests lam → (levelledAdvantage P A lam (L lam) (advice lam) : ℝ) ≤
          circuitAdvantage D (F lam false) (F lam true)) := by
    by_cases ht : SE.SetupTests lam
    · have htest : paramsTestsPass lam = true := decide_eq_true ht
      have hWidth (word : List Bool) (hw : word ∈ words lam) : word.length = w lam := by
        obtain h | h := hw
        all_goals
          simpa only [htest, ite_true] using length_of_mem_levelledViewLaw hChain P lam (L lam) _ h
      have hmix (word : List Bool) (hw : word ∈ words lam) :
          ProbComp.eval (A.atSize lam (advice lam) word) =
            (PMF.uniformOfFintype (BitString (coins (cfg lam)))).map
              (fun tape => evalBooleanWord (Lib.SEInfra.fixBooleanTape (C (cfg lam)) tape) word 0) := by
        exact hLaw lam (cfg lam) word ⟨rfl, hw⟩ (hWidth word hw)
      obtain ⟨D, hSize, hAdv⟩ :=
        Lib.SEInfra.exists_tapeFixedCircuit_advantage A (advice lam) (C (cfg lam)) (F lam false) (F lam true) hmix
      exact ⟨D, hSize.le, fun _ => hAdv⟩
    · exact ⟨Lib.SEInfra.fixBooleanTape (C (cfg lam)) (fun _ => false),
        (Lib.SEInfra.size_fixBooleanTape _ _).le, fun h => (ht h).elim⟩
  choose D hSize hAdv using hchoose
  refine ⟨D, ?_, hAdv⟩
  have ha : PolynomiallyBounded (fun lam => (advice lam).length) := by
    exact (PolynomiallyBounded.polynomial_eval p).mono_of_le fun lam => by
      exact_mod_cast (hp lam).1
  have hW : PolynomiallyBounded w := polynomiallyBounded_levelledViewWidth hTests L hL
  have hConfigLen : PolynomiallyBounded (fun lam => (configEnc (cfg lam)).length) := by
    simp only [configEnc, cfg, length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
    fun_prop
  have hBound : PolynomiallyBounded (fun lam => w lam + (q.eval (configEnc (cfg lam)).length + 2)) :=
    hW.add (((PolynomiallyBounded.polynomial_eval q).comp hConfigLen).add (PolynomiallyBounded.const 2))
  exact hBound.mono_of_le fun lam =>
    Nat.add_le_add_left ((hSize lam).trans (Nat.add_le_add_right (hC (cfg lam)) _)) _

end LevelledHE.Lib.SESecurity

end
