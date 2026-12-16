module

public import LevelledHE.Statements.thm_levelled_secure
public import LevelledHE.Lib.Security.Slots
public import LevelledHE.Lib.Security.Counting
public import LevelledHE.Lib.Security.MaskStep
public import LevelledHE.Lib.Security.MaskSupport
public import LevelledHE.Lib.Security.PaillierFinish
public import LevelledHE.Lib.Security.PaillierStepCapped
public import LevelledHE.Lib.Security.PaillierStepPrimes
public import LevelledHE.Lib.Security.PaillierStepTest
public import LevelledHE.Lib.SecurityAlt.PaillierAdvice
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachine
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_chain
import LevelledHE.Proofs.lem_mask_hybrid
import LevelledHE.Proofs.lem_paillier_hybrid
import LevelledHE.Proofs.lem_param_asymptotics
import LevelledHE.Proofs.lem_samplers
import LevelledHE.Lib.Efficiency.SizeBounds
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! Security of the levelled scheme with its evaluation key public.

The chain and the selected-step counting follow the first version’s proof. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Lib.Secure Lib.SecureAlt Lib.Security
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The Paillier simulator in the ciphertext case of “One step” in the proof of
`thm:levelled-secure` in `p1_security.tex` at `f8b6d4a6` has a strict PPT implementation.
Its advice specifies the setup parameters and selected slot, and has polynomial length. -/
private theorem paillier_template_machine_certificate
    (εD δ εL : ℝ) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool) (selected : ℕ → PaillierSlot)
    (hSelected : ∀ n, (selected n).Valid (S.prm n) (L n)) :
    ∃ (Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ))
      (simAdvice : ℕ → List Bool),
      IsPPTOn encAdvisedInput (encProd encBits encNat) Sim ∧
      PolynomiallyBounded (fun n => (simAdvice n).length) ∧
      ∀ n N,
        (Sim ((n, simAdvice n), encNat N)).eval =
          (drawPaillierTemplate (S.prm n) (logLam n) (L n) b (selected n) N).run.eval.map
            (fun v => (encPaillierAux v, readPaillierPlaintext (selected n) N b v)) := by
  obtain ⟨Sim, hSim, hLaw⟩ := Lib.SecurityAlt.exists_paillierTemplate_machine
  let advice n := Lib.SecurityAlt.encPaillierMachineAdvice
    (Lib.SecurityAlt.paillierMachineAdvice (S.prm n) (logLam n) (L n) b (selected n))
  refine ⟨Sim, advice, hSim, ?_, fun n N =>
    hLaw n (S.prm n) (logLam n) (L n) b (selected n) N⟩
  exact Lib.SecurityAlt.polynomiallyBounded_paillierMachineAdvice_length
    lem_samplers lem_admissible lem_param_asymptotics S hTemplate L hL b selected hSelected

/-- One Paillier change at a nonuniformly selected ciphertext slot. This is the
ciphertext case of “One step” in `p1_security.tex` at paper freeze `f8b6d4a6`.
The simulator omits the selected modulus's factors and the selected ciphertext's
randomizer, substitutes the challenge modulus at its place, and outputs a fixed
auxiliary word and zero plaintext on prime exhaustion. -/
private theorem secure_paillier_selected_step
    (εD δ εL : ℝ) (hεD : 0 < εD) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hDCR : DCRAssumption εD)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool)
    (loc : ℕ → PaillierSlot) (active : ℕ → Bool)
    (hLoc : ∀ n, active n = true → (loc n).Valid (S.prm n) (L n))
    (advice : ℕ → List Bool) (hAdvice : PolynomiallyBounded (fun n => (advice n).length))
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D) :
    Negligible (fun n => if active n then
      Game.advantage
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n))) fun word =>
          D ((n, advice n), word))
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n) + 1)) fun word =>
          D ((n, advice n), word))
      else 0) := by
  let selected n := if active n then loc n else PaillierSlot.challenge
  have hSelected n : (selected n).Valid (S.prm n) (L n) := by
    by_cases ha : active n = true
    · simpa only [selected, ite_eq_left ha] using hLoc n ha
    · simp only [selected, ite_eq_right ha, PaillierSlot.Valid]
  let budget n := chainDrawBudget (S.prm n) (L n)
  have hBudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hTemplate L hL
  let wordAdvice n := encPaillierTestAdvice ((S.prm n).t, selected n, advice n)
  have hWordAdvice : PolynomiallyBounded (fun n => (wordAdvice n).length) := by
    have ht := Lib.Efficiency.polynomiallyBounded_t S
    have hLimit : PolynomiallyBounded (fun n => 2 * (S.prm n).t + 12 * budget n +
        (advice n).length + 12) := by fun_prop
    apply hLimit.mono_of_le
    intro n
    apply Lib.Security.length_encPaillierTestAdvice_le
    have hs := hSelected n
    cases he : selected n <;>
      rw [he] at hs <;>
      exact paillierSlot_coordinates_le_chainDrawBudget hs
  obtain ⟨W, hW, hReplay⟩ := Lib.Security.exists_paillierStep_test hD
  obtain ⟨Sim, simAdvice, hSim, hSimAdvice, hSimLaw⟩ :=
    paillier_template_machine_certificate εD δ εL S hTemplate L hL b selected hSelected
  let loss n := (budget n : ℝ≥0) * chainRequestError n
  have hLoss : Negligible loss :=
    (negligible_chainRequestError.mul_polynomiallyBounded hBudget).congr (fun n => mul_comm _ _)
  refine secure_paillier_selected_step_of_machines lem_samplers lem_paillier_hybrid lem_param_asymptotics
    εD δ εL hεD S hTemplate hDCR L b loc active hLoc advice D encPaillierAux Sim
    hSim simAdvice hSimAdvice W hW wordAdvice hWordAdvice ?_ ?_ ?_ loss hLoss ?_
  · intro n ht m hm
    exact Lib.Security.isModulus_of_mem_dcrModulusLaw lem_samplers ht.t_ge hm
  · intro n _ ha N _
    simpa only [selected, ite_eq_left ha] using hSimLaw n N
  · intro n _ ha N v c
    simpa only [wordAdvice, selected, ite_eq_left ha] using
      hReplay n (S.prm n).t (loc n) (advice n) N v c
  · intro n ht _ N hN
    simpa only [loss, budget, ENNReal.coe_mul, ENNReal.coe_natCast] using
      Lib.Security.closeTo_paillierTemplate_capped_exact lem_samplers S hTemplate.one_le_theta
        n (L n) b (loc n) N ht hN

/-- One mask change at a nonuniformly selected masked-exponent slot. This is
the masked-exponent case of “One step” in the proof of `thm:levelled-secure` in
`p1_security.tex` at paper freeze `f8b6d4a6`. The simulator omits this matrix and secret mask, keeps the shift
provided by the source modulus's factors, and outputs fixed auxiliary data and
zero shift on prime exhaustion. -/
private theorem secure_mask_selected_step
    (εD δ εL : ℝ) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hLPN : LPNAssumption εL δ)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool)
    (loc : ℕ → MaskSlot) (active : ℕ → Bool)
    (hLoc : ∀ n, active n = true → (loc n).Valid (S.prm n) (L n))
    (advice : ℕ → List Bool) (hAdvice : PolynomiallyBounded (fun n => (advice n).length))
    (D : (ℕ × List Bool) × List Bool → ProbComp Bool) (hD : IsPPTOn encAdvisedInput encBool D) :
    Negligible (fun n => if active n then
      Game.advantage
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n))) fun word =>
          D ((n, advice n), word))
        (distinguishingGame (chainHybridWord S n (L n) b ((loc n).index (S.prm n) + 1)) fun word =>
          D ((n, advice n), word))
      else 0) := by
  have hTests : ∀ᶠ n in Filter.atTop, S.Tests n :=
    tests_eventually lem_param_asymptotics S hTemplate
  obtain ⟨K, hK, hBound⟩ := exists_polynomial_drawMaskAux_advice_length_le
    lem_samplers lem_admissible lem_param_asymptotics S hTemplate L hL b loc
  apply Lib.Security.secure_mask_selected_step lem_mask_hybrid lem_samplers εD δ εL
    S hTemplate hLPN L hL b loc active hLoc advice hAdvice D hD hTests
  · exact ⟨K, hK, fun n ht ha => hBound n ht (hLoc n ha)⟩
  · intro n ht ha aux haux A y
    exact replayMaskWord_of_mem_drawMaskAux lem_samplers lem_admissible
      S n (L n) ht b (loc n) (hLoc n ha) haux A y

/-- The exact chain's two fixed-bit endpoints are connected by separating the selected changes
into Paillier and mask slots. -/
private theorem secure_chain_exact_bits
    (εD δ εL : ℝ) (hεD : 0 < εD) (S : LevelledSetup)
    (hTemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (hDCR : DCRAssumption εD) (hLPN : LPNAssumption εL δ)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    NonuniformlyIndistinguishable
      (fun n => (DrawComp.exactEval (S.chainView n (L n) false)).map encodeView)
      (fun n => (DrawComp.exactEval (S.chainView n (L n) true)).map encodeView) := by
  let height n := chainSlots (S.prm n) (L n)
  have hHeight : PolynomiallyBounded height :=
    PolynomiallyBounded.mono_of_le
      (chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hTemplate L hL)
      (fun n => chainSlots_le_chainDrawBudget (S.prm n) (L n))
  have hbit (b : Bool) :
      NonuniformlyIndistinguishable (fun n => chainHybridWord S n (L n) b 0)
        (fun n => (DrawComp.exactEval (S.chainView n (L n) b)).map encodeView) := by
    rw [show (fun n => (DrawComp.exactEval (S.chainView n (L n) b)).map encodeView) =
        (fun n => chainHybridWord S n (L n) b (height n)) from funext fun n =>
      (chainHybridWord_all S n (L n) b).symm]
    apply indistinguishable_of_selected_steps height
      (fun n => chainSlots_pos (S.prm n) (L n)) hHeight
    intro idx hidx advice hAdvice D hD
    let loc n := slotAt (S.prm n) (idx n)
    let paillier n := match loc n with
      | .inl s => s
      | .inr _ => .challenge
    let mask (n : ℕ) : MaskSlot := match loc n with
      | .inl _ => ⟨0, 0, 0⟩
      | .inr s => s
    let usePaillier n := match loc n with
      | .inl _ => true
      | .inr _ => false
    have hp n (hn : usePaillier n = true) :
        (paillier n).Valid (S.prm n) (L n) ∧ (paillier n).index (S.prm n) = idx n := by
      have h := slotAt_valid (S.prm n) (L n) (idx n) (hidx n)
      change (match loc n with
        | .inl s => s.Valid (S.prm n) (L n) ∧ s.index (S.prm n) = idx n
        | .inr s => s.Valid (S.prm n) (L n) ∧ s.index (S.prm n) = idx n) at h
      cases hs : loc n with
      | inl s =>
        rw [hs] at h
        simpa only [paillier, hs] using h
      | inr s => simp only [usePaillier, hs, Bool.false_eq_true] at hn
    have hm n (hn : (!usePaillier n) = true) :
        (mask n).Valid (S.prm n) (L n) ∧ (mask n).index (S.prm n) = idx n := by
      have h := slotAt_valid (S.prm n) (L n) (idx n) (hidx n)
      change (match loc n with
        | .inl s => s.Valid (S.prm n) (L n) ∧ s.index (S.prm n) = idx n
        | .inr s => s.Valid (S.prm n) (L n) ∧ s.index (S.prm n) = idx n) at h
      cases hs : loc n with
      | inl s => simp only [usePaillier, hs, Bool.not_true, Bool.false_eq_true] at hn
      | inr s =>
        rw [hs] at h
        simpa only [mask, hs] using h
    have hppt := secure_paillier_selected_step εD δ εL hεD S hTemplate hDCR L hL b
      paillier usePaillier (fun n h => (hp n h).1) advice hAdvice D hD
    have hmpt := secure_mask_selected_step εD δ εL S hTemplate hLPN L hL b
      mask (fun n => !usePaillier n) (fun n h => (hm n h).1) advice hAdvice D hD
    apply negligible_of_negligible_restrictions usePaillier
    · refine hppt.congr fun n => ?_
      by_cases h : usePaillier n = true
      · simp only [ite_eq_left h, (hp n h).2]
      · simp only [ite_eq_right h]
    · refine hmpt.congr fun n => ?_
      cases h : usePaillier n with
      | false =>
        have hn : (!usePaillier n) = true := by simp only [h, Bool.not_false]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, (hm n hn).2]
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine (hbit false).symm.trans ?_
  simpa only [chainHybridWord_zero] using hbit true

theorem thm_levelled_secure : Statements.thm_levelled_secure := by
  intro εD δ εL _ _ hεD _ S hTemplate hDCR hLPN L hL
  apply nonuniform_indcpa_of_fixed_bits
  have view_eq (b : Bool) :
      fixedBitView (S.keyGenWord L) S.encWord b =
        fun n => (ProbComp.eval (DrawComp.run (S.chainView n (L n) b))).map encodeView := by
    funext n
    rw [fixed_bit_view_eq_map, (lem_chain S n (L n) b).1]
  rw [view_eq false, view_eq true]
  have hCapped := chain_capped_exact lem_samplers lem_admissible lem_param_asymptotics S hTemplate L hL
  exact (hCapped false).trans
    ((secure_chain_exact_bits εD δ εL hεD S hTemplate hDCR hLPN L hL).trans (hCapped true).symm)

end LevelledHE

end
