module

public import LevelledHE.Defs.Amend.KDM
public import LevelledHE.Sanity.Assumptions
public import LevelledHE.Sanity.Cycle
public import LevelledHE.Sanity.Params

/-! Checks of EXB's fixed-width wire format, independent coins, digit order, and losses. -/

@[expose] public section

namespace LevelledHE.Sanity.KDM

open Cslib.Crypto Cslib.Probability

theorem exb_fixed_width {n : ℕ} (t : ℕ) (v : ExponentCiphertextView n) :
    (encExponentCiphertextView t v).length = 4 * t * (n + 2) := by
  have h (values : List ℕ) :
      (values.flatMap (writeBits (4 * t))).length = values.length * (4 * t) := by
    induction values with
    | nil => simp
    | cons x xs ih => simp [writeBits, Nat.succ_mul, Nat.add_comm]
  simp only [encExponentCiphertextView, List.length_append, h, List.length_ofFn]
  simp only [writeBits, List.length_ofFn]
  ring

theorem exb_encoding_order :
    encExponentCiphertextView 1
        (⟨5, fun i : Fin 2 => if i.val = 0 then 9 else 6, 1⟩ : ExponentCiphertextView 2) =
      writeBits 4 5 ++ writeBits 4 9 ++ writeBits 4 6 ++ writeBits 4 1 := by
  decide

theorem exb_clean_challenge_marginal (b : Bool) :
    (exponentCiphertextView 3 (fun _ (_ : Fin 2) => 0) b).map
        (fun v => (v.modulus, v.challenge)) =
      (dcrModulusLaw 3).bind (fun d =>
        ((drawCleanBit 3 d.modulus b).exactEval).map (Prod.mk d.modulus)) := by
  simp [exponentCiphertextView, PMF.map_bind]
  rfl

/-- With the same plaintext in two positions there is a supported view with distinct ciphertexts.
The randomizers can be `1` and `2` under the toy modulus `35`. -/
theorem exb_separate_randomizers :
    ∃ v ∈ (exponentCiphertextView 3 (fun _ (_ : Fin 2) => 0) false).support,
      v.ciphertexts 0 ≠ v.ciphertexts 1 := by
  let d := LevelledHE.Sanity.Assumptions.d57
  let ρ : Fin 2 → (ZMod (d.modulus ^ 2))ˣ := fun i =>
    if i.val = 0 then 1 else ZMod.unitOfCoprime 2 (by decide)
  obtain ⟨c, hc⟩ := ((drawCleanBit 3 d.modulus false).exactEval).support_nonempty
  refine ⟨⟨d.modulus, fun i => (encrypt d.modulus 0 (ρ i)).val, c⟩, ?_, ?_⟩
  · unfold exponentCiphertextView
    refine (PMF.mem_support_bind_iff _ _ _).2
      ⟨d, LevelledHE.Sanity.Assumptions.dcrModulusLaw_3.2, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨ρ, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ?_⟩
    exact PMF.mem_support_pure_iff _ _ |>.2 rfl
  · change (encrypt d.modulus 0 (ρ 0)).val ≠ (encrypt d.modulus 0 (ρ 1)).val
    decide

theorem exb_passing_bit_law (α θ δ' : ℚ) (lam : ℕ) (b : Bool)
    (h : SetupTests α θ δ' lam) :
    let P := params α θ δ' lam
    exbGame α θ δ' lam b =
      (exponentCiphertextView P.t (fun N (i : Fin (4 * P.t)) =>
        ((decExp N P.toTransitionParams.Q).testBit i).toNat) b).map
        (encExponentCiphertextView P.t) := by
  simp only [exbGame, h, ↓reduceIte, exponentBits]
  rfl

theorem exb_failed_at_zero (b : Bool) :
    exbGame (9/2) 4 (3/5) 0 b = PMF.pure [] ∧
      exbDigitGame (9/2) 4 (3/5) 0 3 b = PMF.pure [] := by
  have h : ¬ SetupTests (9/2) 4 (3/5) 0 := by
    intro tests
    have ht := tests.t_ge
    rw [LevelledHE.Sanity.Params.t0] at ht
    omega
  simp [exbGame, exbDigitGame, h]

theorem exb_base_four_digits :
    exponentDigit 27 2 0 = 3 ∧ exponentDigit 27 2 1 = 2 ∧ exponentDigit 27 2 2 = 1 := by
  decide

theorem exb_powers_and_final_digit :
    exbDigitProduct 2 1 (fun i : Fin 5 => i.val + 2) = 100 ∧
      exbDigitProduct 2 2 (fun i : Fin 5 => i.val + 2) = 6 := by
  decide

theorem exb_passing_digit_law (α θ δ' : ℚ) (lam : ℕ) (b : Bool)
    (h : SetupTests α θ δ' lam) :
    let P := params α θ δ' lam
    exbDigitGame α θ δ' lam 3 b =
      (exponentCiphertextView P.t (fun N (j : Fin ((4 * P.t + 2) / 3)) =>
        (decExp N P.toTransitionParams.Q) / 2 ^ (3 * j.val) % 8) b).map
        (encExponentCiphertextView P.t) := by
  simp only [exbDigitGame, h, ↓reduceIte]
  rfl

theorem exb_sampler_coefficients :
    exbSamplingError LevelledHE.Sanity.Cycle.testParams 0 = 44 + 4 * Real.exp (-2) ∧
      exbSamplingError LevelledHE.Sanity.Cycle.testParams 1 = 44 + 5 * Real.exp (-2) := by
  have hV : numVars LevelledHE.Sanity.Cycle.testParams.toTransitionParams = 22 := by
    rw [numVars, Fintype.card_coe]
    decide
  unfold exbSamplingError
  rw [hV]
  norm_num [LevelledHE.Sanity.Cycle.testParams, Real.rpow_neg_one]

end LevelledHE.Sanity.KDM

end
