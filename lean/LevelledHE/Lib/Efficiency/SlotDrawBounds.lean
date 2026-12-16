module

public import LevelledHE.Defs.SlotCost
public import LevelledHE.Lib.Efficiency.KeyGenLength
public import LevelledHE.Lib.Efficiency.PrimeEndpoint
import LevelledHE.Lib.Decoder.Arithmetic
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! Polynomial encoding lengths for the three supported inputs of the drawn slot procedures.
Adapted from the first version's `Lib/EfficiencyAlt/SlotDrawBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Encoding Turing.MultiTapeTM Polynomial

private theorem exists_drawWidthBounds (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ∃ B : Polynomial ℕ, ∀ lam,
      4 * (S.tp lam).t ≤ B.eval lam ∧
      (∀ r ∈ (S.tp lam).R, r ≤ B.eval lam) ∧
      (∀ r, (S.tp lam).d r ≤ B.eval lam) := by
  let c := PolynomiallyBounded.const
  let T (lam : ℕ) := 4 * (S.prm lam).t
  let R (lam : ℕ) := 2 * (S.prm lam).y'
  let D (lam : ℕ) := 4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1
  have hT : PolynomiallyBounded T := (c 4).mul (polynomiallyBounded_t S)
  have hR : PolynomiallyBounded R := (c 2).mul (polynomiallyBounded_y' S hθ)
  have hD : PolynomiallyBounded D :=
    ((c 4).mul ((polynomiallyBounded_nstar S).add
      (polynomiallyBounded_Rlist_length S))).add (c 1)
  obtain ⟨b, d, h⟩ := polynomiallyBounded_iff_le.mp ((hT.add hR).add hD)
  let B : Polynomial ℕ := C b * (X + 1) ^ d
  refine ⟨B, fun lam => ?_⟩
  have hB : T lam + R lam + D lam ≤ B.eval lam := by
    simpa only [B, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] using h lam
  refine ⟨(show T lam ≤ _ by omega).trans hB, ?_, ?_⟩
  · intro r hr
    have hmem : r ∈ (S.prm lam).Rlist := by
      simpa only [LevelledSetup.tp, SchemeParams.toTransitionParams, List.mem_toFinset] using hr
    have hr' : r ≤ R lam := (Sanity.Params.Rlist_lt_two_y' S.alpha S.theta S.delta' lam r hmem).le
    exact hr'.trans ((show R lam ≤ _ by omega).trans hB)
  · intro r
    exact (d_le (S.prm lam) r).trans ((show D lam ≤ _ by omega).trans hB)

private theorem length_encNat_le_value (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le_self n

private theorem length_encNat_of_operand (S : LevelledSetup) {lam : ℕ} (ht : S.Tests lam)
    {key : TransitionData} (hkey : key.WellFormed (S.tp lam)) {c : ℕ} (hc : c < key.N ^ 2) :
    (encNat c).length ≤ 4 * (S.tp lam).t := by
  have ht' : 64 ≤ (S.tp lam).t := ht.t_ge
  exact length_encNat_le_of_lt_two_pow (hc.trans (Decoder.modulus_sq_lt_two_pow (by omega) hkey.1))

private theorem length_encSlotGate_le {N B : ℕ} {gate : SlotGate}
    (hg : LevelledSetup.SlotGate.OperandsBelow N gate)
    (hb : ∀ c < N ^ 2, (encNat c).length ≤ B) :
    (encSlotGate gate).length ≤ 4 * B + 6 := by
  cases gate with
  | nand c₁ c₂ =>
    have h₁ := hb c₁ hg.1
    have h₂ := hb c₂ hg.2
    enc_len [encSlotGate_apply, encSlotGate_toSum]
  | id c =>
    have hc := hb c hg
    enc_len [encSlotGate_apply, encSlotGate_toSum]
  | const b =>
    enc_len [encSlotGate_apply, encSlotGate_toSum]

/-- A lifted read's drawn input and the number of requested lift coins fit under one polynomial. -/
theorem exists_polynomial_readDrawnInput_length_add_budget (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.ReadDrawnSupported (),
      (encReadDrawnInput a).length + (S.tp a.1).d a.2.2.1 * (a.2.2.1 - 1) ≤ p.eval a.1 := by
  obtain ⟨K, hK⟩ := exists_polynomial_encTransitionData_wellFormed_length_le had S
  obtain ⟨B, hB⟩ := exists_drawWidthBounds S hθ
  let p : Polynomial ℕ := 2 * X + 3 + 2 * K + 2 * B + B * (2 * B + 1) + B * B
  refine ⟨p, ?_⟩
  rintro ⟨lam, key, r, ω⟩ ⟨ht, hk, hr, hω, hx⟩
  obtain ⟨hT, hR, hD⟩ := hB lam
  have hkey := hK lam key ht hk
  have hrsize := (length_encNat_le_value r).trans (hR r hr)
  have hωsize : (encList encNat ω).length ≤ B.eval lam * (2 * B.eval lam + 1) :=
    (length_encList_le encNat ω fun x hx' =>
      (length_encNat_le_value x).trans ((hx x hx').le.trans (hR r hr))).trans
        (Nat.mul_le_mul_right _ (hω.trans_le hT))
  have hbudget : (S.tp lam).d r * (r - 1) ≤ B.eval lam * B.eval lam :=
    Nat.mul_le_mul (hD r) ((Nat.sub_le r 1).trans (hR r hr))
  simp only [encReadDrawnInput, length_encProd, encUnary_apply, List.length_replicate, p,
    eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
  omega

/-- The encoded input of a lifted read has polynomial length on the drawn support. -/
theorem exists_polynomial_readDrawnInput_length (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.ReadDrawnSupported (), (encReadDrawnInput a).length ≤ p.eval a.1 := by
  obtain ⟨p, hp⟩ := exists_polynomial_readDrawnInput_length_add_budget S hθ had
  exact ⟨p, fun a ha => (Nat.le_add_right _ _).trans (hp a ha)⟩

/-- The encoded input of a decryption polynomial has polynomial length on the drawn support. -/
theorem exists_polynomial_decPolyDrawnInput_length (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.DecPolyDrawnSupported (),
      (encDecPolyDrawnInput a).length ≤ p.eval a.1 := by
  obtain ⟨K, hK⟩ := exists_polynomial_encTransitionData_wellFormed_length_le had S
  obtain ⟨B, hB⟩ := exists_drawWidthBounds S hθ
  let p : Polynomial ℕ := 2 * X + 2 + 2 * K + B
  refine ⟨p, ?_⟩
  rintro ⟨lam, key, c⟩ ⟨ht, hk, hc⟩
  have hkey := hK lam key ht hk
  have hct := (length_encNat_of_operand S ht hk hc).trans (hB lam).1
  simp only [encDecPolyDrawnInput, length_encProd, encUnary_apply, List.length_replicate, p,
    eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- The encoded input of a slot has polynomial length on the drawn support. -/
theorem exists_polynomial_slotDrawnInput_length (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.SlotDrawnSupported (), (encSlotDrawnInput a).length ≤ p.eval a.1 := by
  obtain ⟨K, hK⟩ := exists_polynomial_encTransitionData_wellFormed_length_le had S
  obtain ⟨B, hB⟩ := exists_drawWidthBounds S hθ
  let p : Polynomial ℕ := 2 * X + 8 + 2 * K + 4 * B
  refine ⟨p, ?_⟩
  rintro ⟨lam, key, gate⟩ ⟨ht, hk, hg⟩
  have hkey := hK lam key ht hk
  have hgate := length_encSlotGate_le hg fun c hc =>
    (length_encNat_of_operand S ht hk hc).trans (hB lam).1
  simp only [encSlotDrawnInput, length_encProd, encUnary_apply, List.length_replicate, p,
    eval_add, eval_mul, eval_ofNat, eval_X]
  omega

end LevelledHE.Lib.Efficiency

end
