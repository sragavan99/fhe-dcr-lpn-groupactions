module

public import LevelledHE.Statements.lem_slot_bits
import LevelledHE.Lib.Costs.CoefficientBounds
import LevelledHE.Lib.Decoder.Arithmetic
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_param_cost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Foundations.Data.Nat.BinarySize

@[expose] public section

namespace LevelledHE

open Cslib Turing.MultiTapeTM MvPolynomial Lib.Costs
open scoped Matrix

private structure SlotParameterBounds (π : TransitionParams) (b : ℕ) : Prop where
  vars : numVars π ≤ b
  fields : π.R.card ≤ b
  crt : π.P.card ≤ b
  checksum : π.T ≤ b
  field : ∀ r : π.R, 0 < (r : ℕ) ∧ (r : ℕ) ≤ b ∧ π.W r ≤ b

private def readBound (b : ℕ) : ℕ := (b + 1) ^ 2

private def residueExponent (b : ℕ) : ℕ := readBound b + 9 * b + 1

private def productExponent (b : ℕ) : ℕ := residueExponent b * b

private def weightedExponent (b : ℕ) : ℕ := 4 * b + productExponent b

private def betaExponent (b : ℕ) : ℕ := b + 1 + weightedExponent b

private def decExponent (b : ℕ) : ℕ := b + betaExponent b + 1

private def pointExponent (b : ℕ) : ℕ := 2 * decExponent b + 8 * b + 4

private theorem natAbs_valMinAbs_le {r : ℕ} [NeZero r] (x : ZMod r) :
    x.valMinAbs.natAbs ≤ r := by
  have hx := x.val_lt
  rw [ZMod.valMinAbs_def_pos]
  split_ifs <;> omega

private theorem natAbs_liftCoeff_le {r κ u : ℕ} (hκ : κ < r) :
    (liftCoeff r κ u).natAbs ≤ r := by
  unfold liftCoeff
  split_ifs <;> omega

private theorem decRead_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (P : π.P) (r : π.R) (u : DecCoins π) :
    coeffMass (decRead pub c P r u) ≤ readBound b := by
  classical
  obtain ⟨hr, hrb, _⟩ := h.field r
  let : NeZero (r : ℕ) := ⟨hr.ne'⟩
  unfold decRead liftedRead
  have hsum : coeffMass (∑ v : Var π, if hv : v.r = (r : ℕ) then
      C (liftCoeff r (kappa pub r (fun i => (checksumWeights π pub.N c P i : ZMod r)) v hv)
        (u P r v)) * X v else 0) ≤ b * b := by
    refine (coeffMass_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _v : Var π, b := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · refine (coeffMass_mul_le _ _).trans ?_
          simp only [coeffMass_C, coeffMass_X, Nat.mul_one]
          have hκ := ZMod.val_lt
            (-(v.a : ZMod r) *
              ((pub.A r)ᵀ *ᵥ (fun i => (checksumWeights π pub.N c P i : ZMod r))) (hv ▸ v.jFin))
          exact (natAbs_liftCoeff_le hκ).trans hrb
        · simp
      _ ≤ b * b := by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, numVars]
          using Nat.mul_le_mul_right b h.vars
  refine (coeffMass_add_le _ _).trans ?_
  rw [coeffMass_C]
  have hh := (natAbs_valMinAbs_le (((fun i => (checksumWeights π pub.N c P i : ZMod r)) : Fin (4 * π.t) → ZMod r) ⬝ᵥ pub.y r)).trans hrb
  unfold readBound
  nlinarith only [hsum, hh]

private theorem residue_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (P : π.P) (r : π.R) (s : ℕ) (u : DecCoins π) :
    coeffMass (residuePoly π r s (decRead pub c P r u)) ≤ 2 ^ residueExponent b := by
  classical
  have hW := (h.field r).2.2
  change coeffMass (multilinearOf fun z =>
    residueValue r s (π.W r) (boolEval z (decRead pub c P r u))) ≤ _
  refine (coeffMass_multilinearOf_le (B := 2 ^ (readBound b + 7 * b + 1)) ?_).trans ?_
  · intro z
    have hr := natAbs_residueValue_le r s (π.W r) (boolEval z (decRead pub c P r u))
    have hz := (natAbs_boolEval_le_coeffMass z _).trans (decRead_mass_le h pub c P r u)
    exact hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hv := h.vars
    change Fintype.card (Var π) ≤ b at hv
    unfold residueExponent
    omega

private theorem product_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2)) (P : π.P) (s : ℕ) (u : DecCoins π)
    (fields : Finset π.R) :
    coeffMass (∏ r ∈ fields, residuePoly π r (s % (r : ℕ)) (decRead pub c P r u)) ≤
      2 ^ productExponent b := by
  refine (coeffMass_prod_le _ _).trans ?_
  calc
    _ ≤ ∏ _r ∈ fields, 2 ^ residueExponent b :=
      Finset.prod_le_prod fun r _ => residue_mass_le h pub c P r _ u
    _ ≤ _ := by
      rw [Finset.prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hf := (Finset.card_le_univ fields).trans (by simpa using h.fields :
        Fintype.card π.R ≤ b)
      exact Nat.mul_le_mul_left _ hf

private theorem weighted_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) [NeZero (pub.N ^ 2)] (hN : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (c : ZMod (pub.N ^ 2)) (P : π.P) (s : ℕ) (u : DecCoins π) (fields : Finset π.R) :
    coeffMass (C (tab π pub.N P s : ℤ) *
      ∏ r ∈ fields, residuePoly π r (s % (r : ℕ)) (decRead pub c P r u)) ≤
      2 ^ weightedExponent b := by
  refine (coeffMass_mul_le _ _).trans ?_
  simp only [coeffMass_C, Int.natAbs_natCast, weightedExponent, pow_add]
  have htab : tab π pub.N P s < pub.N ^ 2 := ZMod.val_lt _
  exact Nat.mul_le_mul (htab.le.trans hN) (product_mass_le h pub c P s u fields)

private theorem beta_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) [NeZero (pub.N ^ 2)] (hN : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (c : ZMod (pub.N ^ 2)) (P : π.P) (u : DecCoins π) :
    coeffMass (betaP pub c P u) ≤ 2 ^ betaExponent b := by
  unfold betaP
  refine (coeffMass_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ Finset.range (π.T + 1), 2 ^ weightedExponent b :=
      Finset.sum_le_sum fun s _ => weighted_mass_le h pub hN c P s u Finset.univ
    _ = (π.T + 1) * 2 ^ weightedExponent b := by simp
    _ ≤ _ := by
      rw [betaExponent, pow_add]
      apply Nat.mul_le_mul_right
      exact (Nat.add_le_add_right h.checksum 1).trans (Nat.lt_pow_self (by decide)).le

private theorem four_mul_le_decExponent (b : ℕ) : 4 * b ≤ b + betaExponent b := by
  unfold betaExponent weightedExponent
  omega

private theorem dec_mass_le {π : TransitionParams} {b : ℕ} (h : SlotParameterBounds π b)
    (pub : TransitionPublic π) [NeZero (pub.N ^ 2)] (hN : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (c : ZMod (pub.N ^ 2)) (u : DecCoins π) :
    coeffMass (decPoly pub c u) ≤ 2 ^ decExponent b := by
  classical
  have hsum : coeffMass (∑ P : π.P, betaP pub c P u) ≤ 2 ^ (b + betaExponent b) := by
    refine (coeffMass_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _P : π.P, 2 ^ betaExponent b :=
        Finset.sum_le_sum fun P _ => beta_mass_le h pub hN c P u
      _ = π.P.card * 2 ^ betaExponent b := by simp
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (h.crt.trans (Nat.lt_pow_self (by decide)).le)
  unfold decPoly
  refine (coeffMass_sub_le _ _).trans ?_
  rw [coeffMass_C, Int.natAbs_natCast]
  have hi := (ZMod.val_lt ((π.Q : ZMod (pub.N ^ 2))⁻¹)).le.trans hN
  have hconst := hi.trans (Nat.pow_le_pow_right (by decide) (four_mul_le_decExponent b))
  change _ ≤ 2 ^ (b + betaExponent b + 1)
  rw [pow_succ (2 : ℕ) (b + betaExponent b), Nat.mul_two]
  exact Nat.add_le_add hsum hconst

private theorem bitLength_le_of_natAbs_le_pow {z : ℤ} {e : ℕ} (h : z.natAbs ≤ 2 ^ e) :
    (encIntBin z).length ≤ e + 2 := by
  rw [length_encIntBin]
  have hs : z.natAbs.size ≤ e + 1 := Nat.size_le.mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self e)))
  omega

private noncomputable def pointNumerator {π : TransitionParams} (pub : TransitionPublic π)
    (coins : SlotCoins π) (gate : SlotGate) (z : Var π → Bool) : ℤ :=
  let value := fun i (c : ℕ) => boolEval z (decPoly pub (c : ZMod (pub.N ^ 2)) (coins i))
  match gate with
  | .nand c₁ c₂ => (pub.N : ℤ) ^ 4 - 4 * (value 0 c₁ * value 1 c₂)
  | .id c => 2 * (pub.N : ℤ) ^ 2 * value 0 c
  | .const bit => if bit then (pub.N : ℤ) ^ 4 else 0

private theorem slotCoeff_pointNumerator {π : TransitionParams} (pub : TransitionPublic π)
    (hN : pub.N ≠ 0) (coins : SlotCoins π) (gate : SlotGate) {I : Finset (Var π)}
    (hI : I ∈ dictionary π) :
    slotCoeff pub gate coins I =
      ((mobiusCoeff (pointNumerator pub coins gate) I : ℤ) : ℚ) / (2 * (pub.N : ℚ) ^ 4) := by
  classical
  have hq : (pub.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have he (z : Var π → Bool) : slotPsi pub coins gate z =
      (pointNumerator pub coins gate z : ℚ) / (2 * (pub.N : ℚ) ^ 4) := by
    cases gate with
    | nand c₁ c₂ =>
      simp only [pointNumerator, slotPsi, decValue]
      push_cast
      field_simp
      ring
    | id c =>
      simp only [pointNumerator, slotPsi, decValue]
      push_cast
      field_simp
    | const bit =>
      cases bit
      · simp [pointNumerator, slotPsi]
      · simp only [pointNumerator, slotPsi, ite_true]
        push_cast
        field_simp [hq]
  simp only [slotCoeff, ite_eq_left hI, mobiusCoeff, he]
  push_cast
  simp only [← mul_div_assoc, Finset.sum_div]

private theorem pointNumerator_bound {π : TransitionParams} {b : ℕ}
    (h : SlotParameterBounds π b) (pub : TransitionPublic π) [NeZero (pub.N ^ 2)]
    (hN : pub.N ^ 2 ≤ 2 ^ (4 * b))
    (coins : SlotCoins π) (gate : SlotGate) (z : Var π → Bool) :
    (pointNumerator pub coins gate z).natAbs ≤ 2 ^ pointExponent b := by
  have hz (i : Fin 2) (c : ℕ) :
      (boolEval z (decPoly pub (c : ZMod (pub.N ^ 2)) (coins i))).natAbs ≤ 2 ^ decExponent b :=
    (natAbs_boolEval_le_coeffMass z _).trans (dec_mass_le h pub hN _ _)
  have hN4 : pub.N ^ 4 ≤ 2 ^ (8 * b) := by
    rw [show 4 = 2 * 2 by decide, pow_mul, show 8 * b = 4 * b * 2 by omega, pow_mul]
    exact Nat.pow_le_pow_left hN _
  cases gate with
  | nand c₁ c₂ =>
    change (Int.natAbs ((pub.N : ℤ) ^ 4 - _)) ≤ _
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    change pub.N ^ 4 + 4 * _ ≤ _
    have hterm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (hz 0 c₁) (hz 1 c₂))
    have hterm' : 4 * (2 ^ decExponent b * 2 ^ decExponent b) ≤
        2 ^ (2 * decExponent b + 8 * b + 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    unfold pointExponent
    rw [show 2 * decExponent b + 8 * b + 4 = (2 * decExponent b + 8 * b + 3) + 1 by omega,
      pow_succ (2 : ℕ) (2 * decExponent b + 8 * b + 3), Nat.mul_two]
    exact Nat.add_le_add (hN4.trans (Nat.pow_le_pow_right (by decide) (by omega))) (hterm.trans hterm')
  | id c =>
    unfold pointNumerator
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hterm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (hz 0 c)
    apply hterm.trans
    rw [show (2 : ℕ) * 2 ^ (4 * b) = 2 ^ (4 * b + 1) by rw [pow_succ, mul_comm], ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold pointExponent; omega)
  | const bit =>
    have hh : pub.N ^ 4 ≤ 2 ^ pointExponent b := hN4.trans (Nat.pow_le_pow_right (by decide) (by unfold pointExponent; omega))
    cases bit <;> simp [pointNumerator, hh]

open Classical in
private def SlotBounds (π : TransitionParams) (key : TransitionKey π)
    (gate : SlotGate) (coins : SlotCoins π) (I : Finset (Var π)) (budget : ℕ) : Prop :=
  let exponent : Var π →₀ ℕ := ∑ x ∈ I, Finsupp.single x 1
  let small := fun z : ℤ => (encIntBin z).length ≤ budget
  let decBounds := fun (c : ℕ) (u : DecCoins π) =>
    let input := (c : ZMod (key.pub.N ^ 2))
    let Y := fun (P : π.P) (r : π.R) => decRead key.pub input P r u
    small ((decPoly key.pub input u).coeff exponent) ∧
    (∀ P r, small ((Y P r).coeff exponent) ∧
      ∀ s < (r : ℕ), small ((residuePoly π r s (Y P r)).coeff exponent)) ∧
    (∀ P, small ((betaP key.pub input P u).coeff exponent) ∧
      ∀ s ≤ π.T, ∀ fields : Finset π.R,
        let prod := ∏ r ∈ fields, residuePoly π r (s % (r : ℕ)) (Y P r)
        small (prod.coeff exponent) ∧
          small ((C (tab π key.pub.N P s : ℤ) * prod).coeff exponent))
  (match gate with
  | .nand c₁ c₂ =>
    decBounds c₁ (coins 0) ∧ decBounds c₂ (coins 1) ∧
      small (mobiusCoeff (fun z =>
        boolEval z (decPoly key.pub (c₁ : ZMod (key.pub.N ^ 2)) (coins 0)) *
          boolEval z (decPoly key.pub (c₂ : ZMod (key.pub.N ^ 2)) (coins 1))) I)
  | .id c => decBounds c (coins 0)
  | .const _ => True) ∧
  ∃ numerator : ℤ, small numerator ∧
    slotCoeff key.pub gate coins I = (numerator : ℚ) / (2 * (key.pub.N : ℚ) ^ 4)

set_option maxHeartbeats 600000 in
private theorem slotBounds (π : TransitionParams) (b : ℕ) (hBound : SlotParameterBounds π b)
    (ht : 1 ≤ π.t) (ht' : π.t ≤ b) (key : TransitionKey π) (hvalid : key.Valid)
    (gate : SlotGate) (coins : SlotCoins π) (I : Finset (Var π)) (hI : I ∈ dictionary π) :
    SlotBounds π key gate coins I (b + pointExponent b + 2) := by
  have hbpos := ht.trans ht'
  have hres : residueExponent b ≤ productExponent b := by
    simpa only [productExponent, Nat.mul_one] using Nat.mul_le_mul_left (residueExponent b) hbpos
  have hread : readBound b ≤ residueExponent b := by unfold residueExponent; omega
  have hbudgets : productExponent b ≤ b + pointExponent b ∧ weightedExponent b ≤ b + pointExponent b ∧
      betaExponent b ≤ b + pointExponent b ∧ decExponent b ≤ b + pointExponent b := by
    unfold pointExponent decExponent betaExponent weightedExponent
    omega
  let pub := key.pub
  have hNpos := Lib.Lanes.modulus_pos hvalid.modulus
  let : NeZero (pub.N ^ 2) := ⟨pow_ne_zero _ hNpos.ne'⟩
  have hN : pub.N ^ 2 ≤ 2 ^ (4 * b) :=
    (Lib.Decoder.modulus_sq_lt_two_pow ht hvalid.modulus).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 ht'))
  let exponent : Var π →₀ ℕ := ∑ x ∈ I, Finsupp.single x 1
  let small := fun z : ℤ => (encIntBin z).length ≤ b + pointExponent b + 2
  have hIcard : I.card ≤ b :=
    (Finset.card_le_univ I).trans hBound.vars
  have certify {z : ℤ} {e : ℕ} (hz : z.natAbs ≤ 2 ^ e) (he : e ≤ b + pointExponent b) :
      small z := (bitLength_le_of_natAbs_le_pow hz).trans (Nat.add_le_add_right he 2)
  have certifyCoeff {F : MvPolynomial (Var π) ℤ} {e : ℕ}
      (hF : coeffMass F ≤ 2 ^ e) (he : e ≤ b + pointExponent b) : small (F.coeff exponent) :=
    certify ((natAbs_coeff_le_coeffMass exponent).trans hF) he
  have hdec (c : ℕ) (u : DecCoins π) :
      let input := (c : ZMod (pub.N ^ 2))
      let Y := fun (P : π.P) (r : π.R) => decRead pub input P r u
      small ((decPoly pub input u).coeff exponent) ∧
      (∀ P r, small ((Y P r).coeff exponent) ∧
        ∀ s < (r : ℕ), small ((residuePoly π r s (Y P r)).coeff exponent)) ∧
      (∀ P, small ((betaP pub input P u).coeff exponent) ∧
        ∀ s ≤ π.T, ∀ fields : Finset π.R,
          let prod := ∏ r ∈ fields, residuePoly π r (s % (r : ℕ)) (Y P r)
          small (prod.coeff exponent) ∧
            small ((C (tab π pub.N P s : ℤ) * prod).coeff exponent)) := by
    refine ⟨certifyCoeff (dec_mass_le hBound pub hN _ _) hbudgets.2.2.2, ?_, ?_⟩
    · intro P r
      refine ⟨certifyCoeff ?_ (hread.trans (hres.trans hbudgets.1)), ?_⟩
      · exact (decRead_mass_le hBound pub _ P r u).trans (Nat.lt_pow_self (by decide)).le
      · intro s _
        exact certifyCoeff (residue_mass_le hBound pub _ P r s u) (hres.trans hbudgets.1)
    · intro P
      refine ⟨certifyCoeff (beta_mass_le hBound pub hN _ P u) hbudgets.2.2.1, ?_⟩
      intro s _ fields
      exact ⟨certifyCoeff (product_mass_le hBound pub _ P s u fields) hbudgets.1,
        certifyCoeff (weighted_mass_le hBound pub hN _ P s u fields) hbudgets.2.1⟩
  refine ⟨?_, ⟨mobiusCoeff (pointNumerator pub coins gate) I, ?_,
    slotCoeff_pointNumerator pub hNpos.ne' coins gate hI⟩⟩
  · cases gate with
    | nand c₁ c₂ =>
      refine ⟨hdec c₁ (coins 0), hdec c₂ (coins 1), ?_⟩
      let F : (Var π → Bool) → ℤ := fun z =>
        boolEval z (decPoly pub (c₁ : ZMod (pub.N ^ 2)) (coins 0)) *
          boolEval z (decPoly pub (c₂ : ZMod (pub.N ^ 2)) (coins 1))
      change small (mobiusCoeff F I)
      apply certify (e := b + pointExponent b) _ le_rfl
      have hpoint z : (F z).natAbs ≤ 2 ^ pointExponent b := by
        have hv c u := (natAbs_boolEval_le_coeffMass z _).trans (dec_mass_le hBound pub hN c u)
        simp only [F, Int.natAbs_mul]
        refine (Nat.mul_le_mul (hv _ _) (hv _ _)).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold pointExponent; omega)
      exact (natAbs_mobiusCoeff_le I (fun J _ => hpoint (indicatorPoint J))).trans
        (by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hIcard))
    | id c => exact hdec c (coins 0)
    | const _ => trivial
  · apply certify (e := b + pointExponent b) _ le_rfl
    exact (natAbs_mobiusCoeff_le I (fun J _ =>
      pointNumerator_bound hBound pub hN coins gate (indicatorPoint J))).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hIcard))

-- The constructor-name linter unfolds the concrete parameter search when inspecting the
-- dependent local variables. The arithmetic above and the final theorem use ordinary elaboration.
set_option linter.constructorNameAsVariable false in
theorem lem_slot_bits : Statements.lem_slot_bits := by
  intro εD δ εL α θ δ' htemplate
  obtain ⟨q, hparams, _⟩ := lem_param_cost εD δ εL α θ δ' htemplate
  let r := (q + 1) ^ 2 + Polynomial.C 9 * q + 1
  let beta := q + 1 + (Polynomial.C 4 * q + r * q)
  let dec := q + beta + 1
  let p := q + (Polynomial.C 2 * dec + Polynomial.C 8 * q + Polynomial.C 4) + Polynomial.C 2
  refine ⟨p, ?_⟩
  intro lam ht π
  let P := params α θ δ' lam
  let b := q.eval (logLam lam)
  have hs : p.eval (logLam lam) = b + pointExponent b + 2 := by
    simp only [p, beta, dec, r, b, pointExponent, decExponent, betaExponent, weightedExponent,
      productExponent, residueExponent, readBound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C]
  obtain ⟨hg, hf, _⟩ := hparams lam
  change (∀ x ∈ [P.t, P.Kstar, P.T, P.y, P.y', P.Rlist.length, P.nstar, numVars π,
    P.Gamma, P.H, B0 π, P.nu], x ≤ b) at hg
  change (∀ r ∈ P.Rlist, ∀ x ∈ [r, P.n r, P.d r, P.w r, P.W r], x ≤ b) at hf
  have hAdm := ((lem_admissible α θ δ' lam).2 ht).1
  have hK := ((lem_admissible α θ δ' lam).2 ht).2.1
  have hBound : SlotParameterBounds π b := by
    refine ⟨hg (numVars π) (by simp), ?_, ?_, hg P.T (by simp), ?_⟩
    · exact (List.toFinset_card_le P.Rlist).trans (hg P.Rlist.length (by simp))
    · exact (Finset.card_le_card (t := Finset.range P.Kstar) fun x hx =>
        Finset.mem_range.mpr (hK x hx)).trans (by rw [Finset.card_range]; exact hg P.Kstar (by simp))
    · intro r
      have hr : (r : ℕ) ∈ P.Rlist := List.mem_toFinset.mp r.2
      exact ⟨(hAdm.oddPrime_R r r.2).1.pos, hf r hr r (by simp), hf r hr (P.W r) (by simp)⟩
  have hπt : π.t = P.t := rfl
  have ht' : π.t ≤ b := hπt.symm ▸ hg P.t (by simp)
  have htpos : 1 ≤ π.t := (by decide : 1 ≤ 64).trans ht.t_ge
  intro key hkey gate coins _ I hI
  have h : SlotBounds π key gate coins I (b + pointExponent b + 2) := by
    with_reducible exact slotBounds π b hBound htpos ht' key hkey gate coins I hI
  have h' := Eq.mp (congrArg (SlotBounds π key gate coins I) hs.symm) h
  unfold SlotBounds at h'
  cases gate <;> dsimp only at h' ⊢ <;> with_reducible exact h'

end LevelledHE

end
