module

public import LevelledHE.Lib.ReadMachineAlt.Prepare
public import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.Efficiency.PrimeEndpoint
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Params
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-! The input encoding and initial unary budget of a supported read are polynomial in the
security parameter. Adapted from the first version’s `Lib/EfficiencyAlt/ReadMachineBounds.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Efficiency

/-- A budget for the affine width, the dictionary enumeration, and the modulus. -/
noncomputable def readBudget (S : LevelledSetup) (a : ReadArgs) : ℕ :=
  tableReadBudget (S.paramTable a.1) a.2.2.1

private theorem length_encNat_le_val (x : ℕ) : (encNat x).length ≤ x := by
  rw [length_encNat_eq_size]
  exact Nat.size_le_self x

private theorem read_length_add_budget_le
    (n : ℕ) (key : TransitionData) (r : ℕ) (omega coins : List ℕ)
    {budget K RInputs WInputs CInputs B : ℕ}
    (hkey : (encTransitionData key).length ≤ K) (hr : (encNat r).length ≤ RInputs)
    (hword : (encList encNat omega).length ≤ WInputs)
    (hcoins : (encList encNat coins).length ≤ CInputs) (hbudget : budget ≤ B) :
    (encReadInput (n, key, r, omega, coins)).length + budget ≤ 2 * K +
      ((2 * n + 1) + 1 + (2 * RInputs + 1) + (2 * WInputs + 1) + CInputs + B) := by
  simp only [encReadInput, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- One polynomial bounds both the explicit read input, including all given lift coins, and
the unary budget on every supported read. -/
theorem exists_polynomial_readBudget_le (ha : Statements.lem_admissible) (S : LevelledSetup)
    (hθ : 0 ≤ S.theta) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.ReadSupported (),
      (encReadInput a).length + readBudget S a ≤ p.eval a.1 := by
  obtain ⟨pData, hData⟩ := exists_polynomial_encTransitionData_wellFormed_length_le ha S
  let T := fun n => 4 * (S.prm n).t
  let R := fun n => 2 * (S.prm n).y'
  let D := fun n => 4 * ((S.prm n).nstar + (S.prm n).Rlist.length) + 1
  let B := fun n => T n + D n + 2 * (n + 2) + R n
  let E := fun n =>
    (2 * n + 1) + 1 + (2 * R n + 1) +
      (2 * (T n * (2 * R n + 1)) + 1) + D n * R n * (2 * R n + 1) + B n
  have htPoly : PolynomiallyBounded T := (PolynomiallyBounded.const 4).mul
    (polynomiallyBounded_t S)
  have hrPoly : PolynomiallyBounded R := (PolynomiallyBounded.const 2).mul
    (polynomiallyBounded_y' S hθ)
  have hdPoly : PolynomiallyBounded D := ((PolynomiallyBounded.const 4).mul
    ((polynomiallyBounded_nstar S).add (polynomiallyBounded_Rlist_length S))).add
    (PolynomiallyBounded.const 1)
  have hE : PolynomiallyBounded E := by
    dsimp only [E, B]
    fun_prop
  obtain ⟨c, e, hEnvelope⟩ := polynomiallyBounded_iff_le.mp hE
  let pEnvelope := Polynomial.C c * (Polynomial.X + 1) ^ e
  have hEnvelope' (n : ℕ) : E n ≤ pEnvelope.eval n := by
    simpa only [pEnvelope, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hEnvelope n
  refine ⟨Polynomial.C 2 * pData + pEnvelope, ?_⟩
  rintro ⟨n, data, r, w, coins⟩ h
  obtain ⟨htest, hform, hr, hwidth, hw, hcoins⟩ := h
  have hR : r ≤ R n :=
    (Sanity.Params.Rlist_lt_two_y' S.alpha S.theta S.delta' n r (List.mem_toFinset.mp hr)).le
  have hD : (S.tp n).d r ≤ D n := d_le (S.prm n) r
  have hC : coins.length ≤ D n * R n := by
    rw [hcoins.length_eq, length_varTriplesOf]
    exact Nat.mul_le_mul hD (by omega)
  have hcoinValue (x : ℕ) (hx : x ∈ coins) : x < r := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < (varTriplesOf (S.tp n) r).length := by rwa [← hcoins.length_eq]
    exact Sanity.Chain.forall₂_getElem hcoins i hi hi'
  have hWord : (encList encNat w).length ≤ T n * (2 * R n + 1) := by
    have hsize : (encList encNat w).length ≤ w.length * (2 * R n + 1) :=
      length_encList_le encNat w fun x hx => (length_encNat_le_val x).trans ((hw x hx).le.trans hR)
    rw [hwidth] at hsize
    exact hsize
  have hCoinWord : (encList encNat coins).length ≤ D n * R n * (2 * R n + 1) :=
    (length_encList_le encNat coins fun x hx =>
      (length_encNat_le_val x).trans ((hcoinValue x hx).le.trans hR)).trans
      (Nat.mul_le_mul_right _ hC)
  have hSizeData := hData n data htest hform
  have hac := (ha S.alpha S.theta S.delta' n).2 htest
  have hJ : numMonomials (S.tp n) ≤ 2 * (n + 2) := hac.2.2.1.trans hac.2.2.2.le
  have hBudget : readBudget S (n, data, r, w, coins) ≤ B n := by
    simp only [readBudget, tableReadBudget, LevelledSetup.paramTable]
    exact Nat.add_le_add (Nat.add_le_add_left hJ _) hR
  have hrSize := (length_encNat_le_val r).trans hR
  have htotal : (encReadInput (n, data, r, w, coins)).length + readBudget S (n, data, r, w, coins) ≤
      2 * pData.eval n + E n :=
    read_length_add_budget_le n data r w coins hSizeData hrSize hWord hCoinWord hBudget
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact htotal.trans (Nat.add_le_add_left (hEnvelope' n) _)

end LevelledHE.Lib.ReadMachineAlt

end
