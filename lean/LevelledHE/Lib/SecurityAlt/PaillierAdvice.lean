module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineAdvice
public import LevelledHE.Lib.SecurityAlt.PaillierTransitionPlanBounds
import LevelledHE.Lib.Security.PaillierFinish
import LevelledHE.Lib.Security.PaillierStepTest
import LevelledHE.Lib.Efficiency.FieldBounds
import LevelledHE.Sanity.Params
import LevelledHE.Lib.Secure.DrawCount
import Mathlib.Algebra.Order.BigOperators.Group.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! The advice for the capped Paillier simulator has polynomial encoded length. -/

/-! Adapted from the first version’s `Lib/Secure/PaillierAdvice.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open LevelledHE.Lib.Security
open Cslib Turing.MultiTapeTM Filter
open Efficiency
open LevelledHE.Lib.Secure (chainDrawBudget)

private theorem length_encPaillierPlaceCode_le {P : SchemeParams} {L : ℕ}
    {s : PaillierSlot} (hs : s.Valid P L) :
    (encPaillierPlaceCode (paillierPlaceCode (paillierModulusPlace P s))).length ≤
      3 * chainDrawBudget P L + 7 := by
  let B := chainDrawBudget P L
  let p := paillierPlaceCode (paillierModulusPlace P s)
  have hcoord := paillierSlot_coordinates_le_chainDrawBudget hs
  have hp : p.2.1 ≤ B + 1 ∧ p.2.2 ≤ B + 1 := by
    cases s with
    | challenge => simp [p, paillierModulusPlace, paillierPlaceCode]
    | keyBit i j =>
      obtain ⟨hi, _⟩ := hcoord
      simp only [p, paillierModulusPlace, transitionModulusPlace]
      split <;> simp only [paillierPlaceCode] <;> unfold B <;> omega
    | monomial i h j =>
      obtain ⟨hi, hh, _⟩ := hcoord
      simp only [p, paillierModulusPlace, transitionModulusPlace]
      split <;> simp only [paillierPlaceCode] <;> unfold B <;> omega
  have hsize (i : ℕ) : (encNat i).length ≤ i :=
    (length_encNat_eq_size i).trans_le (Nat.size_le_self i)
  change (encPaillierPlaceCode p).length ≤ 3 * B + 7
  simp only [encPaillierPlaceCode, length_encProd, encBool_apply, List.length_singleton]
  have hi := (hsize _).trans hp.1
  have hh := (hsize _).trans hp.2
  omega

private theorem length_encPaillierCipherMode (m : PaillierCipherMode) :
    (encPaillierCipherMode m).length = 4 := by
  simp only [encPaillierCipherMode, length_encProd, encBool_apply, List.length_singleton]

private theorem length_encPaillierKeyModes_le (P : SchemeParams) (v L : ℕ) (b : Bool)
    (s : PaillierSlot) :
    (encList (encList encPaillierCipherMode) (paillierMachineShape P v L b s).keyModes).length ≤
      L * (2 * ((4 * P.t) * 9) + 1) := by
  change (encList (encList encPaillierCipherMode) ((List.range L).map fun i =>
    (List.range (4 * P.t)).map fun j => paillierCipherMode P s (.keyBit i j))).length ≤ _
  apply length_encList_le_mul
  · simp only [List.length_map, List.length_range, le_refl]
  · intro row hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    change (encList encPaillierCipherMode _).length ≤ (4 * P.t) * (2 * 4 + 1)
    apply length_encList_le_mul
    · simp only [List.length_map, List.length_range, le_refl]
    · intro m _
      exact (length_encPaillierCipherMode m).le

private theorem length_encPaillierMachinePlans_le (P : SchemeParams) (L : ℕ) (s : PaillierSlot)
    {B : ℕ} (hB : ∀ i h,
      (encPaillierTransitionPlan (paillierTransitionPlan P i h s)).length ≤ B) :
    (encPaillierMachinePlans ((List.range L).map fun i =>
      (List.range P.Gamma).map fun h => paillierTransitionPlan P i h s)).length ≤
      L * (2 * (P.Gamma * (2 * B + 1)) + 1) := by
  apply length_encList_le_mul
  · simp only [List.length_map, List.length_range, le_refl]
  · intro row hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    apply length_encList_le_mul
    · simp only [List.length_map, List.length_range, le_refl]
    · intro plan hplan
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp hplan
      exact hB i h

private theorem length_encPaillierMachineShape_le (shape : PaillierMachineShape) {B K : ℕ}
    (hplace : (encPaillierPlaceCode shape.place).length ≤ 3 * B + 7)
    (hkeys : (encList (encList encPaillierCipherMode) shape.keyModes).length ≤ K) :
    (encPaillierMachineShape shape).length ≤
      2 * (shape.t + shape.v + shape.layers + shape.gamma +
        (encNat shape.Q).length + 3 * B) + K + 33 := by
  simp only [encPaillierMachineShape_apply, encPaillierMachineShapeFields, length_encProd,
    encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton]
  simp only [encPaillierPlaceCode, length_encProd, encBool_apply, List.length_singleton] at hplace
  omega

private theorem polynomiallyBounded_crtProductEncoding (S : LevelledSetup) :
    PolynomiallyBounded (fun n => (encNat (S.tp n).Q).length) := by
  have hy := polynomiallyBounded_y S
  let bound (n : ℕ) := (S.prm n).y * (2 * (S.prm n).y) + 1
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  apply hbound.mono_of_le
  intro n
  let P := S.prm n
  have hlist := Sanity.Params.Plist_eq S.alpha S.theta S.delta' n
  change P.Plist = takeUntilProductExceeds
    (TransitionParams.crtProductBound P.t P.Kstar) ((List.range' P.y P.y).filter Nat.Prime) at hlist
  have hpref : P.Plist <+: (List.range' P.y P.y).filter Nat.Prime := by
    rw [hlist]
    exact Sanity.Params.takeUntilProductExceeds_prefix _ _
  have hlen : P.Plist.length ≤ P.y :=
    hpref.length_le.trans ((List.length_filter_le _ _).trans (by simp))
  have hq (q : ℕ) (hq : q ∈ P.Plist) : q ≤ 2 * P.y := by
    have hrange := List.mem_range'.mp (List.mem_of_mem_filter (hpref.subset hq))
    omega
  have hprod := List.prod_le_pow_length P.Plist (2 * P.y) hq
  have hQ : (S.tp n).Q = P.Plist.prod := by
    have hnodup : P.Plist.Nodup :=
      (Sanity.Params.lists_sorted S.alpha S.theta S.delta' n).1.imp ne_of_lt
    change ∏ q ∈ P.Plist.toFinset, q = P.Plist.prod
    rw [List.prod_toFinset _ hnodup, List.map_id']
  change (encNat (S.tp n).Q).length ≤ bound n
  rw [length_encNat_eq_size, hQ]
  refine (Nat.size_le_size hprod).trans ((Nat.size_pow_le _ _).trans ?_)
  change P.Plist.length * (2 * P.y).size + 1 ≤ P.y * (2 * P.y) + 1
  exact Nat.add_le_add_right (Nat.mul_le_mul hlen (Nat.size_le_self _)) 1

private theorem polynomiallyBounded_gamma (S : LevelledSetup) :
    PolynomiallyBounded (fun n => (S.prm n).Gamma) := by
  have ht := polynomiallyBounded_t S
  let bound (n : ℕ) := 9 * (64 * ((S.prm n).t + 1)) ^ 3 + 1
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  apply hbound.mono_of_le
  intro n
  have hΓ := Sanity.Params.Gamma_eq S.alpha S.theta S.delta' n
  change (S.prm n).Gamma = 9 * Nat.clog 2 (64 * ((S.prm n).t + 1)) ^ 3 + 1 at hΓ
  change (S.prm n).Gamma ≤ bound n
  rw [hΓ]
  dsimp only [bound]
  gcongr
  exact clog_two_le_self _

/-- The canonical advice at a nonuniformly selected valid ciphertext slot is polynomial in the
security parameter. The transition plans need only satisfy their size bound eventually. -/
theorem polynomiallyBounded_paillierMachineAdvice_length
    (hSamplers : Statements.lem_samplers) (hAdmissible : Statements.lem_admissible)
    (hAsymptotics : Statements.lem_param_asymptotics) (S : LevelledSetup)
    {εD δ εL : ℝ} (ht : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool) (s : ℕ → PaillierSlot)
    (hs : ∀ n, (s n).Valid (S.prm n) (L n)) :
    PolynomiallyBounded (fun n =>
      (encPaillierMachineAdvice (paillierMachineAdvice (S.prm n) (logLam n) (L n) b (s n))).length) := by
  obtain ⟨B, hB, hPlan⟩ :=
    exists_polynomiallyBounded_paillierTransitionPlan_length hSamplers hAdmissible hAsymptotics S ht
  have hTests := tests_eventually hAsymptotics S ht
  let qSize n := (encNat (S.tp n).Q).length
  have hQPoly := polynomiallyBounded_crtProductEncoding S
  have htSize := polynomiallyBounded_t S
  have hvSize := polynomiallyBounded_logLam
  have hGamma := polynomiallyBounded_gamma S
  let budget n := chainDrawBudget (S.prm n) (L n)
  have hBudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded hAdmissible hAsymptotics S ht L hL
  let keyModesSize n := L n * (2 * ((4 * (S.prm n).t) * 9) + 1)
  let plansSize n := L n * (2 * ((S.prm n).Gamma * (2 * B n + 1)) + 1)
  let bound n := 4 * ((S.prm n).t + logLam n + L n + (S.prm n).Gamma + qSize n) +
    18 * budget n + 2 * keyModesSize n + 2 * plansSize n + 73
  have hBound : PolynomiallyBounded bound := by
    dsimp only [bound, keyModesSize, plansSize]
    fun_prop
  apply hBound.mono
  filter_upwards [hTests, hPlan] with n hn hplan
  let P := S.prm n
  let v := logLam n
  let shape := paillierMachineShape P v (L n) b (s n)
  have hplace := length_encPaillierPlaceCode_le (hs n)
  have hkeys := length_encPaillierKeyModes_le P v (L n) b (s n)
  have hplans := length_encPaillierMachinePlans_le P (L n) (s n) (fun i h => hplan hn i h (s n))
  have hslot : (encPaillierSlot (s n)).length ≤ 6 * budget n + 5 := by
    have h : (encPaillierTestAdvice (0, s n, [])).length ≤
        2 * 0 + 12 * budget n + ([] : List Bool).length + 12 := by
      apply length_encPaillierTestAdvice_le
      have hValid := hs n
      cases he : s n <;> rw [he] at hValid <;>
        exact paillierSlot_coordinates_le_chainDrawBudget hValid
    simp only [length_encPaillierTestAdvice, Nat.mul_zero, Nat.zero_add, List.length_nil,
      Nat.add_zero] at h
    change (encPaillierTestSlot (s n)).length ≤ _
    omega
  have hshape : (encPaillierMachineShape shape).length ≤
      2 * (P.t + v + L n + P.Gamma + qSize n + 3 * budget n) + keyModesSize n + 33 := by
    have hp : (encPaillierPlaceCode shape.place).length ≤ 3 * budget n + 7 := hplace
    have hk : (encList (encList encPaillierCipherMode) shape.keyModes).length ≤
        keyModesSize n := hkeys
    simpa only [shape, paillierMachineShape, qSize, LevelledSetup.tp, P, v] using
      length_encPaillierMachineShape_le shape hp hk
  simp only [paillierMachineAdvice, encPaillierMachineAdvice, length_encProd]
  change 2 * (encPaillierMachineShape shape).length + 1 +
    (2 * (encPaillierMachinePlans ((List.range (L n)).map fun i =>
      (List.range P.Gamma).map fun h => paillierTransitionPlan P i h (s n))).length + 1 +
      (encPaillierSlot (s n)).length) ≤ _
  change _ ≤ 4 * (P.t + v + L n + P.Gamma + qSize n) +
    18 * budget n + 2 * keyModesSize n + 2 * plansSize n + 73
  have hplans' : (encPaillierMachinePlans ((List.range (L n)).map fun i =>
      (List.range P.Gamma).map fun h => paillierTransitionPlan P i h (s n))).length ≤
        plansSize n := hplans
  omega

end LevelledHE.Lib.SecurityAlt

end
