module

public import LevelledHE.Lib.GInfraAlt.GatePredicateWords
public import LevelledHE.Statements.lem_g_gate
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import LevelledHE.Lib.GRead.PrimeGrid
import LevelledHE.Lib.GLevelled.WordLength
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Scheduling the deterministic gate coefficient machine -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead GSetupAlt Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Clamp the bit length to the available lane data before expanding it in unary. -/
def gateInputBitLength (x : GateInput) : ℕ := min x.2.2.1.length x.1

theorem polyTime_gateInputBitLength :
    ComputableInPolyTime gateInputBitLength encGateInput encUnary :=
  binary_min_unary'
    (length_bits.comp (snd encNat (encProd encBits (encProd encBits encBits))).snd'.fst')
    (fst encNat (encProd encBits (encProd encBits encBits)))

theorem gateInputBitLength_eq (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) : gateInputBitLength (gateInput p F left right) = p.b := by
  have hQ : 1 < p.Q := by have h := grid_Q_ge p; omega
  have hw : 1 ≤ Nat.clog 2 p.Q := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    have h := Nat.le_pow_clog (by decide : 1 < 2) p.Q
    rw [he, pow_zero] at h
    omega)
  have hmul : p.b ≤ p.b * Nat.clog 2 p.Q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.b hw
  have hb : p.b ≤ laneWidth p := hmul.trans (by
    unfold laneWidth
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hc : 1 ≤ p.c := by change 1 ≤ 201; decide
  apply min_eq_right
  change p.b ≤ (bundleWord (List.ofFn left)).length
  rw [GLevelled.bundleWord_length, List.length_ofFn]
  exact hb.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (laneWidth p) hc)

/-- The numerical parameters that charge the gate algorithm. -/
def gateClock (p : Grid) : ℕ :=
  2 ^ p.W + p.J + p.b + p.lastPrime + p.U + p.kappa (p.c * p.U)

private theorem gateClock_ge_b (p : Grid) : p.b ≤ gateClock p := by
  let a := 2 ^ p.W + p.J + p.b
  calc
    p.b ≤ a := Nat.le_add_left _ _
    _ ≤ a + p.lastPrime := Nat.le_add_right _ _
    _ ≤ a + p.lastPrime + p.U := Nat.le_add_right _ _
    _ ≤ gateClock p := Nat.le_add_right _ _

private theorem gateClock_ge_J (p : Grid) : p.J ≤ gateClock p := by
  calc
    p.J ≤ (2 ^ p.W + p.J) := Nat.le_add_left _ _
    _ ≤ (2 ^ p.W + p.J + p.b) := Nat.le_add_right _ _
    _ ≤ (2 ^ p.W + p.J + p.b + p.lastPrime) := Nat.le_add_right _ _
    _ ≤ (2 ^ p.W + p.J + p.b + p.lastPrime + p.U) := Nat.le_add_right _ _
    _ ≤ gateClock p := Nat.le_add_right _ _

theorem polyTime_gridW_unary :
    ComputableInPolyTime (fun b => (Grid.mk b).W) encUnary encUnary :=
  unary_mul' (unary_mul' (const (2 * 201)) gridR_unary) gridUBits_unary

theorem polyTime_gridTwoPowW :
    ComputableInPolyTime (fun b => 2 ^ (Grid.mk b).W) encUnary encNat :=
  binary_two_pow.comp polyTime_gridW_unary

private theorem polyTime_gridFinalKappa :
    ComputableInPolyTime (fun b => (Grid.mk b).kappa ((Grid.mk b).c * (Grid.mk b).U))
      encUnary encNat := by
  refine (gridKappa_binary.comp (id'.prod (unary_sub' gridBudget_unary (const 1)))).of_enc_eq ?_
  intro b
  have h : 0 < (Grid.mk b).c * (Grid.mk b).U := Nat.mul_pos (by change 0 < 201; decide)
    (Grid.mk b).U_pos
  change encNat ((Grid.mk b).kappa ((Grid.mk b).c * (Grid.mk b).U)) =
    encNat ((Grid.mk b).kappa (((Grid.mk b).c * (Grid.mk b).U) - 1 + 1))
  rw [Nat.sub_add_cancel h]

theorem polyTime_gridGateClock :
    ComputableInPolyTime (fun b => gateClock ⟨b⟩) encUnary encNat :=
  binary_add' (binary_add' (binary_add' (binary_add'
    (binary_add' polyTime_gridTwoPowW gridJ_binary) unary_to_binary) gridLastPrime_binary)
    gridU_binary) polyTime_gridFinalKappa

/-- Produce the precision schedule within the available unary loop budget. -/
def cappedGateKappas (p : Grid) (budget : ℕ) : List ℕ :=
  (List.range (p.c * p.U)).map fun i => min budget (p.kappa (i + 1))

theorem polyTime_cappedGateKappas :
    ComputableInPolyTime (fun a : ℕ × ℕ => cappedGateKappas ⟨a.1⟩ a.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  let ea := encProd encUnary encUnary
  have hl := fst ea encUnary
  have hr := snd ea encUnary
  have hstep := binary_min_unary' hl.snd' (gridKappa_binary.comp (hl.fst'.prod hr))
  exact mapWithInput (f := fun a i => min a.2 ((Grid.mk a.1).kappa (i + 1)))
    (range.comp (gridBudget_unary.comp (fst encUnary encUnary))) hstep

theorem cappedGateKappas_eq (p : Grid) : cappedGateKappas p (gateClock p) = gateKappas p := by
  unfold cappedGateKappas gateKappas
  apply List.map_congr_left
  intro i hi
  apply min_eq_right
  exact (gateKappa_mono p (Nat.succ_le_of_lt (List.mem_range.mp hi))).trans (Nat.le_add_left _ _)

/-- Polynomial storage budget for each reduced sparse accumulator. -/
def gateStorageCap (budget : ℕ) : ℕ := 256 * (budget + 1) ^ 3

theorem polyTime_gateStorageCap : ComputableInPolyTime gateStorageCap encUnary encUnary :=
  unary_mul' (const 256) ((unary_pow 3).comp (unary_add' id' (const 1)))

theorem gateStorage_le_cap (p : Grid) (hp : 1 ≤ p.b) :
    gateStorage p (gateCoeffWidth p) ≤ gateStorageCap (gateClock p) := by
  let n := gateClock p
  let k := p.kappa (p.c * p.U)
  have hb : p.b ≤ n := gateClock_ge_b p
  have hlast : p.lastPrime ≤ n := by
    calc
      _ ≤ (2 ^ p.W + p.J + p.b + p.lastPrime) := Nat.le_add_left _ _
      _ ≤ (2 ^ p.W + p.J + p.b + p.lastPrime + p.U) := Nat.le_add_right _ _
      _ ≤ n := Nat.le_add_right _ _
  have hk : k ≤ n := Nat.le_add_left _ _
  have hJ : p.J ≤ n := gateClock_ge_J p
  have hq : p.Q.size ≤ 15 + (p.b + p.lastPrime) := by
    have hs := Nat.size_le_size (grid_Q_lt p hp).le
    have hs₁ := Nat.size_mul_le (2 ^ 14 * p.b) p.lastPrime
    have hs₂ := Nat.size_mul_le (2 ^ 14) p.b
    have hs₃ : (2 ^ 14 : ℕ).size = 15 := by decide
    have hsb := Nat.size_le_self p.b
    have hsl := Nat.size_le_self p.lastPrime
    omega
  have hh : (gateCommon p).size ≤ k * (15 + (n + n)) + 3 := by
    calc
      _ ≤ 2 + (p.Q ^ k).size := Nat.size_mul_le 2 _
      _ ≤ 2 + (k * p.Q.size + 1) := Nat.add_le_add_left (Nat.size_pow_le _ _) _
      _ ≤ k * (15 + (n + n)) + 3 := by
        have hnat := Nat.mul_le_mul_left k (hq.trans (Nat.add_le_add_left (Nat.add_le_add hb hlast) 15))
        omega
  have hh' : (gateCommon p).size ≤ n * (15 + (n + n)) + 3 :=
    hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)
  have hW : 2 * (2 * p.b + gateCoeffWidth p + 1) + 1 ≤ 256 * (n + 1) ^ 2 := by
    unfold gateCoeffWidth
    nlinarith only [hh', hb, Nat.zero_le n, Nat.zero_le (n * n)]
  calc
    gateStorage p (gateCoeffWidth p) ≤ n * (256 * (n + 1) ^ 2) := Nat.mul_le_mul hJ hW
    _ ≤ (n + 1) * (256 * (n + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ n)
    _ = gateStorageCap n := by unfold gateStorageCap; ring

/-- The input frame and the unary gate budget are polynomially bounded on canonical inputs. -/
theorem gateInput_budget_bound :
    ∃ P : Polynomial ℕ, ∀ (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      (encGateInput (gateInput p F left right)).length + gateClock p ≤ P.eval (gateClock p) := by
  obtain ⟨c, d, h⟩ := laneWidth_unary.polyBounded_length.exists_le
  refine ⟨Polynomial.C (603 * c) * (Polynomial.X + 1) ^ d + 3 * Polynomial.X + 11, ?_⟩
  intro p F left right
  let n := gateClock p
  have hb : p.b ≤ n := gateClock_ge_b p
  have hw : laneWidth p ≤ c * (p.b + 1) ^ d := by
    simpa only [encUnary_apply, List.length_replicate] using h p.b
  have hw' : laneWidth p ≤ c * (n + 1) ^ d :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) _))
  have hl : (encGateInput (gateInput p F left right)).length =
      2 * p.b.size + 603 * laneWidth p + 11 := by
    have hL : (List.ofFn left).length = 201 := List.length_ofFn
    have hR : (List.ofFn right).length = 201 := List.length_ofFn
    simp only [encGateInput, gateInput, length_encProd, Cslib.Encoding.encBits_apply, id_eq,
      length_encNat_eq_size, GLevelled.bundleWord_length, hL, hR, gateTruthTable, List.length_cons,
      List.length_nil]
    omega
  rw [hl]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [show (603 * c) * (n + 1) ^ d = 603 * (c * (n + 1) ^ d) by ac_rfl]
  have hmul := Nat.mul_le_mul_left 603 hw'
  have hs := (Nat.size_le_self p.b).trans hb
  omega

/-- The deterministic kernel on a gate input padded with its unary budget. -/
def gateCoefficientKernel (expanded : GateInput × ℕ → List ℕ) (x : GateInput × ℕ) : List ℚ :=
  let p : Grid := ⟨gateInputBitLength x.1⟩
  let bank := rawGatePredicates p x.1.2.2.1 x.1.2.2.2
  let terms := gateTermsFromMasks bank (expanded x)
  sparseGateOutput (gateStorageCap x.2) (cappedGateKappas p x.2) terms
    (gridDictionaryMasks p.b p.g x.2)

theorem polyTime_gateCoefficientKernel {expanded : GateInput × ℕ → List ℕ}
    (he : ComputableInPolyTime expanded (encProd encGateInput encUnary) (encList encNat)) :
    ComputableInPolyTime (gateCoefficientKernel expanded) (encProd encGateInput encUnary)
      (encList encRat) := by
  have hx := fst encGateInput encUnary
  have hn := snd encGateInput encUnary
  have hb := polyTime_gateInputBitLength.comp hx
  have hbits := (snd encNat (encProd encBits (encProd encBits encBits))).snd'.comp hx
  have hbank := polyTime_rawGatePredicates.comp (hb.prod hbits)
  have hterms := polyTime_gateTermsFromMasks.comp (hbank.prod he)
  have hstore := polyTime_gateStorageCap.comp hn
  have hk := polyTime_cappedGateKappas.comp (hb.prod hn)
  have hdict := polyTime_gridDictionaryMasks.comp (hb.prod ((gridG_binary.comp hb).prod hn))
  have h := polyTime_sparseGateOutput.comp ((hstore.prod hk).prod (hterms.prod hdict))
  exact h.of_enc_eq fun _ => rfl

theorem gateCoefficientKernel_eq {expanded : GateInput × ℕ → List ℕ}
    (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (he : expanded (gateInput p F left right, gateClock p) =
      (gateExpansion p F left right).map gateMonomialMask) :
    gateCoefficientKernel expanded (gateInput p F left right, gateClock p) =
      List.ofFn (gateCoefficients p F left right) := by
  have hp' : (⟨p.b⟩ : Grid) = p := by cases p; rfl
  have hJ : p.J ≤ gateClock p := gateClock_ge_J p
  simp only [gateCoefficientKernel, gateInputBitLength_eq p hp F left right, hp', he,
    cappedGateKappas_eq, gridDictionaryMasks_eq p _ hJ]
  simp only [gateInput, gateTermsFromMasks_eq]
  exact sparseGateOutput_eq p hp F left right _ (gateStorage_le_cap p hp)

/-- The gate machine certificate follows from a uniform expansion on the unary gate budget. -/
theorem gatePolynomial_machine_of_expansion {expanded : GateInput × ℕ → List ℕ}
    (hpoly : ComputableInPolyTime expanded (encProd encGateInput encUnary) (encList encNat))
    (hexpand : ∀ p : Grid, 1 ≤ p.b → ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      expanded (gateInput p F left right, gateClock p) =
        (gateExpansion p F left right).map gateMonomialMask) :
    ∃ (run : GateInput → List ℚ) (bound : Polynomial ℕ),
      DetTimedOn encGateInput (encList encRat) run
        (fun p : Grid => {input | 1 ≤ p.b ∧
          ∃ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
            input = gateInput p F left right})
        (fun p _ => bound.eval (2 ^ p.W + p.J + p.b + p.lastPrime + p.U + p.kappa (p.c * p.U))) ∧
      ∀ (p : Grid), 1 ≤ p.b →
        ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
          run (gateInput p F left right) = List.ofFn (gateCoefficients p F left right) := by
  let budget (x : GateInput) := gateClock ⟨gateInputBitLength x⟩
  let kernel := gateCoefficientKernel expanded
  let run (x : GateInput) := kernel (x, budget x)
  let supported (p : Grid) : Set GateInput :=
    {x | 1 ≤ p.b ∧ ∃ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      x = gateInput p F left right}
  have hbudget : ComputableInPolyTime budget encGateInput encNat :=
    polyTime_gridGateClock.comp polyTime_gateInputBitLength
  have hcanon (p : Grid) (hp : 1 ≤ p.b) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p) :
      budget (gateInput p F left right) = gateClock p := by
    unfold budget
    rw [gateInputBitLength_eq p hp]
  obtain ⟨P, hlen⟩ := gateInput_budget_bound
  have ht := Lib.EfficiencyAlt.detTimedOn_with_unary_budget (supported := supported)
    (f := run) budget hbudget (polyTime_gateCoefficientKernel hpoly) [] (fun _ => rfl) P
    (fun p x hx => by
      obtain ⟨hp, F, left, right, rfl⟩ := hx
      rw [hcanon p hp]
      exact hlen p F left right)
  obtain ⟨bound, schedule, space, hm, hb⟩ := ht
  refine ⟨run, bound, ⟨schedule, space, hm, ?_⟩, ?_⟩
  · intro p x hx
    obtain ⟨hp, F, left, right, rfl⟩ := hx
    simpa only [hcanon p hp F left right, gateClock] using hb p (gateInput p F left right)
      ⟨hp, F, left, right, rfl⟩
  · intro p hp F left right
    unfold run kernel
    rw [hcanon p hp]
    exact gateCoefficientKernel_eq p hp F left right (hexpand p hp F left right)

end LevelledHE.Lib.GInfraAlt
end
