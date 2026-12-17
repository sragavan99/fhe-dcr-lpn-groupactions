module

public import LevelledHE.Defs.SE.Transition
public import LevelledHE.Lib.SEPairs.Algebra
public import LevelledHE.Lib.SEPairs.Parameters
public import LevelledHE.Lib.Arith.SumTree
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace LevelledHE.Lib.SEPairs

/-- Part I's `representativeSearch_spec` applies with every canonical base, including zero.
For short exponents the coprimality condition comes directly from the key modulus. -/
theorem representativeSearch_se_spec {π : SE.TransitionParams} (ha : π.Admissible)
    {N : ℕ} (hN : SE.IsKeyModulus π N) (c : ℕ) :
    let search := representativeSearch π.P N c
    let offset := representativeOffset π.P N c
    search.1 = some offset ∧ offset ≤ π.K ∧ search.2 ≤ π.K * (π.K + 1) ∧
      (∀ P ∈ π.P, ¬ P ∣ representative π.P N c) ∧
      (∀ h < offset, ∃ P ∈ π.P, P ∣ c + h * N ^ 2) := by
  have hNdvd (P : ℕ) (hP : P ∈ π.P) : ¬ P ∣ N :=
    (ha.prime_P P hP).coprime_iff_not_dvd.mp
      ((Nat.coprime_prod_right_iff.mp hN.2.2.2 P hP).symm)
  have hex : ∃ a ∈ Finset.range (π.K + 1), ∀ P ∈ π.P, ¬ P ∣ c + a * N ^ 2 := by
    by_contra! hall
    let exclude (a : ℕ) : ℕ :=
      if ha' : a ∈ Finset.range (π.K + 1) then (hall a ha').choose else 0
    have hchoose (a : ℕ) (h : a ∈ Finset.range (π.K + 1)) :
        exclude a ∈ π.P ∧ exclude a ∣ c + a * N ^ 2 := by
      simpa only [exclude, dite_eq_left h] using (hall a h).choose_spec
    obtain ⟨a, h₁, b, h₂, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show π.P.card < (Finset.range (π.K + 1)).card by
          simpa only [Finset.card_range, SE.TransitionParams.K] using Nat.lt_succ_self π.K)
        (f := exclude) (fun a ha' => (hchoose a ha').1)
    let P := exclude a
    have hP : P ∈ π.P := (hchoose a h₁).1
    let : Fact P.Prime := ⟨ha.prime_P P hP⟩
    have hn : (N : ZMod P) ^ 2 ≠ 0 :=
      pow_ne_zero _ fun hz => hNdvd P hP ((ZMod.natCast_eq_zero_iff N P).mp hz)
    have hz (i : ℕ) (hi : P ∣ c + i * N ^ 2) :
        (c : ZMod P) + (i : ZMod P) * (N : ZMod P) ^ 2 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (c + i * N ^ 2) P).mpr hi
    have hb : P ∣ c + b * N ^ 2 := by
      change exclude a ∣ c + b * N ^ 2
      rw [heq]
      exact (hchoose b h₂).2
    have he : (a : ZMod P) = (b : ZMod P) := mul_right_cancel₀ hn
      (add_left_cancel ((hz a (hchoose a h₁).2).trans (hz b hb).symm))
    have hlt (i : ℕ) (hi : i ∈ Finset.range (π.K + 1)) : i < P :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt (ha.K_lt_P P hP)
    exact hne (by simpa only [ZMod.val_natCast_of_lt (hlt a h₁), ZMod.val_natCast_of_lt (hlt b h₂)]
      using congrArg ZMod.val he)
  let good (a : ℕ) : Bool := decide (∀ P ∈ π.P, ¬ P ∣ c + a * N ^ 2)
  let candidates := List.range (π.K + 1)
  let h := candidates.findIdx good
  have hlt : h < candidates.length := by
    obtain ⟨a, hm, hg⟩ := hex
    exact List.findIdx_lt_length_of_exists ⟨a, List.mem_range.mpr (Finset.mem_range.mp hm),
      decide_eq_true hg⟩
  have hK : h < π.K + 1 := by simpa only [candidates, List.length_range] using hlt
  have hsearch : representativeSearch π.P N c = (some h, π.K * min (h + 1) (π.K + 1)) := by
    change (if h < π.K + 1 then some h else none, π.K * min (h + 1) (π.K + 1)) = _
    rw [ite_eq_left hK]
  have ho : representativeOffset π.P N c = h := by rw [representativeOffset, hsearch]; rfl
  dsimp only
  rw [hsearch, ho]
  refine ⟨rfl, Nat.lt_succ_iff.mp hK, Nat.mul_le_mul_left _ (min_le_right ..), ?_, ?_⟩
  · have hg := List.findIdx_getElem (xs := candidates) (p := good) (w := hlt)
    rw [show candidates[h] = h from List.getElem_range _] at hg
    simpa only [good, decide_eq_true_eq, representative, ho] using hg
  · intro h' hh'
    have hg := List.not_of_lt_findIdx (xs := candidates) (p := good) hh'
    rw [show candidates[h'] = h' from List.getElem_range _] at hg
    simpa [good, decide_eq_false_iff_not, not_forall] using hg

theorem readBase_lt {π : SE.TransitionParams} {N : ℕ} [NeZero (N ^ 2)]
    (c : SE.Pair) (j : Fin (π.ell + 1)) : SE.readBase π N c j < N ^ 2 := by
  cases j using Fin.cases with
  | zero => exact ZMod.val_lt _
  | succ i => exact ZMod.val_lt _

theorem readBase_product_cast {π : SE.TransitionParams} {N : ℕ} [NeZero (N ^ 2)]
    (c : SE.Pair) {x : ℕ} (hx : x < 2 ^ π.ell) :
    (SE.readBase π N c 0 : ZMod (N ^ 2)) *
      (∏ i : SE.Var π, if SE.truePoint x i then (SE.readBase π N c i.succ : ZMod (N ^ 2)) else 1) =
      SE.pairCore N x c ^ π.Q := by
  let a : ZMod (N ^ 2) := SE.inverseResidue N c.1
  have h₀ : (SE.readBase π N c 0 : ZMod (N ^ 2)) = (c.2 : ZMod (N ^ 2)) ^ π.Q :=
    ZMod.natCast_zmod_val _
  have hterm (i : SE.Var π) :
      (if SE.truePoint x i then (SE.readBase π N c i.succ : ZMod (N ^ 2)) else 1) =
        (a ^ π.Q) ^ ((SE.truePoint x i).toNat * 2 ^ (i : ℕ)) := by
    cases SE.truePoint x i
    · simp
    · simp only [ite_true, Bool.toNat_true, one_mul, SE.readBase, Fin.cases_succ,
        squarings, ZMod.natCast_zmod_val, a]
  have hsum : (∑ i : SE.Var π, (SE.truePoint x i).toNat * 2 ^ (i : ℕ)) = x := by
    rw [Arith.sum_bit_weights]
    exact (Nat.ofBits_testBit x π.ell).trans (Nat.mod_eq_of_lt hx)
  rw [h₀]
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul, mul_comm π.Q x, pow_mul,
    SE.pairCore, mul_pow]

end LevelledHE.Lib.SEPairs

end
