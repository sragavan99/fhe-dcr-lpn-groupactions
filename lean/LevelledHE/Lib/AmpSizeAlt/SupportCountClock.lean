module

public import LevelledHE.Lib.AmpSize.SupportCount
public import LevelledHE.Lib.AmpSizeAlt.MainClockBounds
public import LevelledHE.Lib.AmpSizeAlt.CoordinateLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith

/-! A clock bound for the support-count call at an amplifier coordinate. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.AmpSize

private theorem length_indexedSupport_input_le (a : ℕ × SupportCountContext) :
    (encProd encNat encSupportCountContext a).length ≤
      2 * (encSupportParameters (supportCountInput a).2.1).length +
        8 * (encNat (supportCountInput a).1).length +
        (encAdvContext (supportCountInput a).2.2).length + 2 := by
  rcases a with ⟨i, ⟨⟨⟨reps, r, n⟩, words⟩, advice⟩⟩
  simp only [encSupportCountContext, supportCountInput, encSupportParameters, length_encProd,
    encUnary_apply, List.length_replicate]
  omega

private theorem length_supportAdvice_le {k s : ℕ} {a : List Bool}
    (hk : k ≤ s) (ha : a.length ≤ s) : (encAdvContext (k, a)).length ≤ 3 * (s + 1) := by
  simp only [encAdvContext, length_encProd, encUnary_apply, List.length_replicate,
    Turing.MultiTapeTM.encBits_apply]
  omega

private theorem length_supportReps_le {n reps : ℕ} (hreps : reps.size ≤ 4 * n + 20) :
    (encNat reps).length ≤ 20 * (n + 1) := by
  rw [length_encNat_eq_size]
  omega

private theorem length_indexedSupport_words_le {r n reps k s : ℕ} [NeZero r]
    {a : List Bool} (hr : r ≤ n) (hreps : reps.size ≤ 4 * n + 20)
    (hk : k ≤ s) (ha : a.length ≤ s)
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) :
    (encProd encNat encSupportCountContext
      (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a)))).length ≤
        600 * (n + 1) ^ 3 + 3 * (s + 1) := by
  have hbound := length_indexedSupport_input_le
    (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a)))
  have hpar := length_encSupportParameters_words_le hr G y i
  have hrep := length_supportReps_le hreps
  have hadv := length_supportAdvice_le hk ha
  have hwidth : n + 1 ≤ (n + 1) ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 3 by decide)
  change _ ≤ 2 * (encSupportParameters ((r, n, i.val), (kernelMatrixWords G, kernelRowWord y))).length +
      8 * (encNat reps).length + (encAdvContext (k, a)).length + 2 at hbound
  omega

/-- A uniform polynomial in the dimension bounds the overhead of a support count per repetition.
The advice length, size index, and time of supported prefix calls are charged linearly. -/
theorem exists_indexedSupportClock_bound (D : AdvisedTest) (p : SupportParameters → ℕ)
    (C₁ C₂ : ℕ) (hp : PolyBounded (fun b => (encSupportParameters b).length) p) :
    ∃ C d : ℕ, ∀ (r n : ℕ) [Fact r.Prime] (reps k : ℕ) (a : List Bool) (s : ℕ)
      (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
      (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)),
      r ≤ n → reps.size ≤ 4 * n + 20 → k ≤ s → a.length ≤ s →
      (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)),
        D.time ((k, a), x) ≤ s) →
      indexedSupportClock D p C₁ C₂
        (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a))) ≤
        C * (n + 1) ^ d * (reps + 1) * (s + 1) := by
  obtain ⟨c, d, hpoly⟩ := hp.exists_le
  let A := c * 201 ^ d
  let e := 3 * d + 3
  refine ⟨C₂ * (604 + C₁ * (A + 25)), e, ?_⟩
  intro r n _ reps k a s G y i hr hreps hk ha htime
  let req : ℕ × SupportCountContext :=
    (i.val, (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a)))
  let b : SupportParameters := ((r, n, i.val), (kernelMatrixWords G, kernelRowWord y))
  let advice : AdvContext := (k, a)
  let X := (n + 1) ^ e
  let W := X * (s + 1)
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hnX : n + 1 ≤ X := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ e by
      dsimp only [e]
      omega)
  have hcubX : (n + 1) ^ 3 ≤ X :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)
  have hXW : X ≤ W := Nat.le_mul_of_pos_right X (Nat.succ_pos _)
  have hSW : s + 1 ≤ W := by
    simpa only [one_mul] using Nat.mul_le_mul_right (s + 1) hX
  have hWR : W ≤ (reps + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have hW : 1 ≤ W := hX.trans hXW
  have hb : (encSupportParameters b).length ≤ 200 * (n + 1) ^ 3 :=
    length_encSupportParameters_words_le hr G y i
  have hpb : p b ≤ A * X := calc
    _ ≤ c * ((encSupportParameters b).length + 1) ^ d := hpoly b
    _ ≤ c * (201 * (n + 1) ^ 3) ^ d := by
      have hone := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = A * (n + 1) ^ (3 * d) := by dsimp only [A]; rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right _ _))
  have hrep : (encNat reps).length ≤ 20 * X :=
    (length_supportReps_le hreps).trans (Nat.mul_le_mul_left _ hnX)
  have hadv : (encAdvContext advice).length ≤ 3 * (s + 1) := length_supportAdvice_le hk ha
  have hsupp : supportClock (cappedSupportWords b)
      (fun x => D.time (advisedPrefixInput (x, advice))) ≤ s :=
    supportClock_le fun x hx => htime (prefixWord x) (mem_range_of_supportWords r n G y i hx)
  have hlen : (encProd encNat encSupportCountContext req).length ≤ 603 * W := calc
    _ ≤ 600 * (n + 1) ^ 3 + 3 * (s + 1) := length_indexedSupport_words_le hr hreps hk ha G y i
    _ ≤ 600 * X + 3 * (s + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcubX) _
    _ ≤ 600 * W + 3 * W :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hXW) (Nat.mul_le_mul_left _ hSW)
    _ = _ := by ring
  have hphase : p b + (encNat reps).length + (encAdvContext advice).length +
      supportClock (cappedSupportWords b) (fun x => D.time (advisedPrefixInput (x, advice))) + 1 ≤
        (A + 25) * W := calc
    _ ≤ A * X + 21 * X + 4 * (s + 1) := by omega
    _ ≤ A * W + 21 * W + 4 * W :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hXW) (Nat.mul_le_mul_left _ hXW))
        (Nat.mul_le_mul_left _ hSW)
    _ = _ := by ring
  change indexedSupportClock D p C₁ C₂ req ≤ _
  calc
    _ ≤ C₂ * (603 * W + C₁ * ((reps + 1) * ((A + 25) * W)) + 1) :=
      Nat.mul_le_mul_left C₂ (Nat.add_le_add_right
        (Nat.add_le_add hlen (Nat.mul_le_mul_left C₁ (Nat.mul_le_mul_left _ hphase))) 1)
    _ ≤ C₂ * (603 * ((reps + 1) * W) + C₁ * ((reps + 1) * ((A + 25) * W)) +
        (reps + 1) * W) :=
      Nat.mul_le_mul_left C₂ (Nat.add_le_add
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWR) _) (hW.trans hWR))
    _ = _ := by dsimp only [W, X]; ring

/-- The coordinate loop retains the linear dependence on the adversary's cost and on the
support-count repetitions when collecting the full vector. -/
theorem exists_supportCollectClock_bound (D : AdvisedTest) (p : SupportParameters → ℕ)
    (C₁ C₂ C degree : ℕ) (hp : PolyBounded (fun b => (encSupportParameters b).length) p) :
    ∃ C' d' : ℕ, ∀ (r n : ℕ) [Fact r.Prime] (reps k : ℕ) (a : List Bool) (s : ℕ)
      (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
      (y : Fin (3 * n + 1) → ZMod r),
      r ≤ n → reps.size ≤ 4 * n + 20 → k ≤ s → a.length ≤ s →
      (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)),
        D.time ((k, a), x) ≤ s) →
      let ctx : SupportCountContext :=
        (((reps, r, n), kernelMatrixWords G, kernelRowWord y), (k, a))
      C * ((4 * n + 1 + 1) * (coordinateDrawClock (indexedSupportClock D p C₁ C₂)
        (4 * n + 1, ctx) + (4 * n + 1 + 1) ^ degree +
        (4 * n + 1 + 1) * (encNat reps).length + 1) + (encSupportCountContext ctx).length + 1) ≤
        C' * (n + 1) ^ d' * (reps + 1) * (s + 1) := by
  obtain ⟨B, d, hcount⟩ := exists_indexedSupportClock_bound D p C₁ C₂ hp
  let A := B + 6 ^ degree + 121
  let e := d + degree + 3
  refine ⟨C * (6 * A + 604), e + 1, ?_⟩
  intro r n _ reps k a s G y hr hreps hk ha htime ctx
  let X := (n + 1) ^ e
  let W := X * (reps + 1) * (s + 1)
  let m := 4 * n + 1 + 1
  have hm : m ≤ 6 * (n + 1) := by dsimp only [m]; omega
  have hXW : X ≤ W :=
    (Nat.le_mul_of_pos_right X (Nat.succ_pos reps)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos s))
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hW : 1 ≤ W := hX.trans hXW
  have hSW : s + 1 ≤ W := by
    have h := hX.trans (Nat.le_mul_of_pos_right X (Nat.succ_pos reps))
    simpa only [one_mul] using Nat.mul_le_mul_right (s + 1) h
  have hcube : (n + 1) ^ 3 ≤ X :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)
  have hdraw : coordinateDrawClock (indexedSupportClock D p C₁ C₂) (4 * n + 1, ctx) ≤ B * W := by
    apply Finset.sup_le
    intro j hj
    let i : Fin (4 * n + 1) := ⟨j, Finset.mem_range.mp hj⟩
    refine (hcount r n reps k a s G y i hr hreps hk ha htime).trans ?_
    have hd : (n + 1) ^ d ≤ X :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)
    calc
      _ ≤ B * X * (reps + 1) * (s + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
      _ = _ := by dsimp only [W]; ring
  have hdegree : m ^ degree ≤ 6 ^ degree * W := calc
    _ ≤ (6 * (n + 1)) ^ degree := Nat.pow_le_pow_left hm _
    _ = 6 ^ degree * (n + 1) ^ degree := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)).trans hXW)
  have hrep : m * (encNat reps).length ≤ 120 * W := calc
    _ ≤ (6 * (n + 1)) * (20 * (n + 1)) := Nat.mul_le_mul hm (length_supportReps_le hreps)
    _ = 120 * (n + 1) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [e]; omega)).trans hXW)
  have hctx : (encSupportCountContext ctx).length ≤ 603 * W := calc
    _ ≤ (encProd encNat encSupportCountContext (0, ctx)).length :=
      length_le_encProd_right _ _ (0, ctx)
    _ ≤ 600 * (n + 1) ^ 3 + 3 * (s + 1) :=
      length_indexedSupport_words_le hr hreps hk ha G y ⟨0, by omega⟩
    _ ≤ 600 * W + 3 * W :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (hcube.trans hXW)) (Nat.mul_le_mul_left _ hSW)
    _ = _ := by ring
  have hphase : coordinateDrawClock (indexedSupportClock D p C₁ C₂) (4 * n + 1, ctx) +
      m ^ degree + m * (encNat reps).length + 1 ≤ A * W := calc
    _ ≤ B * W + 6 ^ degree * W + 120 * W + W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdraw hdegree) hrep) hW
    _ = _ := by dsimp only [A]; ring
  have hnext : W ≤ (n + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos n)
  calc
    _ ≤ C * ((6 * (n + 1)) * (A * W) + 603 * W + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul hm hphase) hctx) 1)
    _ ≤ C * ((6 * (n + 1)) * (A * W) + 603 * ((n + 1) * W) + (n + 1) * W) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hnext) _) (hW.trans hnext))
    _ = _ := by dsimp only [W, X]; rw [pow_succ]; ring

end LevelledHE.Lib.AmpSizeAlt

end
