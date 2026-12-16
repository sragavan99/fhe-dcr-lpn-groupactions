module

public import LevelledHE.Lib.Decoder.Construction
import LevelledHE.Lib.DecCircuit.Composition
import Mathlib.Tactic.Linarith

/-!
# Depth and size of the decoder

The depth bounds count all gates, including any unused carry or negation.
The two trees that work on words use arity-preserving wiring for constants.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits Lib.DecCircuit

private theorem program_depth_oneGate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Fin n) :
    (Circuit.oneGate op args).program.depth = 1 := by
  let l : Line σ n 0 := ⟨op, fun a => .input (args a)⟩
  change ((Program.empty : Program σ n 0).gate l).depth = 1
  rw [Program.depth_gate, Program.depth_empty, Nat.zero_max]
  exact Nat.le_antisymm ((l.depth_le_add_one_iff _).2 fun _ => le_rfl) (Line.depth_pos ..)

private theorem program_depth_wiring {σ : Signature} {n k : ℕ} (f : Fin k → Fin n) :
    (Circuit.wiring σ f).program.depth = 0 := rfl

private theorem notGate_depth : notGate.program.depth = 1 := program_depth_oneGate _ _

private theorem nandGate_depth : nandGate.program.depth = 1 := program_depth_oneGate _ _

private theorem orGate_depth : orGate.program.depth ≤ 2 := by
  unfold orGate
  apply (program_depth_comp_le _ _).trans
  rw [nandGate_depth]
  apply Nat.add_le_add_left (m := 1)
  apply (program_depth_parallel_le _ _).trans
  exact max_le ((program_depth_comp_le _ _).trans_eq (by rw [notGate_depth, program_depth_wiring]))
    ((program_depth_comp_le _ _).trans_eq (by rw [notGate_depth, program_depth_wiring]))

private theorem andNotGate_depth : andNotGate.program.depth ≤ 3 := by
  unfold andNotGate
  apply (program_depth_comp_le _ _).trans
  rw [notGate_depth]
  apply Nat.add_le_add_left (m := 2)
  apply (program_depth_comp_le _ _).trans
  rw [nandGate_depth]
  apply Nat.add_le_add_left (m := 1)
  apply (program_depth_parallel_le _ _).trans
  rw [program_depth_wiring, Nat.zero_max]
  exact (program_depth_comp_le _ _).trans_eq (by rw [notGate_depth, program_depth_wiring])

private theorem selectedWord_depth (m u : ℕ) (i : Fin m) (a : ℕ) :
    (selectedWord m u i a).program.depth ≤ 1 := by
  unfold selectedWord
  apply (program_depth_comp_le _ _).trans
  rw [program_depth_wiring, Nat.zero_add]
  apply (program_depth_parallel_le _ _).trans
  rw [show (Circuit.id nandSignature (m + 2)).program.depth = 0 from rfl, Nat.zero_max]
  exact (program_depth_comp_le _ _).trans_eq (by rw [notGate_depth, program_depth_wiring])

private theorem packedOp_depth {u : ℕ} (C : NandCircuit (u + u) u) :
    (packedOp C).program.depth ≤ C.program.depth := by
  unfold packedOp
  apply (program_depth_parallel_le _ _).trans
  rw [program_depth_wiring, Nat.max_zero]
  exact (program_depth_comp_le _ _).trans_eq (by rw [program_depth_wiring, Nat.add_zero])

private theorem lowAdder_depth {u : ℕ} (A : NandCircuit (u + u) (u + 1)) :
    (lowAdder A).program.depth ≤ A.program.depth :=
  (program_depth_comp_le _ _).trans_eq (by rw [program_depth_wiring, Nat.zero_add])

private theorem program_depth_balanced_ofFn_le {σ : Signature} {n r k d : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r)
    (leaf : Fin k → Circuit σ n r)
    (hleaf : ∀ j, (leaf j).program.depth ≤ d) (hunit : unit.program.depth ≤ d) :
    (Circuit.balanced op unit (List.ofFn leaf)).program.depth ≤
      d + op.program.depth * Nat.clog 2 k := by
  have hop (C D : Circuit σ n r) :
      (op.comp (C.append D)).program.depth ≤ max C.program.depth D.program.depth + op.program.depth :=
    (program_depth_comp_le _ _).trans
      ((Nat.add_le_add_left (program_depth_parallel_le C D) _).trans_eq (Nat.add_comm ..))
  have hleaves (C : Circuit σ n r) (hC : C ∈ List.ofFn leaf) : C.program.depth ≤ d := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
    exact hleaf j
  simpa only [Circuit.balanced, List.length_ofFn] using
    List.apply_balancedFold_le (e := unit) (f := fun C => C)
      (fun C : Circuit σ n r => C.program.depth) hop hleaves (fun _ => hunit)

private theorem size_balanced_ofFn_le {σ : Signature} {n r k s : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r)
    (leaf : Fin k → Circuit σ n r) (hk : 0 < k)
    (hleaf : ∀ j, (leaf j).size ≤ s) :
    (Circuit.balanced op unit (List.ofFn leaf)).size ≤ k * s + (k - 1) * op.size := by
  rw [Circuit.size_balanced op unit ((List.length_pos_iff).1 (by simpa only [List.length_ofFn] using hk)),
    List.length_ofFn, List.map_ofFn, List.sum_ofFn]
  apply Nat.add_le_add_right
  calc
    (∑ j, (leaf j).size) ≤ ∑ _j : Fin k, s := Finset.sum_le_sum (fun j _ => hleaf j)
    _ = k * s := by simp

private theorem paramΛ_le_two_pow {t : ℕ} (ht : 64 ≤ t) : paramΛ t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [paramΛ]
  | succ n hn ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    simp only [paramΛ]
    nlinarith [Nat.mul_le_mul_left n hn]

private theorem clog_bounds {t : ℕ} (ht : 64 ≤ t) :
    let a := Nat.clog 2 (64 * (t + 1))
    13 ≤ a ∧ Nat.clog 2 (4 * t) ≤ a - 4 ∧
      Nat.clog 2 (paramΛ t) ≤ 2 * a - 8 ∧
      Nat.clog 2 (reductionWidth t) ≤ a - 3 ∧ reductionWidth t ≤ 5 * t := by
  let a := Nat.clog 2 (64 * (t + 1))
  have ha : 13 ≤ a := (show 13 ≤ Nat.clog 2 (64 * 65) from by decide).trans
    (Nat.clog_mono_right 2 (by omega))
  have he : 2 ^ a = 64 * 2 ^ (a - 6) := by
    calc
      2 ^ a = 2 ^ (6 + (a - 6)) := by congr 1; omega
      _ = 64 * 2 ^ (a - 6) := by rw [pow_add]; rfl
  have hbase : t + 1 ≤ 2 ^ (a - 6) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (64 * (t + 1))
    change 64 * (t + 1) ≤ 2 ^ a at h
    rw [he] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hv : reductionWidth t ≤ 5 * t := by
    have hl := Nat.clog_le_of_le_pow (paramΛ_le_two_pow ht)
    unfold reductionWidth
    omega
  refine ⟨ha, ?_, ?_, ?_, hv⟩
  · apply Nat.clog_le_of_le_pow
    rw [show a - 4 = a - 6 + 2 by omega, pow_add]
    exact (Nat.mul_le_mul_left 4 (Nat.le_succ _)).trans
      ((Nat.mul_le_mul_left 4 hbase).trans_eq (Nat.mul_comm ..))
  · apply Nat.clog_le_of_le_pow
    rw [show 2 * a - 8 = (a - 6) * 2 + 4 by omega, pow_add, pow_mul]
    calc
      paramΛ t ≤ (t + 1) ^ 2 * 16 := by unfold paramΛ; nlinarith
      _ ≤ (2 ^ (a - 6)) ^ 2 * 16 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
  · apply Nat.clog_le_of_le_pow
    rw [show a - 3 = a - 6 + 3 by omega, pow_add]
    exact hv.trans ((show 5 * t ≤ 8 * (t + 1) by omega).trans
      ((Nat.mul_le_mul_left 8 hbase).trans_eq (Nat.mul_comm ..)))

private theorem adder_depth_le {t : ℕ} (ht : 64 ≤ t) :
    2 * Nat.clog 2 (reductionWidth t) + 6 ≤ 2 * Nat.clog 2 (64 * (t + 1)) := by
  obtain ⟨ha, _, _, hr, _⟩ := clog_bounds ht
  omega

private theorem multiplier_depth_le {t : ℕ} (ht : 64 ≤ t) :
    2 + Nat.clog 2 (paramΛ t) * (2 * Nat.clog 2 (paramΛ t) + 6) ≤
      8 * Nat.clog 2 (64 * (t + 1)) ^ 2 := by
  obtain ⟨ha, _, hl, _, _⟩ := clog_bounds ht
  let a := Nat.clog 2 (64 * (t + 1))
  change 13 ≤ a at ha
  change Nat.clog 2 (paramΛ t) ≤ 2 * a - 8 at hl
  have h₂ : 2 * Nat.clog 2 (paramΛ t) + 6 ≤ 4 * a - 1 := by omega
  calc
    2 + Nat.clog 2 (paramΛ t) * (2 * Nat.clog 2 (paramΛ t) + 6) ≤
        2 + (2 * a) * (4 * a - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul (hl.trans (Nat.sub_le ..)) h₂) 2
    _ ≤ 8 * a ^ 2 := by
      have h : 4 * a - 1 + 1 = 4 * a := by omega
      nlinarith [congrArg (fun z => 2 * a * z) h]

private theorem adder_size_le {t : ℕ} (ht : 64 ≤ t) :
    3 * (reductionWidth t) ^ 2 + 10 * reductionWidth t ≤ 100 * t ^ 2 := by
  obtain ⟨_, _, _, _, hw⟩ := clog_bounds ht
  have h₀ : 10 ≤ reductionWidth t := by simp only [reductionWidth]; omega
  have h₁ := Nat.mul_le_mul_right (reductionWidth t) h₀
  have h₂ := Nat.pow_le_pow_left hw 2
  nlinarith

private theorem depth_budget {a p r : ℕ} (ha : 13 ≤ a) (hp : p ≤ a - 4) (hr : r ≤ 2 * a - 8) :
    (2 * a + 3 + 2 * r) + (2 * a * r + (1 + 8 * a ^ 2 * p)) ≤ 8 * a ^ 3 := by
  have h₁ : 2 * a * r ≤ 4 * a ^ 2 := by
    calc
      2 * a * r ≤ 2 * a * (2 * a) := Nat.mul_le_mul_left _ (hr.trans (Nat.sub_le ..))
      _ = 4 * a ^ 2 := by ring
  have h₂ : 6 * a + 4 ≤ 4 * a ^ 2 := by nlinarith [Nat.mul_le_mul_left a ha]
  have h₃ : 2 * a + 3 + 2 * r + (2 * a * r + 1) ≤ 8 * a ^ 2 := by omega
  have hp₁ : p + 1 ≤ a := by omega
  calc
    _ ≤ 8 * a ^ 2 + 8 * a ^ 2 * p := by omega
    _ = 8 * a ^ 2 * (p + 1) := by ring
    _ ≤ 8 * a ^ 3 := by
      calc
        8 * a ^ 2 * (p + 1) ≤ 8 * a ^ 2 * a := Nat.mul_le_mul_left _ hp₁
        _ = 8 * a ^ 3 := by ring

private theorem size_budget {t : ℕ} (ht : 64 ≤ t) :
    (paramΛ t * (200 * t ^ 2 + 3) + paramΛ t * 3) +
      ((paramΛ t * (100 * t ^ 2)) + (4 * t + 4 * t * (4 * paramΛ t ^ 3))) ≤
      17 * t * paramΛ t ^ 3 := by
  let L := paramΛ t
  change (L * (200 * t ^ 2 + 3) + L * 3) +
    (L * (100 * t ^ 2) + (4 * t + 4 * t * (4 * L ^ 3))) ≤ 17 * t * L ^ 3
  have hL₀ : t ≤ L := by simp only [L, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
  have hL₁ : 32 ≤ L := by simp only [L, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
  have hL₂ : 16 * t ^ 2 ≤ L := by simp [L, paramΛ]
  have hL₃ : 512 * t ^ 2 ≤ L ^ 2 := by
    simpa only [pow_two, Nat.mul_assoc, show 512 = 32 * 16 by decide] using Nat.mul_le_mul hL₁ hL₂
  have h4 : 4 * t ≤ 4 * L := Nat.mul_le_mul_left _ hL₀
  have h₅ : 300 * t ^ 2 + 10 ≤ t * L ^ 2 :=
    (show 300 * t ^ 2 + 10 ≤ 512 * t ^ 2 from by nlinarith [Nat.mul_le_mul_left t ht]).trans
      (hL₃.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have h₆ : (300 * t ^ 2 + 10) * L ≤ t * L ^ 3 := by
    simpa only [pow_succ (n := 2), Nat.mul_assoc] using Nat.mul_le_mul_right L h₅
  calc
    _ ≤ (300 * t ^ 2 + 10) * L + 16 * t * L ^ 3 := by
      calc
        _ ≤ (L * (200 * t ^ 2 + 3) + L * 3) +
              (L * (100 * t ^ 2) + (4 * L + 4 * t * (4 * L ^ 3))) := by omega
        _ = _ := by ring
    _ ≤ _ := by
      calc
        _ ≤ t * L ^ 3 + 16 * t * L ^ 3 := Nat.add_le_add_right h₆ _
        _ = _ := by ring

/-- The four stages meet the stated bounds whenever their constituent arithmetic
gadgets meet the bounds of the addition, comparison and multiplication lemmas. -/
theorem decoder_resources
    {adder : AdderFamily} {cmp : ComparisonFamily} {mult : MultiplierFamily}
    (hadd : ∀ u, 1 ≤ u →
      (adder u).size ≤ 3 * u ^ 2 + 10 * u ∧ (adder u).depth ≤ 2 * Nat.clog 2 u + 6)
    (hcmp : ∀ u a, 1 ≤ u → 1 ≤ a → a ≤ 2 ^ u →
      (cmp (u, a)).size ≤ 3 * u ^ 2 + 10 * u ∧ (cmp (u, a)).depth ≤ 2 * Nat.clog 2 u + 6)
    (hmul : ∀ u, 8 ≤ u →
      (mult u).size ≤ 4 * u ^ 3 ∧ (mult u).depth ≤ 2 + Nat.clog 2 u * (2 * Nat.clog 2 u + 6))
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (c : List ℕ) :
    (decoder adder mult cmp (t, N, c)).depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 ∧
      (decoder adder mult cmp (t, N, c)).size ≤ 17 * t * paramΛ t ^ 3 := by
  let a := Nat.clog 2 (64 * (t + 1))
  let L := paramΛ t
  let u := reductionWidth t
  have ht₀ : 0 < 4 * t := by omega
  have hu : 1 ≤ u := by simp only [u, reductionWidth]; omega
  have hL : 8 ≤ L := by simp only [L, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
  obtain ⟨ha, hp, hr, _, _⟩ := clog_bounds ht
  have hAddDepth : (adder u).program.depth ≤ 2 * a :=
    (hadd u hu).2.trans (adder_depth_le ht)
  have hAddSize : (adder u).size ≤ 100 * t ^ 2 :=
    (hadd u hu).1.trans (adder_size_le ht)
  have hMulDepth : (mult L).program.depth ≤ 8 * a ^ 2 :=
    (hmul L hL).2.trans (multiplier_depth_le ht)
  have hMulSize : (mult L).size ≤ 4 * L ^ 3 := (hmul L hL).1
  have hlohi (z : Fin L) :
      1 ≤ intervalLower N z ∧ intervalLower N z ≤ 2 ^ u ∧
        1 ≤ intervalUpper N z ∧ intervalUpper N z ≤ 2 ^ u :=
    intervals_in_range (by omega) hN z
  have hCmpDepth (z : Fin L) :
      (intervalCircuit cmp u N z).program.depth ≤ 2 * a + 3 := by
    obtain ⟨hl₁, hl₂, hh₁, hh₂⟩ := hlohi z
    unfold intervalCircuit
    apply (program_depth_comp_le _ _).trans
    rw [Nat.add_comm (2 * a) 3]
    apply Nat.add_le_add andNotGate_depth
    apply (program_depth_parallel_le _ _).trans
    exact max_le ((hcmp u _ hu hl₁ hl₂).2.trans (adder_depth_le ht))
      ((hcmp u _ hu hh₁ hh₂).2.trans (adder_depth_le ht))
  have hCmpSize (z : Fin L) : (intervalCircuit cmp u N z).size ≤ 200 * t ^ 2 + 3 := by
    obtain ⟨hl₁, hl₂, hh₁, hh₂⟩ := hlohi z
    have hleft := (hcmp u _ hu hl₁ hl₂).1.trans (adder_size_le ht)
    have hright := (hcmp u _ hu hh₁ hh₂).1.trans (adder_size_le ht)
    simp only [intervalCircuit, Circuit.size_comp, Circuit.size_append,
      andNotGate, notGate, nandGate, Circuit.size_wiring, Circuit.size_oneGate]
    omega
  have hprodDepth : (productCircuit mult t c).program.depth ≤
      1 + 8 * a ^ 2 * Nat.clog 2 (4 * t) := by
    unfold productCircuit
    apply (program_depth_balanced_ofFn_le _ _ _ (fun i => selectedWord_depth _ _ i _) (by
      rw [constantWord, program_depth_wiring]; decide)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((packedOp_depth _).trans hMulDepth)) _
  have hredDepth : (reductionCircuit adder t N).program.depth ≤ 2 * a * Nat.clog 2 L := by
    unfold reductionCircuit
    apply (program_depth_balanced_ofFn_le (d := 0) _ _ _ (fun _ => by rfl) (by rfl)).trans
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ ((packedOp_depth _).trans ((lowAdder_depth _).trans hAddDepth))
  have htestDepth : (testCircuit cmp t N).program.depth ≤ 2 * a + 3 + 2 * Nat.clog 2 L := by
    unfold testCircuit
    apply (program_depth_balanced_ofFn_le _ _ _ hCmpDepth (Nat.zero_le _)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ orGate_depth) _
  have hprodSize : (productCircuit mult t c).size ≤ 4 * t + 4 * t * (4 * L ^ 3) := by
    unfold productCircuit
    apply (size_balanced_ofFn_le (s := 1) _ _ _ ht₀ (fun _ => by simp [selectedWord, notGate])).trans
    rw [Nat.mul_one]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul (Nat.sub_le _ _)
    simpa only [packedOp, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring, Nat.zero_add,
      Nat.add_zero] using hMulSize
  have hredSize : (reductionCircuit adder t N).size ≤ L * (100 * t ^ 2) := by
    unfold reductionCircuit
    apply (size_balanced_ofFn_le (s := 0) _ _ _ (by omega : 0 < L) (fun _ => by rfl)).trans
    rw [Nat.mul_zero, Nat.zero_add]
    apply Nat.mul_le_mul (Nat.sub_le _ _)
    simpa only [packedOp, lowAdder, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring,
      Nat.zero_add, Nat.add_zero] using hAddSize
  have htestSize : (testCircuit cmp t N).size ≤ L * (200 * t ^ 2 + 3) + L * 3 := by
    unfold testCircuit
    apply (size_balanced_ofFn_le _ _ _ (by omega : 0 < L) hCmpSize).trans
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul (Nat.sub_le _ _) (by decide)
  constructor
  · change ((testCircuit cmp t N).comp
      ((reductionCircuit adder t N).comp (productCircuit mult t c))).program.depth ≤ 8 * a ^ 3
    apply (program_depth_comp_le _ _).trans
    apply (Nat.add_le_add htestDepth ((program_depth_comp_le _ _).trans
      (Nat.add_le_add hredDepth hprodDepth))).trans
    exact depth_budget ha hp hr
  · change ((testCircuit cmp t N).comp
      ((reductionCircuit adder t N).comp (productCircuit mult t c))).size ≤ 17 * t * L ^ 3
    rw [Circuit.size_comp, Circuit.size_comp]
    calc
      _ ≤ ((4 * t + 4 * t * (4 * L ^ 3)) + L * (100 * t ^ 2)) +
          (L * (200 * t ^ 2 + 3) + L * 3) :=
        Nat.add_le_add (Nat.add_le_add hprodSize hredSize) htestSize
      _ = (L * (200 * t ^ 2 + 3) + L * 3) +
          (L * (100 * t ^ 2) + (4 * t + 4 * t * (4 * L ^ 3))) := by ac_rfl
      _ ≤ _ := size_budget ht

end LevelledHE.Lib.Decoder

end
