module

public import LevelledHE.Defs.SE.AppCircuit
import LevelledHE.Lib.Arith.CircuitTools
import LevelledHE.Lib.Decoder.Resources
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib.Circuits Decoder DecCircuit
open scoped BigOperators

private theorem width_bounds {t : ℕ} (ht : 64 ≤ t) :
    let a := Nat.clog 2 (64 * (t + 1))
    13 ≤ a ∧ Nat.clog 2 (4 * t) ≤ a - 4 ∧
      Nat.clog 2 (paramΛ t) ≤ 2 * a - 8 ∧
      Nat.clog 2 (reductionWidth t) ≤ a - 3 ∧ reductionWidth t ≤ 5 * t := by
  let a := Nat.clog 2 (64 * (t + 1))
  have ha : 13 ≤ a := (show 13 ≤ Nat.clog 2 (64 * 65) from by decide).trans
    (Nat.clog_mono_right 2 (by omega))
  have hbase : t + 1 ≤ 2 ^ (a - 6) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (64 * (t + 1))
    change 64 * (t + 1) ≤ 2 ^ a at h
    have he : 2 ^ a = 64 * 2 ^ (a - 6) := calc
      2 ^ a = 2 ^ (6 + (a - 6)) := congrArg (fun k : ℕ => 2 ^ k) (by omega)
      _ = 64 * 2 ^ (a - 6) := by rw [pow_add]; rfl
    rw [he] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hΛ : paramΛ t ≤ 2 ^ t := by
    clear ha hbase a
    induction t, ht using Nat.le_induction with
    | base => norm_num [paramΛ]
    | succ n hn ih =>
      rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right 2 ih)
      simp only [paramΛ]
      nlinarith [Nat.mul_le_mul_left n hn]
  have hu : reductionWidth t ≤ 5 * t := by
    have hk := Nat.clog_le_of_le_pow hΛ
    unfold reductionWidth
    omega
  refine ⟨ha, ?_, ?_, ?_, hu⟩
  · apply Nat.clog_le_of_le_pow
    rw [show a - 4 = (a - 6) + 2 by omega, pow_add]
    exact (Nat.mul_le_mul_left 4 (Nat.le_succ _)).trans
      ((Nat.mul_le_mul_left 4 hbase).trans_eq (Nat.mul_comm ..))
  · apply Nat.clog_le_of_le_pow
    rw [show 2 * a - 8 = (a - 6) * 2 + 4 by omega, pow_add, pow_mul]
    calc
      paramΛ t ≤ (t + 1) ^ 2 * 16 := by unfold paramΛ; nlinarith
      _ ≤ (2 ^ (a - 6)) ^ 2 * 16 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
  · apply Nat.clog_le_of_le_pow
    rw [show a - 3 = (a - 6) + 3 by omega, pow_add]
    exact hu.trans ((show 5 * t ≤ 8 * (t + 1) by omega).trans
      ((Nat.mul_le_mul_left 8 hbase).trans_eq (Nat.mul_comm ..)))

private theorem balanced_bounds {σ : Signature} {m r k d s : ℕ}
    (op : Circuit σ (r + r) r) (zero : Circuit σ m r)
    (leaf : Fin k → Circuit σ m r) (hk : 0 < k)
    (h : ∀ i, (leaf i).program.depth ≤ d ∧ (leaf i).size ≤ s) :
    let C := Circuit.balanced op zero (List.ofFn leaf)
    C.program.depth ≤ d + op.program.depth * Nat.clog 2 k ∧ C.size ≤ k * s + k * op.size := by
  have hne : List.ofFn leaf ≠ [] := by simp [List.ofFn_eq_nil_iff, Nat.ne_of_gt hk]
  refine ⟨?_, ?_⟩
  · simpa only [List.length_ofFn] using
      Arith.program_depth_balanced_le op zero
        (fun c hc => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact (h i).1)
        (fun he => (hne he).elim)
  · rw [Circuit.size_balanced op zero hne, List.length_ofFn, List.map_ofFn, List.sum_ofFn]
    refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    calc
      (∑ i, (leaf i).size) ≤ ∑ _i : Fin k, s := Finset.sum_le_sum fun i _ => (h i).2
      _ = k * s := by simp

private theorem packed_bounds {u : ℕ} (C : NandCircuit (u + u) u) :
    (packedOp C).program.depth ≤ C.program.depth ∧ (packedOp C).size = C.size := by
  constructor
  · unfold packedOp
    refine (program_depth_parallel_le _ _).trans ?_
    simp only [Arith.program_depth_wiring, Nat.max_zero]
    simpa only [Arith.program_depth_wiring, Nat.add_zero] using program_depth_comp_le C (Circuit.wiring nandSignature (wordInputs u))
  · simp [packedOp]

private theorem selected_bounds (t u : ℕ) (i : Fin t) (v : ℕ) :
    (selectedWord t u i v).program.depth ≤ 1 ∧ (selectedWord t u i v).size ≤ 1 := by
  constructor
  · unfold selectedWord
    refine (program_depth_comp_le _ _).trans ?_
    simp only [Arith.program_depth_wiring, Nat.zero_add]
    refine (program_depth_parallel_le _ _).trans ?_
    rw [show (Circuit.id nandSignature (t + 2)).program.depth = 0 from rfl, Nat.zero_max]
    exact (program_depth_comp_le _ _).trans_eq (by rfl)
  · simp [selectedWord, notGate]

private theorem compare_bounds {u N z d s : ℕ}
    (hdepth : ∀ threshold, (Arith.comparator (u, threshold)).program.depth ≤ d)
    (hsize : ∀ threshold, (Arith.comparator (u, threshold)).size ≤ s) :
    (intervalCircuit Arith.comparator u N z).program.depth ≤ 3 + d ∧
      (intervalCircuit Arith.comparator u N z).size ≤ 3 + 2 * s := by
  constructor
  · have hgate : andNotGate.program.depth ≤ 3 :=
      (Program.depth_le_gateCount _).trans_eq (by rfl)
    refine (program_depth_comp_le _ _).trans (Nat.add_le_add hgate ?_)
    exact (program_depth_parallel_le _ _).trans (max_le (hdepth _) (hdepth _))
  · have h₁ := hsize (intervalLower N z)
    have h₂ := hsize (intervalUpper N z)
    simp only [intervalCircuit, Circuit.size_comp, Circuit.size_append]
    rw [show andNotGate.size = 3 by rfl]
    omega

set_option maxHeartbeats 800000 in
/-- The Appendix B resource count follows `decoder_resources`. The concrete
comparison circuit is bounded for every threshold, so this count needs only the width. -/
theorem appendixDecoder_resources {t : ℕ} (ht : 64 ≤ t) (N : ℕ) (c : List ℕ) :
    (SE.appendixDecoder (t, N, c)).depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 ∧
      (SE.appendixDecoder (t, N, c)).size ≤ 17 * t * paramΛ t ^ 3 := by
  let a := Nat.clog 2 (64 * (t + 1))
  let L := paramΛ t
  let u := reductionWidth t
  let add := Arith.adder u
  let mult := Arith.multiplier (Arith.adder L)
  obtain ⟨ha, hselect, hword, hlog, hwidth⟩ := width_bounds ht
  change 13 ≤ a at ha
  change Nat.clog 2 L ≤ 2 * a - 8 at hword
  change Nat.clog 2 u ≤ a - 3 at hlog
  change u ≤ 5 * t at hwidth
  have hL' : 16 * t ^ 2 ≤ L := by simp [L, paramΛ]
  have hL : 32 ≤ L := by dsimp [L, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
  have haddSize : 3 * u ^ 2 + 10 * u ≤ 100 * t ^ 2 := by
    have hu : 10 ≤ u := by dsimp [u, reductionWidth]; omega
    nlinarith [Nat.pow_le_pow_left hwidth 2, Nat.mul_le_mul_right u hu]
  have haddDepth : 2 * Nat.clog 2 u + 6 ≤ 2 * a := by omega
  have hmultSize : mult.size ≤ 4 * L ^ 3 :=
    Arith.multiplier_size_le _ (by omega) (Arith.adder_size_le _)
  have hmultDepth : mult.program.depth ≤ 8 * a ^ 2 := by
    refine (Arith.multiplier_depth_le _ (Arith.adder_depth_le _)).trans ?_
    have h₁ : Nat.clog 2 L ≤ 2 * a := by omega
    have h₂ : 2 * Nat.clog 2 L + 6 ≤ 4 * a - 1 := by omega
    refine (Nat.add_le_add_left (Nat.mul_le_mul h₁ h₂) 2).trans ?_
    have h₃ : 4 * a - 1 + 1 = 4 * a := by omega
    nlinarith [congrArg (fun z => 2 * a * z) h₃]
  obtain ⟨hd₁, hs₁⟩ := balanced_bounds (packedOp mult) (constantWord (4 * t) L 1)
    (fun i => selectedWord (4 * t) L i (c.getD i 0)) (by omega)
    (fun i => selected_bounds _ _ i _)
  obtain ⟨hd₂, hs₂⟩ := balanced_bounds (packedOp (lowAdder add)) (constantWord L u 0)
    (fun i => weightedWord L u i (residueWeight N i)) (by omega)
    (fun _ => ⟨Nat.zero_le 0, Nat.zero_le 0⟩)
  obtain ⟨hd₃, hs₃⟩ := balanced_bounds orGate
    (Circuit.wiring nandSignature (fun _ => constantWire u false))
    (fun z : Fin L => intervalCircuit Arith.comparator u N z) (by omega)
    (fun _ => compare_bounds
      (fun k => (Arith.comparator_depth_le (u, k)).trans haddDepth)
      (fun k => (Arith.comparator_size_le (u, k)).trans haddSize))
  have haddPackedDepth : (packedOp (lowAdder add)).program.depth ≤ 2 * a := by
    refine (packed_bounds _).1.trans ((program_depth_comp_le _ _).trans ?_)
    change (Circuit.wiring nandSignature (Fin.castSucc : Fin u → Fin (u + 1))).program.depth +
      (Arith.adder u).program.depth ≤ 2 * a
    have h := (Arith.adder_depth_le u).trans haddDepth
    unfold NandCircuit.depth at h
    simpa only [Arith.program_depth_wiring, Nat.zero_add] using h
  have haddPackedSize : (packedOp (lowAdder add)).size ≤ 100 * t ^ 2 := by
    rw [(packed_bounds _).2]
    simpa [lowAdder, add] using (Arith.adder_size_le u).trans haddSize
  have horDepth : orGate.program.depth ≤ 2 := by decide
  have horSize : orGate.size = 3 := rfl
  have hd₁' := hd₁.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((packed_bounds mult).1.trans hmultDepth)) _)
  have hd₂' := hd₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ haddPackedDepth) _)
  have hd₃' := hd₃.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ horDepth) _)
  have hs₁' := hs₁.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ((packed_bounds mult).2.le.trans hmultSize)) _)
  have hs₂' := hs₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ haddPackedSize) _)
  rw [horSize] at hs₃
  constructor
  · unfold SE.appendixDecoder decoder NandCircuit.depth
    refine (program_depth_comp_le _ _).trans
      ((Nat.add_le_add hd₃' ((program_depth_comp_le _ _).trans (Nat.add_le_add hd₂' hd₁'))).trans ?_)
    have hrd : 2 * a * Nat.clog 2 L ≤ 4 * a ^ 2 := by
      calc
        _ ≤ 2 * a * (2 * a) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hsmall : 6 * a + 4 ≤ 4 * a ^ 2 := by nlinarith [Nat.mul_le_mul_left a ha]
    have hbig : 8 * a ^ 2 * (Nat.clog 2 (4 * t) + 1) ≤ 8 * a ^ 3 := by
      calc
        _ ≤ 8 * a ^ 2 * a := Nat.mul_le_mul_left _ (by change Nat.clog 2 (4 * t) ≤ a - 4 at hselect; omega)
        _ = _ := by ring
    change (3 + 2 * a + 2 * Nat.clog 2 L) +
      (0 + 2 * a * Nat.clog 2 L + (1 + 8 * a ^ 2 * Nat.clog 2 (4 * t))) ≤ 8 * a ^ 3
    rw [Nat.mul_add, Nat.mul_one] at hbig
    omega
  · unfold SE.appendixDecoder decoder
    rw [Circuit.size_comp, Circuit.size_comp]
    refine (Nat.add_le_add (Nat.add_le_add hs₁' hs₂') hs₃).trans ?_
    have hsl : 512 * t ^ 2 ≤ L ^ 2 := by
      simpa only [pow_two, Nat.mul_assoc, show 512 = 32 * 16 by decide] using
        Nat.mul_le_mul hL hL'
    have htL : t ≤ L := by dsimp [L, paramΛ]; nlinarith [Nat.mul_le_mul_left t ht]
    have hsum : (300 * t ^ 2 + 10) * L ≤ t * L ^ 3 := by
      have hb : 300 * t ^ 2 + 10 ≤ t * L ^ 2 :=
        (show 300 * t ^ 2 + 10 ≤ 512 * t ^ 2 from by nlinarith [Nat.mul_le_mul_left t ht]).trans
          (hsl.trans (Nat.le_mul_of_pos_left _ (by omega)))
      simpa only [Nat.mul_assoc, pow_succ (n := 2)] using Nat.mul_le_mul_right L hb
    change (4 * t * 1 + 4 * t * (4 * L ^ 3)) + (L * 0 + L * (100 * t ^ 2)) +
      (L * (3 + 2 * (100 * t ^ 2)) + L * 3) ≤ 17 * t * L ^ 3
    calc
      _ ≤ (300 * t ^ 2 + 10) * L + 16 * t * L ^ 3 := by
        have hmono : 4 * t ≤ 4 * L := Nat.mul_le_mul_left _ htL
        rw [show (300 * t ^ 2 + 10) * L + 16 * t * L ^ 3 =
          (4 * L * 1 + 4 * t * (4 * L ^ 3)) + (L * 0 + L * (100 * t ^ 2)) +
            (L * (3 + 2 * (100 * t ^ 2)) + L * 3) by ring]
        omega
      _ ≤ t * L ^ 3 + 16 * t * L ^ 3 := Nat.add_le_add_right hsum _
      _ = _ := by ring

end LevelledHE.Lib.SECircuit

end
