module

public import LevelledHE.Lib.GRead.DigitProgram
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open P2 (bitNat)

private theorem bitNat_xor (b c : Bool) : bitNat (b ^^ c) = bitNat b ^^^ bitNat c := by
  cases b <;> cases c <;> decide

/-- Read one lane at the supplied Boolean assignment mask. -/
def expansionVoteProg (args : DigitArgs × ℕ) : Memory.Prog ℕ := do
  let (d, width) := args
  let a := expansionLaneAddress width d.lane
  let b₀ ← Memory.read a
  let b₁ ← Memory.read (a + 1)
  let outcome ← Memory.read (a + 2)
  let total ← digitSumProg d
  let offset := expansionOffset d.modulus (b₀ + 2 * b₁)
  let top := ((offset + total) % d.modulus) / (d.modulus / 2)
  pure (outcome ^^^ top)

/-- Width conditions for the arithmetic and memory operands of one lane vote. -/
def ExpansionVoteSafe (w : ℕ) (args : DigitArgs × ℕ) (s : Memory.State) : Prop :=
  let (d, width) := args
  let a := expansionLaneAddress width d.lane
  let b₀ := s.mem a
  let b₁ := s.mem (a + 1)
  let angle := b₀ + 2 * b₁
  let total := (Memory.spec 0).clientResult s (digitSumProg d)
  Fits w (a + 2) ∧ Fits w 9 ∧ Fits w (2 * b₁) ∧ Fits w angle ∧ angle ≤ 5 ∧
    0 < d.modulus / 2 ∧ Fits w (expansionOffset d.modulus angle + total) ∧
    Fits w (s.mem (a + 2) ^^^
      ((expansionOffset d.modulus angle + total) % d.modulus) / (d.modulus / 2)) ∧ DigitSumSafe w d s

/-- The charged realization of a lane vote reads just its angle and outcome words. -/
theorem expansionVoteProg_realizes :
    Realizes .exact expansionVoteProg WordEncoding.encode wordWords ExpansionVoteSafe
      (fun args _ => args.1.primes) := by
  unfold expansionVoteProg expansionLaneAddress expansionOffset
  realize [digitSumProg_realizes]
  all_goals
    obtain ⟨ha, h9, hb, hang, hang₅, hmod, htotal, hout, hsum⟩ := h
    first | assumption | exact hmod.ne' | exact Nat.ne_of_gt (Nat.pos_of_div_pos hmod) |
      exact ha.of_le (by unfold expansionLaneAddress; omega) |
      decide

/-- The assignment-dependent vote bit of a lane before taking the two majorities. -/
def expansionVoteBit (p : Grid) (left right : Fin p.c → Lane p) (mask : ℕ) (side : Bool)
    (j : Fin p.c) : Bool :=
  let lane := gateLaneAt left right (side, j)
  let sum := (List.ofFn fun k : Fin p.r =>
    (List.ofFn fun t : Fin p.uBits => 2 ^ t.val *
      bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum).sum
  lane.outcome ^^ gridMSB p.U (laneOffset p.U lane.theta + sum)

/-- The canonical parameters for a single lane vote in the exhaustive truth table. -/
def expansionVoteArgs (p : Grid) (mask : ℕ) (side : Bool) (j : ℕ) : DigitArgs × ℕ :=
  (⟨mask, p.uBits, p.r, bitNat side * p.c + j, p.U⟩, laneWidth p)

/-- Decode the three header words at a canonical lane address and evaluate its vote. -/
theorem expansionVoteProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (mask : ℕ) (side : Bool) (j : Fin p.c)
    (w : ℕ) (s : Memory.State)
    (hmem : ∀ i < (gateExpansionInput p F left right).length + 1,
      s.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i)
    (hfrontier : (gateExpansionInput p F left right).length + 1 ≤ s.frontier)
    (haddr : Fits w ((gateExpansionInput p F left right).length + 1))
    (hprimes : Fits w (p.r + 1))
    (hindex : Fits w (2 * p.c * p.r * (p.uBits + 1)))
    (hbound : Fits w ((p.r + 2) * p.U)) :
    ExpansionVoteSafe w (expansionVoteArgs p mask side j.val) s ∧
      Memory.FramedTriple w s (expansionVoteProg (expansionVoteArgs p mask side j.val)) 3 ∅
        (fun r t => r = bitNat (expansionVoteBit p left right mask side j) ∧ t = s) := by
  let args := expansionVoteArgs p mask side j.val
  let d := args.1
  let lane := gateLaneAt left right (side, j)
  let a := expansionLaneAddress (laneWidth p) d.lane
  let n := (gateExpansionInput p F left right).length
  have hwidth : 3 ≤ laneWidth p := by unfold laneWidth; omega
  have hj : d.lane + 1 ≤ 2 * p.c := by
    have hj₀ := j.isLt
    cases side <;> simp only [d, args, expansionVoteArgs, bitNat, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, one_mul] <;> omega
  have hl : 9 ≤ a := by unfold a expansionLaneAddress; omega
  have hword : a + 2 < n + 1 := by
    have hlane := Nat.mul_le_mul_right (laneWidth p) hj
    rw [Nat.add_mul, one_mul] at hlane
    dsimp only [n, a, expansionLaneAddress]
    rw [gateExpansionInput_length]
    omega
  have hr (k : ℕ) (hk : k < 3) : s.mem (a + k) = bitNat (lane.word[k]?.getD false) := by
    rw [hmem _ (by omega), show a + k = (a + k - 1) + 1 by omega]
    change (gateExpansionInput p F left right).getD (a + k - 1) 0 = _
    exact expansionInput_lane_get p F left right side j k (by omega)
  have htheta : s.mem a + 2 * s.mem (a + 1) = lane.theta.val := by
    rw [← Nat.add_zero a, hr 0 (by decide), Nat.add_zero, hr 1 (by decide)]
    exact lane_prefix_angle p lane
  have houtcome : s.mem (a + 2) = bitNat lane.outcome :=
    (hr 2 (by decide)).trans (congrArg bitNat (lane_prefix_outcome p lane))
  let digit (k : ℕ) := (d.mask >>> ((d.lane * d.primes + k) * d.bits)) % d.modulus
  let total := ∑ k ∈ Finset.range p.r, digit k
  have htotal : total ≤ p.r * p.U := calc
    _ ≤ ∑ _k ∈ Finset.range p.r, p.U := Finset.sum_le_sum fun _ _ => (Nat.mod_lt _ p.U_pos).le
    _ = _ := by simp
  have hsum : total = (List.ofFn fun k : Fin p.r =>
      (List.ofFn fun t : Fin p.uBits => 2 ^ t.val *
        bitNat (mask.testBit (GateVariable.index (p := p) ((side, j), k, t)))).sum).sum := by
    unfold total
    rw [← Fin.sum_univ_eq_sum_range, List.sum_ofFn]
    exact Finset.sum_congr rfl fun k _ => assignmentDigit_eq p mask side j k
  obtain ⟨hsafe, hprog⟩ := digitSumProg_spec d s (by exact p.U_pos) hprimes
    (hindex.of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj))) (hbound.of_le (by
      change (p.r + 1) * p.U ≤ (p.r + 2) * p.U
      exact Nat.mul_le_mul_right _ (by omega)))
  have hmod : 0 < p.U / 2 := by
    obtain ⟨v, hv⟩ := grid_four_dvd_U p hb
    have hu := p.U_pos
    omega
  have hangle := lane.theta.isLt
  have hoffset : expansionOffset p.U lane.theta.val ≤ 2 * p.U := calc
    _ ≤ 5 * (p.U / 4) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ _ := by omega
  have hsc : Fits w (expansionOffset p.U lane.theta.val + total) :=
    hbound.of_le (by rw [Nat.add_mul]; omega)
  have hf : (Memory.spec 0).clientResult s (digitSumProg d) = total := by
    have ht := hprog.post.1
    rw [clientResult_width] at ht
    exact ht
  have hv : expansionVoteProg args = (do
      let b₀ ← Memory.read a
      let b₁ ← Memory.read (a + 1)
      let out ← Memory.read (a + 2)
      let n ← digitSumProg d
      pure (out ^^^ (((expansionOffset p.U (b₀ + 2 * b₁) + n) % p.U) / (p.U / 2)))) := rfl
  have hvval : s.mem (a + 2) ^^^
      ((expansionOffset p.U (s.mem a + 2 * s.mem (a + 1)) + total) % p.U) / (p.U / 2) =
      bitNat (expansionVoteBit p left right mask side j) := by
    rw [htheta, houtcome, expansionOffset_msb p hb, ← bitNat_xor, hsum]
    rfl
  refine ⟨?_, ?_⟩
  · change Fits w (a + 2) ∧ Fits w 9 ∧ Fits w (2 * s.mem (a + 1)) ∧
      Fits w (s.mem a + 2 * s.mem (a + 1)) ∧ s.mem a + 2 * s.mem (a + 1) ≤ 5 ∧
      0 < p.U / 2 ∧ Fits w (expansionOffset p.U (s.mem a + 2 * s.mem (a + 1)) +
        (Memory.spec 0).clientResult s (digitSumProg d)) ∧
      Fits w (s.mem (a + 2) ^^^
        ((expansionOffset p.U (s.mem a + 2 * s.mem (a + 1)) +
          (Memory.spec 0).clientResult s (digitSumProg d)) % p.U) / (p.U / 2)) ∧ DigitSumSafe w d s
    have hb₁ : s.mem (a + 1) ≤ 1 := by rw [hr 1 (by decide)]; cases lane.word[1]?.getD false <;> decide
    rw [hf, hvval, htheta]
    have hres : Fits w (bitNat (expansionVoteBit p left right mask side j)) := by
      apply haddr.of_le
      cases expansionVoteBit p left right mask side j <;> simp [bitNat]
    exact ⟨haddr.of_le (by omega), haddr.of_le (by omega), haddr.of_le (by omega),
      haddr.of_le (by omega), by omega, hmod, hsc, hres, hsafe⟩
  · rw [show expansionVoteProg (expansionVoteArgs p mask side j.val) = expansionVoteProg args from rfl, hv]
    refine Memory.FramedTriple.read_bind (show a < s.frontier by omega)
      (Memory.FramedTriple.read_bind (show a + 1 < s.frontier by omega)
        (Memory.FramedTriple.read_bind (show a + 2 < s.frontier by omega) ?_))
    refine Memory.FramedTriple.call_eq (c₂ := 0) hprog subset_rfl ?_
    exact Memory.FramedTriple.pure ⟨hvval, rfl⟩

end LevelledHE.Lib.GRead

end
