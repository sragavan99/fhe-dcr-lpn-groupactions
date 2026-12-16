module

public import LevelledHE.Lib.GRead.ExpansionCore
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Yates

def expansionHeaderBits (h : ExpansionHeader) : ℕ := 2 * h.votes * h.primes * h.bits

def expansionCoreArgs (h : ExpansionHeader) (base : ℕ) : ExpansionCoreArgs :=
  let n := expansionHeaderBits h
  let size := 2 ^ n
  ⟨⟨h, 2 ^ h.bits, base, size⟩, n, base + size⟩

/-- Allocate both work regions using the sizes computed from the input header. -/
def expansionDriverProg (h : ExpansionHeader) : Memory.Prog ℕ := do
  let n := expansionHeaderBits h
  let modulus ← pow2Prog h.bits
  let size ← pow2Prog n
  let base ← Memory.allocDirty size
  let out ← Memory.allocDirty (size + 1)
  expansionCoreProg ⟨⟨h, modulus, base, size⟩, n, out⟩

def ExpansionDriverSafe (w : ℕ) (h : ExpansionHeader) (s : Memory.State) : Prop :=
  let a := expansionCoreArgs h s.frontier
  Fits w 2 ∧ Fits w (2 * h.votes) ∧ Fits w (2 * h.votes * h.primes) ∧ Fits w a.bits ∧
    Fits w a.table.modulus ∧ Fits w (a.output + (a.table.size + 1)) ∧
    ExpansionCoreSafe w a ⟨s.mem, a.output + (a.table.size + 1)⟩

def expansionDriverWork (h : ExpansionHeader) : ℕ :=
  let a := expansionCoreArgs h 0
  h.bits + (a.bits + expansionCoreWork a)

private theorem pow2_result_state {w n : ℕ} (s : Memory.State) (hf : Fits w (2 ^ n)) :
    (Memory.spec 0).clientResult s (pow2Prog n) = 2 ^ n ∧
    (Memory.spec 0).clientState s (pow2Prog n) = s := by
  have hh := (pow2Prog_spec n s hf).2.post
  rwa [clientResult_width, clientState_width] at hh

theorem expansionDriverProg_realizes :
    Realizes .exact expansionDriverProg WordEncoding.encode wordWords ExpansionDriverSafe
      (fun h _ => expansionDriverWork h) := by
  unfold expansionDriverProg expansionHeaderBits
  realize [pow2Prog_realizes, expansionCoreProg_realizes]
  all_goals
    obtain ⟨htwo, hvotes, hprimes, hbits, hmod, halloc, hcore⟩ := h
    first
    | assumption
    | exact (pow2Prog_spec _ _ hmod).1
    | obtain ⟨hm, hs⟩ := pow2_result_state s hmod
      have hsize : Fits w (2 ^ expansionHeaderBits d) :=
        halloc.of_le (show 2 ^ expansionHeaderBits d ≤
          s.frontier + 2 ^ expansionHeaderBits d + (2 ^ expansionHeaderBits d + 1) from
          (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      obtain ⟨hsizeVal, hsizeState⟩ := pow2_result_state s hsize
      dsimp only [expansionHeaderBits] at hsizeVal hsizeState hsize
      simp only [hm, hs, hsizeVal, hsizeState]
      first
      | exact (pow2Prog_spec _ _ hsize).1
      | exact halloc.of_le (by dsimp [expansionCoreArgs, expansionHeaderBits]; omega)
      | exact hcore
      | exact Nat.le_refl _


/-- The packed dimensions and individual exponent fit beneath the full assignment count. -/
theorem gridExpansionLimits (p : Grid) (hb : 1 ≤ p.b) :
    2 * p.c ≤ 2 * p.c * p.r ∧ 2 * p.c * p.r ≤ p.W ∧ p.r + p.uBits ≤ p.W := by
  have hr := grid_r_pos p hb
  have hu := grid_uBits_pos p hb
  have hc : 2 ≤ 2 * p.c := by simp [Grid.c]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_right _ hr
  · exact Nat.le_mul_of_pos_right _ hu
  · calc
      _ ≤ p.r * p.uBits + p.r * p.uBits := Nat.add_le_add
        (Nat.le_mul_of_pos_right _ hu) (Nat.le_mul_of_pos_left _ hr)
      _ = 2 * (p.r * p.uBits) := (two_mul _).symm
      _ ≤ p.W := by
        unfold Grid.W
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hc

set_option maxHeartbeats 750000 in
/-- The full driver fits in a fixed multiple of the truth-table size beyond the input words. -/
theorem expansionDriverProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (w : ℕ)
    (hfit : Fits w ((gateExpansionInput p F left right).length + 6 * 2 ^ p.W + 32)) :
    let s := Memory.State.init (gateExpansionInput p F left right)
    let h := gridExpansionHeader p
    ExpansionDriverSafe w h s ∧
      Memory.FramedTriple w s (expansionDriverProg h) (expansionCoreMemory p + 2) ∅
        (ExpansionOutput w ((gateExpansion p F left right).map gateMonomialMask)) := by
  let input := gateExpansionInput p F left right
  let s := Memory.State.init input
  let base := input.length + 1
  let size := 2 ^ p.W
  let out := base + size
  let t : Memory.State := ⟨s.mem, out + (size + 1)⟩
  let h := gridExpansionHeader p
  have hbase : s.frontier = base := rfl
  have hn : expansionHeaderBits h = p.W := rfl
  have hu := grid_uBits_pos p hb
  have hr := grid_r_pos p hb
  obtain ⟨hcv, hcr, hsum⟩ := gridExpansionLimits p hb
  have hW : p.W ≤ size := Nat.lt_two_pow_self.le
  have hsize : 1 ≤ size := Nat.one_le_two_pow
  have hU : p.U ≤ size := Nat.pow_le_pow_right (by decide) (by omega)
  have hrU : p.r * p.U ≤ size := calc
    _ ≤ 2 ^ p.r * p.U := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (p.r + p.uBits) := (pow_add _ _ _).symm
    _ ≤ size := Nat.pow_le_pow_right (by decide) hsum
  have hbnd : (p.r + 2) * p.U ≤ 3 * size := by
    rw [Nat.add_mul]
    omega
  have hidx : 2 * p.c * p.r * (p.uBits + 1) ≤ 2 * size := by
    rw [Nat.mul_add, Nat.mul_one]
    change p.W + 2 * p.c * p.r ≤ 2 * size
    omega
  change Fits w (input.length + 6 * size + 32) at hfit
  have haddr : Fits w (out + (size + 1)) := by
    apply hfit.of_le
    dsimp only [out, base]
    omega
  obtain ⟨hmod, hpmod⟩ := pow2Prog_spec p.uBits s (hfit.of_le (by omega : p.U ≤ _))
  obtain ⟨hpow, hpsize⟩ := pow2Prog_spec p.W s (hfit.of_le (by omega : size ≤ _))
  obtain ⟨hcore, hpcore⟩ := expansionCoreProg_spec p hb F left right base out w t
    (fun _ _ => rfl) (by rfl) (by rfl) (by change _ ≤ out + (size + 1); omega)
    (haddr.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hsafe : ExpansionDriverSafe w h s := by
    change Fits w 2 ∧ Fits w (2 * p.c) ∧ Fits w (2 * p.c * p.r) ∧ Fits w p.W ∧
      Fits w p.U ∧ Fits w (out + (size + 1)) ∧ ExpansionCoreSafe w (expansionCoreArgs h base) t
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hfit.of_le (by omega), haddr, hcore⟩
  refine ⟨hsafe, ?_⟩
  let S := Set.Ico base (out + 1 + size)
  have hcore' := hpcore.frame_mono (show S ⊆ (∅ : Set ℕ) ∪ Set.Ici s.frontier from
    fun i hi => Or.inr hi.1)
  apply Memory.FramedTriple.drop_fresh
  change Memory.FramedTriple w s (do
    let modulus ← pow2Prog p.uBits
    let sz ← pow2Prog p.W
    let a ← Memory.allocDirty sz
    let o ← Memory.allocDirty (sz + 1)
    expansionCoreProg ⟨⟨h, modulus, a, sz⟩, p.W, o⟩) _ _ _
  have hfirst : Fits w (s.frontier + size) :=
    haddr.of_le (show out ≤ out + (size + 1) from Nat.le_add_right _ _)
  refine (show Memory.FramedTriple w s (do
    let modulus ← pow2Prog p.uBits
    let sz ← pow2Prog p.W
    let a ← Memory.allocDirty sz
    let o ← Memory.allocDirty (sz + 1)
    expansionCoreProg ⟨⟨h, modulus, a, sz⟩, p.W, o⟩)
    (0 + (0 + (expansionCoreMemory p + 1 + 1))) _ _ from ?_).mono (by omega) (fun _ _ h => h)
  refine Memory.FramedTriple.call_eq (c₁ := 0) hpmod (Set.empty_subset _) ?_
  refine Memory.FramedTriple.call_eq (c₁ := 0) hpsize (Set.empty_subset _) ?_
  refine Memory.FramedTriple.allocDirty_bind hfirst ?_
  exact Memory.FramedTriple.allocDirty_bind haddr hcore'

end LevelledHE.Lib.GRead

end
