module

public import LevelledHE.Lib.AmpSize.TimedPhases
public import LevelledHE.Lib.AmpSizeAlt.AdvisedCall
public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-! Prepare one supported prefix query and call the fixed adversary at its actual clock. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSizeAlt

/-- The adversary's size index and advice passed unchanged through the amplifier. -/
abbrev AdvContext := ℕ × List Bool

abbrev encAdvContext : AdvContext ↪ List Bool := encProd encUnary encBits

/-- The prefix matrix and the prefix labels in the amplifier's internal residue encoding. -/
abbrev PrefixWords := KernelRows × List ℕ

abbrev encPrefixWords : PrefixWords ↪ List Bool := encProd encKernelRows encKernelRow

/-- Convert the integer residues to the signed-integer format of the frozen prefix encoding. -/
def prefixWord (p : PrefixWords) : List Bool :=
  encProd (encList (encList encIntBin)) (encList encIntBin)
    (p.1.map (List.map (fun x : ℕ => (x : ℤ))), p.2.map (fun x : ℕ => (x : ℤ)))

theorem prefixWord_eq_encPrefixInput {r d₀ d : ℕ} [NeZero r]
    (B : Matrix (Fin d₀) (Fin d) (ZMod r)) (y : Fin d₀ → ZMod r) :
    prefixWord (kernelMatrixWords B, kernelRowWord y) = encPrefixInput r d₀ d (B, y) := by
  change prefixWord (kernelMatrixWords B, kernelRowWord y) =
    encProd (encZModMatrix d₀ d r) (encZModVec d₀ r) (B, y)
  simp only [prefixWord, encProd_apply, encZModMatrix, encZModVec, Function.Embedding.coeFn_mk, kernelMatrixWords,
    kernelRowWord, List.map_ofFn, Function.comp_def, ZMod.cast_eq_val]

theorem computableInPolyTime_prefixWord : ComputableInPolyTime prefixWord encPrefixWords encBits := by
  have hmat : ComputableInPolyTime (fun p : PrefixWords => p.1.map (List.map (fun x : ℕ => (x : ℤ))))
      encPrefixWords (encList (encList encIntBin)) := by polytime
  have hvec : ComputableInPolyTime (fun p : PrefixWords => p.2.map (fun x : ℕ => (x : ℤ)))
      encPrefixWords (encList encIntBin) := by polytime
  exact (hmat.prod hvec).of_enc_eq fun _ => rfl

/-- Arrange the prefix request and the retained adversary input in advised-test order. -/
def advisedPrefixInput (p : PrefixWords × AdvContext) : AdvContext × List Bool :=
  (p.2, prefixWord p.1)

/-- Run the adversary on a numerically represented prefix request. -/
def callPrefixWords (A : AdvisedTest) (p : PrefixWords × AdvContext) : ProbComp Bool :=
  A.run (advisedPrefixInput p)

theorem callPrefixWords_eq {r n k : ℕ} [NeZero r] (A : AdvisedTest) (a : List Bool)
    (B : Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r)) (y : Fin (2 * n + 1) → ZMod r) :
    callPrefixWords A ((kernelMatrixWords B, kernelRowWord y), (k, a)) =
      prefixProgram A r n k a B y := by
  unfold callPrefixWords advisedPrefixInput prefixProgram AdvisedTest.atSize
  rw [prefixWord_eq_encPrefixInput]

private theorem exists_inO_advisedPrefixInput :
    ∃ d, ComputableInO advisedPrefixInput (encProd encPrefixWords encAdvContext) encAdvisedInput
      (fun p => ((encPrefixWords p.1).length + 1) ^ d + (encAdvContext p.2).length)
      (fun p => ((encPrefixWords p.1).length + 1) ^ d + (encAdvContext p.2).length) := by
  obtain ⟨T, S, hT, hS, h⟩ := computableInPolyTime_prefixWord.exists_computableInO
  obtain ⟨ct, dt, ht⟩ := hT.exists_le
  obtain ⟨cs, ds, hs⟩ := hS.exists_le
  have hsum := (ComputableInO.snd encPrefixWords encAdvContext).prod
    (h.comp (ComputableInO.fstAfterFrame encPrefixWords encAdvContext))
  refine ⟨max (max dt ds) 1, hsum.weaken ?_ ?_⟩
  · refine ⟨ct + 4, fun p => ?_⟩
    let x := (encPrefixWords p.1).length
    let y := (encAdvContext p.2).length
    let z := (x + 1) ^ max (max dt ds) 1
    have he : dt ≤ max (max dt ds) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
    have hl : 1 ≤ max (max dt ds) 1 := le_max_right _ _
    have hp := Nat.pow_le_pow_right (Nat.succ_pos (encPrefixWords p.1).length) he
    have hlin := Nat.pow_le_pow_right (Nat.succ_pos (encPrefixWords p.1).length) hl
    have hbound : T p.1 ≤ ct * z := (ht p.1).trans (Nat.mul_le_mul_left ct hp)
    have hz : x + 1 ≤ z := by simpa only [pow_one] using hlin
    have hy := Nat.le_mul_of_pos_left y (show 0 < ct + 4 by omega)
    change ((encProd encPrefixWords encAdvContext) p).length + (x + T p.1) ≤ (ct + 4) * (z + y + 1)
    rw [Cslib.Encoding.length_encProd]
    change 2 * x + 1 + y + (x + T p.1) ≤ (ct + 4) * (z + y + 1)
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul ct 4 z]
    omega
  · refine ⟨cs + 4, fun p => ?_⟩
    let x := (encPrefixWords p.1).length
    let y := (encAdvContext p.2).length
    let z := (x + 1) ^ max (max dt ds) 1
    have he : ds ≤ max (max dt ds) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hl : 1 ≤ max (max dt ds) 1 := le_max_right _ _
    have hp := Nat.pow_le_pow_right (Nat.succ_pos (encPrefixWords p.1).length) he
    have hlin := Nat.pow_le_pow_right (Nat.succ_pos (encPrefixWords p.1).length) hl
    have hbound : S p.1 ≤ cs * z := (hs p.1).trans (Nat.mul_le_mul_left cs hp)
    have hz : x + 1 ≤ z := by simpa only [pow_one] using hlin
    have hy := Nat.le_mul_of_pos_left y (show 0 < cs + 4 by omega)
    change ((encProd encPrefixWords encAdvContext) p).length + (x + S p.1) ≤ (cs + 4) * (z + y + 1)
    rw [Cslib.Encoding.length_encProd]
    change 2 * x + 1 + y + (x + S p.1) ≤ (cs + 4) * (z + y + 1)
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul cs 4 z]
    omega

/-- The adversary call is charged at its actual schedule, plus polynomial preparation in the prefix
request size and linear copying of the retained adversary input. -/
theorem exists_tidy_callPrefixWords (A : AdvisedTest) :
    ∃ c d, ComputesTidilyInTimeOn (Operation := Empty) (encProd encPrefixWords encAdvContext) encBool
      (fun p => c * (A.time (advisedPrefixInput p) + ((encPrefixWords p.1).length + 1) ^ d +
        (encAdvContext p.2).length + 1)) (fun p => ProbOracleComp.sample (callPrefixWords A p)) := by
  obtain ⟨d, hprep⟩ := exists_inO_advisedPrefixInput
  obtain ⟨cl, hcl⟩ := hprep.length_le_time
  obtain ⟨ca, ha⟩ := exists_computesTidily_adv_test A
  obtain ⟨c, hc⟩ := exists_tidy_preprocess_inO ha hprep
  refine ⟨c * (ca * (cl + 2) + 1), d, hc.mono fun p => ?_⟩
  let L := ((encPrefixWords p.1).length + 1) ^ d + (encAdvContext p.2).length + 1
  let steps := A.time (advisedPrefixInput p)
  have hlen : (encAdvisedInput (advisedPrefixInput p)).length ≤ cl * L := hcl p
  have hl : 1 ≤ L := by dsimp only [L]; omega
  have h₁ : steps + (encAdvisedInput (advisedPrefixInput p)).length + 1 ≤ (cl + 2) * (steps + L) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.two_mul]
    have hmul := Nat.zero_le (cl * steps)
    omega
  have h₂ := Nat.add_le_add (Nat.mul_le_mul_left ca h₁) (show L ≤ steps + L by omega)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left c
  calc
    _ = ca * (steps + (encAdvisedInput (advisedPrefixInput p)).length + 1) + L := by
      dsimp only [steps, L]
      ring
    _ ≤ ca * ((cl + 2) * (steps + L)) + (steps + L) := h₂
    _ = _ := by ring

end LevelledHE.Lib.AmpSize

end
