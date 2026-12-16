module

public import LevelledHE.Lib.AmpSizeAlt.KernelBasis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-! One modular elimination step on the numeric encoding of an amplifier kernel basis. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.ZModLinAlg

abbrev KernelRows := List (List ℕ)
abbrev encKernelRow : List ℕ ↪ List Bool := encList encNat
abbrev encKernelRows : KernelRows ↪ List Bool := encList encKernelRow

def dotMod (r : ℕ) (u v : List ℕ) : ℕ :=
  ((u.zip v).map (fun p => p.1 * p.2)).sum % r

def kernelRowValues (r : ℕ) (a : List ℕ) (N : KernelRows) : List ℕ :=
  N.map (dotMod r a)

def kernelPivot (b : List ℕ) : Option ℕ :=
  (List.range b.length).find? fun i => b.getD i 0 != 0

def kernelUpdateWord (r : ℕ) (N : KernelRows) (b : List ℕ) (j : ℕ) : KernelRows :=
  let pivot := N.getD j []
  let inv := BinaryGcd.modInv (b.getD j 0) r
  (List.range N.length).map fun i => subScaledMod r (b.getD i 0 * inv)
    (N.getD i []) pivot

def kernelStepMod (r : ℕ) (a : List ℕ) (N : KernelRows) : KernelRows :=
  let b := kernelRowValues r a N
  match kernelPivot b with
  | none => N
  | some j => kernelUpdateWord r N b j

/-- The modular dot product has a uniform polynomial-time machine. -/
theorem computableInPolyTime_dotMod :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => dotMod x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encKernelRow) encKernelRow) encNat := by
  have hproducts : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List ℕ => (x.1.2.zip x.2).map (fun p => p.1 * p.2))
      (encProd (encProd encNat encKernelRow) encKernelRow) encKernelRow := by
    polytime
  have _ := binary_sum.comp hproducts
  polytime [dotMod]

/-- The first nonzero coordinate is found by a polynomial-time scan. -/
theorem computableInPolyTime_kernelPivot :
    ComputableInPolyTime kernelPivot encKernelRow (encSilentOption encUnary) := by
  polytime [kernelPivot]

private theorem kernelUpdateWord_time :
    ComputableInPolyTime
      (fun x : (ℕ × (KernelRows × List ℕ)) × ℕ =>
        kernelUpdateWord x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd encNat (encProd encKernelRows encKernelRow)) encUnary) encKernelRows := by
  have _ := computableInPolyTime_subScaledMod
  polytime [kernelUpdateWord]

/-- Each elimination step has a uniform polynomial-time machine. -/
theorem computableInPolyTime_kernelStepMod :
    ComputableInPolyTime (fun x : (ℕ × KernelRows) × List ℕ => kernelStepMod x.1.1 x.2 x.1.2)
      (encProd (encProd encNat encKernelRows) encKernelRow) encKernelRows := by
  let encIn := encProd (encProd encNat encKernelRows) encKernelRow
  have hvalues : ComputableInPolyTime
      (fun x : (ℕ × KernelRows) × List ℕ => kernelRowValues x.1.1 x.2 x.1.2)
      encIn encKernelRow := by
    have _ := computableInPolyTime_dotMod
    polytime [kernelRowValues]
  have hnext : ComputableInPolyTime
      (fun x : ((ℕ × KernelRows) × List ℕ) × ℕ =>
        kernelUpdateWord x.1.1.1 x.1.1.2 (kernelRowValues x.1.1.1 x.1.2 x.1.1.2) x.2)
      (encProd encIn encUnary) encKernelRows := by
    have hpre := fst encIn encUnary
    have hargs := hpre.fst'.fst'.prod (hpre.fst'.snd'.prod (hvalues.comp hpre))
    exact kernelUpdateWord_time.comp (hargs.prod (snd encIn encUnary))
  refine (optionElimWithInput (computableInPolyTime_kernelPivot.comp hvalues) (fst _ _).snd'
    (body := fun x j => kernelUpdateWord x.1.1 x.1.2 (kernelRowValues x.1.1 x.2 x.1.2) j)
    hnext).of_enc_eq fun x => ?_
  dsimp only [kernelStepMod, Function.comp_apply]
  cases kernelPivot (kernelRowValues x.1.1 x.2 x.1.2) <;> rfl

end LevelledHE.Lib.AmpSizeAlt

end
