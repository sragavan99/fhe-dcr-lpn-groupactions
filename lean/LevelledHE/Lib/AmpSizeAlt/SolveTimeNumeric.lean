module

public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTimeLoop
import CslibFrontier.Tactic.PolyTime

/-! Numeric solver and residual check on row-major prime-field inputs. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM ComputableInPolyTime

/-- Binary modulus, unary number of columns, binary matrix entries, then binary right-hand side. -/
abbrev SolveInput := KernelInput × List ℕ
abbrev encSolveInput : SolveInput ↪ List Bool := encProd encKernelInput encKernelRow

/-- Prepend the right-hand side to the corresponding rows. -/
def augmentSolveRows (A : KernelRows) (y : List ℕ) : KernelRows :=
  (y.zip A).map fun p => p.1 :: p.2

/-- Negate the tail of a kernel row after normalizing its first coordinate to one. -/
def normalizeSolveRow (r d : ℕ) (row : List ℕ) : List ℕ :=
  subScaledMod r (BinaryGcd.modInv (row.getD 0 0) r) (List.replicate d 0) (row.drop 1)

/-- Select and normalize the first kernel row with nonzero first coordinate. -/
def solveFromBasisMod (r d : ℕ) (N : KernelRows) : List ℕ :=
  match kernelPivot (N.map fun row => row.getD 0 0) with
  | none => List.replicate d 0
  | some j => normalizeSolveRow r d (N.getD j [])

/-- The numeric solver using the ordered kernel basis of the augmented matrix. -/
def vecMulSolveMod (r d : ℕ) (A : KernelRows) (y : List ℕ) : List ℕ :=
  solveFromBasisMod r d (kernelBasisMod r (d + 1) (augmentSolveRows A y))

/-- Compute the numeric left-hand side of the system for the proposed solution. -/
def solveResidualMod (r : ℕ) (A : KernelRows) (x : List ℕ) : List ℕ :=
  A.map fun row => dotMod r row x

/-- Return the elimination solution when its residual agrees with the right-hand side. -/
def checkedSolveMod (r d : ℕ) (A : KernelRows) (y : List ℕ) : Option (List ℕ) :=
  let x := vecMulSolveMod r d A y
  if solveResidualMod r A x = y then some x else none

private theorem computableInPolyTime_normalizeSolveRow :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List ℕ => normalizeSolveRow x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encUnary) encKernelRow) encKernelRow := by
  have _ := computableInPolyTime_subScaledMod
  polytime [normalizeSolveRow]

private theorem computableInPolyTime_solveFromBasisMod :
    ComputableInPolyTime (fun x : KernelInput => solveFromBasisMod x.1.1 x.1.2 x.2)
      encKernelInput encKernelRow := by
  have hheads : ComputableInPolyTime (fun x : KernelInput => x.2.map fun row => row.getD 0 0)
      encKernelInput encKernelRow := by
    polytime
  have hzero : ComputableInPolyTime (fun x : KernelInput => List.replicate x.1.2 0)
      encKernelInput encKernelRow := by
    polytime
  have hselect : ComputableInPolyTime
      (fun x : KernelInput × ℕ => normalizeSolveRow x.1.1.1 x.1.1.2 (x.1.2.getD x.2 []))
      (encProd encKernelInput encUnary) encKernelRow := by
    have _ := computableInPolyTime_normalizeSolveRow
    polytime
  refine (optionElimWithInput (computableInPolyTime_kernelPivot.comp hheads) hzero
    (body := fun x j => normalizeSolveRow x.1.1 x.1.2 (x.2.getD j [])) hselect).of_enc_eq
    fun x => ?_
  dsimp only [solveFromBasisMod, Function.comp_apply]
  cases kernelPivot (x.2.map fun row => row.getD 0 0) <;> rfl

/-- The elimination output, before the residual check, is computable in polynomial time. -/
theorem computableInPolyTime_vecMulSolveMod :
    ComputableInPolyTime (fun x : SolveInput => vecMulSolveMod x.1.1.1 x.1.1.2 x.1.2 x.2)
      encSolveInput encKernelRow := by
  have hpre := fst encKernelInput encKernelRow
  have hpar := hpre.fst'
  have hrows : ComputableInPolyTime (fun x : SolveInput => augmentSolveRows x.1.2 x.2)
      encSolveInput encKernelRows := by
    polytime [augmentSolveRows]
  have hdim := unary_add' hpar.snd' (const 1)
  have hbasis := computableInPolyTime_kernelBasisMod.comp ((hpar.fst'.prod hdim).prod hrows)
  exact computableInPolyTime_solveFromBasisMod.comp (hpar.prod hbasis)

private theorem computableInPolyTime_solveResidualMod :
    ComputableInPolyTime (fun p : (ℕ × KernelRows) × List ℕ => solveResidualMod p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encKernelRows) encKernelRow) encKernelRow := by
  have _ := computableInPolyTime_dotMod
  polytime [solveResidualMod]

/-- A uniform deterministic machine implements the checked solver on every numeric input. -/
theorem computableInPolyTime_checkedSolveMod :
    ComputableInPolyTime (fun x : SolveInput => checkedSolveMod x.1.1.1 x.1.1.2 x.1.2 x.2)
      encSolveInput (encSilentOption encKernelRow) := by
  have hpre := fst encKernelInput encKernelRow
  have hy := snd encKernelInput encKernelRow
  have hx := computableInPolyTime_vecMulSolveMod
  have hcheck := computableInPolyTime_solveResidualMod.comp
    ((hpre.fst'.fst'.prod hpre.snd').prod hx)
  have hout : ComputableInPolyTime (fun x : SolveInput =>
      some (vecMulSolveMod x.1.1.1 x.1.1.2 x.1.2 x.2)) encSolveInput
      (encSilentOption encKernelRow) := (optionSome encKernelRow).comp hx
  exact ((hcheck.decide_eq' hy).ite hout (const none)).of_enc_eq (fun x => by
    simp only [checkedSolveMod, decide_eq_true_eq, Function.comp_apply])

end LevelledHE.Lib.AmpSizeAlt

end
