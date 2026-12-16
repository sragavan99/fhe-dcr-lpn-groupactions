module

public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTimeStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-! The modular kernel-basis fold, followed by transposition and row selection for a trial. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.ZModLinAlg

abbrev KernelInput := (ℕ × ℕ) × KernelRows
abbrev encKernelInput : KernelInput ↪ List Bool :=
  encProd (encProd encNat encUnary) encKernelRows

def identityKernelRows (d : ℕ) : KernelRows :=
  (List.range d).map fun i => (List.range d).map fun j => if i = j then 1 else 0

def kernelBasisMod (r d : ℕ) (rows : KernelRows) : KernelRows :=
  rows.foldl (fun N a => kernelStepMod r a N) (identityKernelRows d)

def transposeKernelRows (n d : ℕ) (rows : KernelRows) : KernelRows :=
  (List.range n).map fun j => (List.range d).map fun i => (rows.getD i []).getD j 0

def selectKernelRows (n : ℕ) (N : KernelRows) : KernelRows :=
  let rows := N.filter fun row => row.any (· != 0)
  if rows.length = 3 * n + 1 then rows else List.replicate (3 * n + 1) (List.replicate (4 * n + 1) 0)

/-- Left-kernel basis of a trial with row-major numeric input of shape `(4*n+1) × n`. -/
def trialLeftKernelBasisWords (r n : ℕ) (rows : KernelRows) : KernelRows :=
  selectKernelRows n (kernelBasisMod r (4 * n + 1) (transposeKernelRows n (4 * n + 1) rows))

private def BasisBound (r d : ℕ) (N : KernelRows) : Prop :=
  N.length = d ∧ ∀ row ∈ N, row.length = d ∧ ∀ v ∈ row, v ≤ max r 1

private theorem basisBound_id (r d : ℕ) : BasisBound r d (identityKernelRows d) := by
  refine ⟨by simp [identityKernelRows], fun row hrow => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hrow
  refine ⟨by simp, fun v hv => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
  split_ifs
  · exact Nat.le_max_right _ _
  · exact Nat.zero_le _

private theorem basisBound_step {r d : ℕ} (a : List ℕ) {N : KernelRows}
    (hN : BasisBound r d N) : BasisBound r d (kernelStepMod r a N) := by
  let b := kernelRowValues r a N
  have hb : b.length = N.length := by simp [b, kernelRowValues]
  unfold kernelStepMod
  change BasisBound r d (match kernelPivot b with
    | none => N
    | some j => kernelUpdateWord r N b j)
  split
  · exact hN
  next j hj =>
    have hj' : j < N.length := by
      rw [← hb]
      rw [kernelPivot] at hj
      exact List.mem_range.mp (List.mem_of_find?_eq_some hj)
    refine ⟨by simp [kernelUpdateWord, hN.1], ?_⟩
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi' := List.mem_range.mp hi
    have hiRow := hN.2 N[i] (List.getElem_mem hi')
    have hjRow := hN.2 N[j] (List.getElem_mem hj')
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
    refine ⟨by simp only [subScaledMod_length, hiRow.1, hjRow.1, min_self], ?_⟩
    intro v hv
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact hiRow.2 v (subScaledMod_zero_mem _ _ _ hv)
    · exact (subScaledMod_mem_lt hr _ _ _ hv).le.trans (Nat.le_max_left _ _)

private theorem length_encList_le_bound {α : Type} (enc : α ↪ List Bool) (l : List α)
    {B : ℕ} (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [Turing.MultiTapeTM.length_encList]
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add hxs (by omega : 2 * (enc x).length + 1 ≤ 2 * B + 1)

private theorem basisBound_encodedLength {r d L : ℕ} {N : KernelRows}
    (hN : BasisBound r d N) (hd : d ≤ L) (hr : (encNat r).length ≤ L) :
    (encKernelRows N).length ≤ 7 * (L + 1) ^ 3 := by
  have hv : ∀ v ≤ max r 1, (encNat v).length ≤ L + 1 := by
    intro v h
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · have hlen : (encNat v).length ≤ (encNat (max 0 1)).length :=
        length_encNat_mono h
      exact hlen.trans (by change 1 ≤ L + 1; omega)
    · rw [max_eq_left (by omega)] at h
      exact (length_encNat_mono h).trans (by omega)
  have hrow : ∀ row ∈ N, (encKernelRow row).length ≤ 3 * (L + 1) ^ 2 := by
    intro row hrow
    obtain ⟨hlen, hvals⟩ := hN.2 row hrow
    have hs := length_encList_le_bound encNat row (fun v h => hv v (hvals v h))
    rw [hlen] at hs
    exact hs.trans (calc
      d * (2 * (L + 1) + 1) ≤ L * (2 * (L + 1) + 1) := Nat.mul_le_mul_right _ hd
      _ ≤ 3 * (L + 1) ^ 2 := by nlinarith)
  have hs := length_encList_le_bound encKernelRow N hrow
  rw [hN.1] at hs
  refine hs.trans ?_
  calc
    d * (2 * (3 * (L + 1) ^ 2) + 1) ≤ (L + 1) * (7 * (L + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    _ = 7 * (L + 1) ^ 3 := by ring

/-- The modular elimination loop has a polynomial-time machine for arbitrary dimensions. -/
theorem computableInPolyTime_kernelBasisMod :
    ComputableInPolyTime (fun x : KernelInput => kernelBasisMod x.1.1 x.1.2 x.2)
      encKernelInput encKernelRows := by
  have hpar := (fst (encProd encNat encUnary) encKernelRows).fst'
  have hlist := snd (encProd encNat encUnary) encKernelRows
  have hinit : ComputableInPolyTime (fun x : KernelInput => identityKernelRows x.1.2)
      encKernelInput encKernelRows := by
    polytime [identityKernelRows]
  refine (foldlWith_spec (step := fun r N a => kernelStepMod r a N) hpar hlist hinit
    computableInPolyTime_kernelStepMod (fun x _ N => BasisBound x.1.1 x.1.2 N)
    (fun x => basisBound_id x.1.1 x.1.2) (fun _ _ _ a _ h => basisBound_step a h)
    (size := fun x => 7 * ((encKernelInput x).length + 1) ^ 3)
    (PolyBounded.of_forall_le 7 3 fun _ => le_rfl) (fun x _ _ _ h => ?_)).1
  apply basisBound_encodedLength h
  · have hlen : (encUnary x.1.2).length ≤ (encProd encNat encUnary x.1).length :=
      length_le_encProd_right encNat encUnary x.1
    rw [encUnary_apply, List.length_replicate] at hlen
    exact hlen.trans (length_le_encProd_left (encProd encNat encUnary) encKernelRows x)
  · exact (length_le_encProd_left encNat encUnary x.1).trans
      (length_le_encProd_left (encProd encNat encUnary) encKernelRows x)

/-- The complete numeric kernel computation is uniformly polynomial-time in the encoded input. -/
theorem computableInPolyTime_trialLeftKernelBasisWords :
    ComputableInPolyTime (fun x : KernelInput => trialLeftKernelBasisWords x.1.1 x.1.2 x.2)
      encKernelInput encKernelRows := by
  have htranspose : ComputableInPolyTime
      (fun x : KernelInput => transposeKernelRows x.1.2 (4 * x.1.2 + 1) x.2)
      encKernelInput encKernelRows := by
    polytime [transposeKernelRows]
  have hkernel : ComputableInPolyTime
      (fun x : KernelInput =>
        kernelBasisMod x.1.1 (4 * x.1.2 + 1) (transposeKernelRows x.1.2 (4 * x.1.2 + 1) x.2))
      encKernelInput encKernelRows :=
    computableInPolyTime_kernelBasisMod.comp (g := fun x : KernelInput => ((x.1.1, 4 * x.1.2 + 1),
      transposeKernelRows x.1.2 (4 * x.1.2 + 1) x.2)) (by polytime)
  have hfilter : ComputableInPolyTime (fun x : KernelRows => x.filter fun row => row.any (· != 0))
      encKernelRows encKernelRows := by
    polytime
  have hselect :
      ComputableInPolyTime (fun x : ℕ × KernelRows => selectKernelRows x.1 x.2)
        (encProd encUnary encKernelRows) encKernelRows := by
    have _ := hfilter.comp (snd encUnary encKernelRows)
    polytime [selectKernelRows]
  exact hselect.comp (((fst (encProd encNat encUnary) encKernelRows).snd').prod hkernel)

end LevelledHE.Lib.AmpSizeAlt

end
