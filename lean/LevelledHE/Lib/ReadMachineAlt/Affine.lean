module

public import LevelledHE.Defs.LevelledMachines
import LevelledHE.Sanity.Transition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-! # Evaluate a lifted read as an integer affine form -/

@[expose] public section

namespace LevelledHE.Lib.ReadMachineAlt

open Cslib Turing.MultiTapeTM MvPolynomial
open scoped Matrix

abbrev encReadTriple : ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

/-- The data needed to evaluate the affine form of one lifted read. -/
structure ReadAffineData where
  /-- The number of terms in a dot product, including any missing entries read as zero. -/
  width : ℕ
  /-- The modulus of the read. -/
  r : ℕ
  /-- The selected matrix block. -/
  matrix : List (List ℕ)
  /-- The selected label block. -/
  labels : List ℕ
  /-- The read vector. -/
  omega : List ℕ
  /-- The given lift coins. -/
  coins : List ℕ
  /-- The triples indexing the coins of this read. -/
  coinKeys : List (ℕ × ℕ × ℕ)

enc_structure encReadAffineData : ReadAffineData where
  width : encNat,
  r : encNat,
  matrix : (encList (encList encNat)),
  labels : (encList encNat),
  omega : (encList encNat),
  coins : (encList encNat),
  coinKeys : (encList encReadTriple)

private def listDot (size : ℕ) (left : List ℕ) (right : ℕ → ℕ) : ℕ :=
  ((List.range size).map fun i => left.getD i 0 * right i).sum

private theorem listDot_eq_sum_fin (size : ℕ) (left : List ℕ) (right : ℕ → ℕ) :
    listDot size left right = ∑ i : Fin size, left.getD i 0 * right i := by
  rw [listDot, Fin.sum_univ_eq_sum_range fun i => left.getD i 0 * right i,
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

private def centeredReadValue (r x : ℕ) : ℤ :=
  if x % r ≤ r / 2 then (x % r : ℕ) else ((x % r : ℕ) : ℤ) - r

private theorem centeredReadValue_eq (r x : ℕ) :
    centeredReadValue r x = (x : ZMod r).valMinAbs := by
  cases r with
  | zero =>
    simp [centeredReadValue]
    rfl
  | succ r => rw [centeredReadValue, ZMod.valMinAbs_def_pos, ZMod.val_natCast]

/-- Evaluate the centered constant term of a lifted read. -/
@[no_expose] def boundedReadConstant (data : ReadAffineData) (cap : ℕ) : ℤ :=
  centeredReadValue data.r (listDot (min cap data.width) data.omega (fun i => data.labels.getD i 0))

/-- Evaluate the weight of one variable. Variables from a different modulus have weight zero. -/
@[no_expose] def boundedReadWeight (data : ReadAffineData) (cap : ℕ) (v : ℕ × ℕ × ℕ) : ℤ :=
  if v.1 = data.r then
    let col := listDot (min cap data.width) data.omega
      (fun i => (data.matrix.getD i []).getD v.2.1 0)
    let k := ((-(v.2.2 : ℤ) * (col : ℤ)) % (data.r : ℤ)).toNat
    liftCoeff data.r k (data.coins.getD (data.coinKeys.idxOf v) 0 % max data.r 1)
  else 0

/-- Evaluate a lifted read at the Boolean point given by the list of active variables. -/
def boundedReadAffineEval (data : ReadAffineData) (cap : ℕ) (active : List (ℕ × ℕ × ℕ)) : ℤ :=
  boundedReadConstant data cap + (active.map (boundedReadWeight data cap)).sum

/-- Select the read inputs from a transition key. The index convention is the one used by
the frozen total computation, even if the modulus is absent from the parameter list. -/
noncomputable def readAffineData (π : TransitionParams) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) : ReadAffineData :=
  ⟨4 * π.t, r, d.A.getD ((rList π).idxOf r) [], d.y.getD ((rList π).idxOf r) [],
    omega, coins, varTriplesOf π r⟩

private theorem boundedReadConstant_eq (π : TransitionParams) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) {cap : ℕ} (hcap : 4 * π.t ≤ cap) :
    boundedReadConstant (readAffineData π d r omega coins) cap =
      (((fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) ⬝ᵥ (d.toPublic π).y r).valMinAbs) := by
  have hdot : (listDot (4 * π.t) omega (fun i =>
      (d.y.getD ((rList π).idxOf r) []).getD i 0) : ZMod r) =
      (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) ⬝ᵥ (d.toPublic π).y r := by
    simp only [listDot_eq_sum_fin, Nat.cast_sum, Nat.cast_mul, dotProduct, TransitionData.toPublic]
  simpa only [boundedReadConstant, readAffineData, Nat.min_eq_right hcap, centeredReadValue_eq]
    using congrArg ZMod.valMinAbs hdot

private theorem boundedReadWeight_eq (π : TransitionParams) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) {cap : ℕ} (hcap : 4 * π.t ≤ cap) (v : Var π) :
    boundedReadWeight (readAffineData π d r omega coins) cap v.val =
      if h : v.r = r then
        liftCoeff r (kappa (d.toPublic π) r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) v h)
          (readCoinsOf π r coins v)
      else 0 := by
  by_cases hv : v.r = r
  · subst r
    have hrr : 0 < v.r := by
      have hmem := (TransitionParams.mem_varSet.mp v.2).2.2
      exact hmem.1.trans hmem.2
    let : NeZero v.r := ⟨hrr.ne'⟩
    let col := listDot (4 * π.t) omega
      (fun i => ((d.A.getD ((rList π).idxOf v.r) []).getD i []).getD v.j 0)
    have hcol : (col : ZMod v.r) = (((d.toPublic π).A v.r)ᵀ *ᵥ
        (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod v.r))) v.jFin := by
      simp only [col, listDot_eq_sum_fin, Nat.cast_sum, Nat.cast_mul,
        Matrix.mulVec, Matrix.transpose_apply, dotProduct, TransitionData.toPublic, Matrix.of_apply]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hκ : ((-(v.a : ℤ) * (col : ℤ)) % (v.r : ℤ)).toNat =
        kappa (d.toPublic π) v.r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod v.r)) v rfl := by
      have h := ZMod.val_intCast (n := v.r) (-(v.a : ℤ) * (col : ℤ))
      have h' := congrArg Int.toNat h
      push_cast at h'
      rw [hcol] at h'
      simpa only [kappa, Int.toNat_natCast] using h'.symm
    simp only [boundedReadWeight, readAffineData, show v.val.1 = v.r from rfl, ite_true,
      Nat.min_eq_right hcap, dite_eq_left rfl, readCoinsOf, Fin.val_mk]
    change liftCoeff v.r (((-(v.a : ℤ) * (col : ℤ)) % (v.r : ℤ)).toNat) _ = _
    rw [hκ]
  · simp only [boundedReadWeight, readAffineData, show v.val.1 = v.r from rfl, hv, ite_false,
      dite_false]

private theorem boolEval_liftedRead_indicatorPoint (π : TransitionParams) (d : TransitionData)
    (r : ℕ) (omega coins : List ℕ) (I : Finset (Var π)) :
    boolEval (indicatorPoint I)
        (liftedRead (d.toPublic π) r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) (readCoinsOf π r coins)) =
      (((fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) ⬝ᵥ (d.toPublic π).y r).valMinAbs) +
        ∑ v ∈ I, if h : v.r = r then
          liftCoeff r (kappa (d.toPublic π) r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) v h)
            (readCoinsOf π r coins v) else 0 := by
  rw [Sanity.Transition.boolEval_liftedRead]
  congr 1
  let weight (v : Var π) : ℤ := if h : v.r = r then
    liftCoeff r (kappa (d.toPublic π) r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) v h)
      (readCoinsOf π r coins v) else 0
  calc
    _ = ∑ v : Var π, if v ∈ I then weight v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v.r = r <;> by_cases hi : v ∈ I <;> simp [weight, indicatorPoint, hv, hi]
    _ = ∑ v ∈ I, weight v := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The list evaluation is exactly the frozen Boolean evaluation when its dot products fit
the budget and the active list has distinct variables. -/
theorem boundedReadAffineEval_eq (π : TransitionParams) (d : TransitionData) (r : ℕ)
    (omega coins : List ℕ) {cap : ℕ} (hcap : 4 * π.t ≤ cap)
    {active : List (Var π)} (hactive : active.Nodup) :
    boundedReadAffineEval (readAffineData π d r omega coins) cap (active.map Subtype.val) =
      boolEval (indicatorPoint active.toFinset)
        (liftedRead (d.toPublic π) r (fun i : Fin (4 * π.t) => (omega.getD i 0 : ZMod r)) (readCoinsOf π r coins)) := by
  rw [boundedReadAffineEval, boundedReadConstant_eq π d r omega coins hcap, List.map_map,
    ← List.sum_toFinset _ hactive, boolEval_liftedRead_indicatorPoint]
  simp only [Function.comp_apply, boundedReadWeight_eq π d r omega coins hcap]

/-- Lookup at a binary index, capped by the list length before the scan. -/
theorem polytime_binary_listGetD {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.getD p.2 d)
      (encProd (encList enc) encNat) enc := by
  have hp := ComputableInPolyTime.id' (encIn := encProd (encList enc) encNat)
  have hidx := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.length_list' hp.fst') hp.snd'
  refine ((ComputableInPolyTime.listGetD (encA := enc) d).comp
    (hp.fst'.prod hidx)).of_enc_eq (fun p => congrArg enc ?_)
  change p.1.getD p.2 d = p.1.getD (min p.1.length p.2) d
  by_cases h : p.2 ≤ p.1.length
  · rw [Nat.min_eq_right h]
  · have h' : p.1.length ≤ p.2 := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.min_eq_left h', List.getD_eq_default _ _ h', List.getD_eq_default _ _ le_rfl]

private theorem polytime_listDot {α : Type} {ei : α ↪ List Bool}
    {size : α → ℕ} {left : α → List ℕ} {right : α → ℕ → ℕ}
    (hs : ComputableInPolyTime size ei encUnary)
    (hl : ComputableInPolyTime left ei (encList encNat))
    (hr : ComputableInPolyTime (fun p : α × ℕ => right p.1 p.2) (encProd ei encUnary) encNat) :
    ComputableInPolyTime (fun a => listDot (size a) (left a) (right a)) ei encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encProd ei encUnary)
  have hleft := (ComputableInPolyTime.listGetD (encA := encNat) 0).comp
    ((hl.comp hp.fst').prod hp.snd')
  exact ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun a i => (left a).getD i 0 * right a i)
    (ComputableInPolyTime.range.comp hs) (ComputableInPolyTime.binary_mul' hleft hr))

theorem polytime_boundedReadConstant :
    ComputableInPolyTime (fun p : ReadAffineData × ℕ => boundedReadConstant p.1 p.2)
      (encProd encReadAffineData encUnary) encIntBin := by
  let e := encProd encReadAffineData encUnary
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hs := ComputableInPolyTime.binary_min_unary' hp.snd' (encReadAffineData_width_polyTime hp.fst')
  have hr : ComputableInPolyTime
      (fun p : (ReadAffineData × ℕ) × ℕ => p.1.1.labels.getD p.2 0)
      (encProd e encUnary) encNat := by
    have h := ComputableInPolyTime.id' (encIn := encProd e encUnary)
    exact (ComputableInPolyTime.listGetD (encA := encNat) 0).comp
      ((encReadAffineData_labels_polyTime h.fst'.fst').prod h.snd')
  have hd := polytime_listDot (right := fun p i => p.1.labels.getD i 0) hs
    (encReadAffineData_omega_polyTime hp.fst') hr
  let hr := encReadAffineData_r_polyTime hp.fst'
  have hm := ComputableInPolyTime.binary_mod' hd hr
  have hhalf := ComputableInPolyTime.binary_div' hr (ComputableInPolyTime.const 2)
  have hcast := ComputableInPolyTime.intBin_natCast.comp hm
  exact ((ComputableInPolyTime.binary_le' hm hhalf).ite'
    hcast (ComputableInPolyTime.intBin_sub' hcast (ComputableInPolyTime.intBin_natCast.comp hr)))
    |>.of_enc_eq (fun p => by simp [boundedReadConstant, centeredReadValue, Function.comp_apply])

/-- Polynomial-time computation of one affine weight, with the dot-product cap in unary. -/
theorem polytime_boundedReadWeight :
    ComputableInPolyTime (fun p : (ReadAffineData × ℕ) × (ℕ × ℕ × ℕ) =>
      boundedReadWeight p.1.1 p.1.2 p.2)
      (encProd (encProd encReadAffineData encUnary) encReadTriple) encIntBin := by
  let e := encProd (encProd encReadAffineData encUnary) encReadTriple
  have hp := ComputableInPolyTime.id' (encIn := e)
  have hdata := hp.fst'.fst'
  have hr := encReadAffineData_r_polyTime hdata
  have hs := ComputableInPolyTime.binary_min_unary' hp.fst'.snd'
    (encReadAffineData_width_polyTime hdata)
  have hentry : ComputableInPolyTime
      (fun p : ((ReadAffineData × ℕ) × (ℕ × ℕ × ℕ)) × ℕ =>
        (p.1.1.1.matrix.getD p.2 []).getD p.1.2.2.1 0)
      (encProd e encUnary) encNat := by
    have h := ComputableInPolyTime.id' (encIn := encProd e encUnary)
    have hrow := (ComputableInPolyTime.listGetD (encA := encList encNat) []).comp
      ((encReadAffineData_matrix_polyTime h.fst'.fst'.fst').prod h.snd')
    exact (polytime_binary_listGetD encNat 0).comp (hrow.prod h.fst'.snd'.snd'.fst')
  have hd := polytime_listDot (right := fun p i => (p.1.1.matrix.getD i []).getD p.2.2.1 0)
    hs (encReadAffineData_omega_polyTime hdata) hentry
  have ha := ComputableInPolyTime.intBin_neg.comp
    (ComputableInPolyTime.intBin_natCast.comp hp.snd'.snd'.snd')
  have hk := ComputableInPolyTime.intBin_emodNat'
      (ComputableInPolyTime.intBin_mul' ha (ComputableInPolyTime.intBin_natCast.comp hd)) hr
  have hidx := ComputableInPolyTime.idxOfWithInput (encReadAffineData_coinKeys_polyTime hdata)
    hp.snd'
  have hcoin := (ComputableInPolyTime.listGetD (encA := encNat) 0).comp
    ((encReadAffineData_coins_polyTime hdata).prod hidx)
  have hu := ComputableInPolyTime.binary_mod' hcoin
    (ComputableInPolyTime.binary_max' hr (ComputableInPolyTime.const 1))
  have hk' := ComputableInPolyTime.intBin_natCast.comp hk
  have hres := (ComputableInPolyTime.binary_lt' hu hk).ite'
    (ComputableInPolyTime.intBin_sub' hk' (ComputableInPolyTime.intBin_natCast.comp hr)) hk'
  refine ((ComputableInPolyTime.decide_eq' hp.snd'.fst' hr).ite'
    hres (ComputableInPolyTime.const 0)).of_enc_eq (fun p => congrArg encIntBin ?_)
  simp only [boundedReadWeight, liftCoeff, Function.comp_apply, decide_eq_true_eq]

/-- Polynomial-time evaluation of an affine read given its active variables. -/
theorem polytime_boundedReadAffineEval :
    ComputableInPolyTime (fun p : (ReadAffineData × ℕ) × List (ℕ × ℕ × ℕ) =>
      boundedReadAffineEval p.1.1 p.1.2 p.2)
      (encProd (encProd encReadAffineData encUnary) (encList encReadTriple)) encIntBin := by
  let e := encProd (encProd encReadAffineData encUnary) (encList encReadTriple)
  have hp := ComputableInPolyTime.id' (encIn := e)
  have ht : ComputableInPolyTime
      (fun p : ((ReadAffineData × ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        boundedReadWeight p.1.1.1 p.1.1.2 p.2)
      (encProd e encReadTriple) encIntBin := by
    exact polytime_boundedReadWeight.comp
      (ComputableInPolyTime.id'.fst'.fst'.prod ComputableInPolyTime.id'.snd')
  exact ComputableInPolyTime.intBin_add' (polytime_boundedReadConstant.comp hp.fst')
    (ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput
        (f := fun p v => boundedReadWeight p.1.1 p.1.2 v) hp.snd' ht))

end LevelledHE.Lib.ReadMachineAlt

end
