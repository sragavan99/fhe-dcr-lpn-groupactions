module

public import LevelledHE.Lib.GRead.TableCoupling
import CslibFrontier.Probability.PMF.Uniform

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.Probability
open scoped ENNReal

private theorem uniformResidueDraw_eq_fin (prime : ℕ) [NeZero prime] :
    uniformResidueDraw prime = (PMF.uniformOfFintype (Fin prime)).map (fun x => some x.val) := by
  have h : 0 < prime := NeZero.pos _
  have : Nonempty (Finset.range prime : Finset ℕ) := ⟨⟨0, Finset.mem_range.mpr h⟩⟩
  rw [uniformResidueDraw, dite_eq_left h]
  let e : Fin prime ≃ (Finset.range prime : Finset ℕ) :=
    ⟨fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩, fun i => ⟨i.val, Finset.mem_range.mp i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Cslib.Probability.PMF.uniformOfFintype_finset_map_val, ← PMF.uniformOfFintype_map_equiv e,
    PMF.map_comp, PMF.map_comp]
  rfl

private theorem uniformOfFintype_singleton {A : Type} [Fintype A] [Nonempty A]
    [Subsingleton A] (a : A) : PMF.uniformOfFintype A = PMF.pure a := by
  ext b
  have h := Subsingleton.elim b a
  subst b
  rw [PMF.pure_apply_self]
  have h := (PMF.uniformOfFintype A).tsum_coe
  rw [tsum_eq_single a fun b hb => (hb (Subsingleton.elim b a)).elim] at h
  exact h

private theorem repeatedDraws_uniform (prime : ℕ) [NeZero prime] (count : ℕ) :
    repeatedDraws (uniformResidueDraw prime) count =
      (PMF.uniformOfFintype (Fin count → Fin prime)).map (fun row => some (List.ofFn (Fin.val ∘ row))) := by
  induction count with
  | zero =>
    rw [repeatedDraws, uniformOfFintype_singleton (fun i : Fin 0 => i.elim0), PMF.pure_map]
    rfl
  | succ count ih =>
    rw [repeatedDraws, consDraw, ih]
    nth_rw 1 [uniformResidueDraw_eq_fin prime]
    rw [PMF.bind_map]
    conv_rhs => rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext first
    simp only [Function.comp_apply, PMF.map_comp, PMF.pi_uniformOfFintype]
    congr 1
    funext rest
    simp [Function.comp_def, List.ofFn_succ]

/-- One uniform valid residue per table row in the public order. -/
abbrev ResidueTables (primes : List ℕ) :=
  (k : Fin primes.length) → Fin (primes.get k) → Fin (primes.get k)

/-- Serialize the rows in increasing prime and row order. -/
def residueTableRows {primes : List ℕ} (draws : ResidueTables primes) : List (List ℕ) :=
  List.ofFn fun k => List.ofFn (Fin.val ∘ draws k)

theorem residueTableRows_get {primes : List ℕ} (draws : ResidueTables primes)
    (k : Fin primes.length) (y : Fin (primes.get k)) :
    (((residueTableRows draws)[k.val]?.getD [])[y.val]?.getD 0) = (draws k y).val := by
  unfold residueTableRows
  rw [List.getElem?_ofFn, dite_eq_left k.isLt]
  simp only [Option.getD_some]
  rw [List.getElem?_ofFn, dite_eq_left y.isLt]
  rfl

/-- The ideal list-valued law is the serialization of a uniform dependent row array. -/
theorem tableDrawLaw_eq_uniformRows (primes : List ℕ) (hp : ∀ p ∈ primes, 0 < p) :
    letI : ∀ k : Fin primes.length, NeZero (primes.get k) := fun _k => ⟨(hp _ (List.get_mem _ _)).ne'⟩
    tableDrawLaw uniformResidueDraw primes =
      (PMF.uniformOfFintype (ResidueTables primes)).map (some ∘ residueTableRows) := by
  induction primes with
  | nil =>
    let : Nonempty (ResidueTables []) := ⟨fun i => i.elim0⟩
    let : Subsingleton (ResidueTables []) := ⟨fun f g => funext fun i => i.elim0⟩
    rw [tableDrawLaw, uniformOfFintype_singleton (fun i : Fin ([] : List ℕ).length => i.elim0),
      PMF.pure_map]
    rfl
  | cons prime rest ih =>
    let : ∀ k : Fin (prime :: rest).length, NeZero ((prime :: rest).get k) :=
      fun k => ⟨(hp _ (List.get_mem _ _)).ne'⟩
    have : NeZero prime := ⟨(hp prime List.mem_cons_self).ne'⟩
    have hp' : ∀ p ∈ rest, 0 < p := fun p h => hp p (List.mem_cons_of_mem prime h)
    rw [tableDrawLaw, consDraw, repeatedDraws_uniform prime prime, PMF.bind_map, ih hp']
    conv_rhs => rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ_dep, PMF.map_bind]
    apply congrArg (PMF.bind (Cslib.Probability.PMF.uniformOfFintype
      (Fin ((prime :: rest).get 0) → Fin ((prime :: rest).get 0))))
    funext first
    simp only [Function.comp_apply, PMF.map_comp, PMF.pi_uniformOfFintype]
    congr 1
    funext tail
    simp only [Function.comp_def, Option.map_some, residueTableRows, List.ofFn_succ]
    have h₀ := @Fin.cons_zero rest.length (fun k => Fin ((prime :: rest).get k) → Fin ((prime :: rest).get k))
      first tail
    rw [h₀]
    congr 2

/-- Express the ideal lane law as uniformly sampled rows followed by an independent angle. -/
theorem idealLaneLaw_eq_uniformRows (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (ρ : P2.Density (P2.QWord 1)) :
    letI : ∀ k : Fin p.primes.length, NeZero (p.primes.get k) := fun k => ⟨(p.prime_pos k).ne'⟩
    idealLaneLaw p D header ρ =
      (PMF.uniformOfFintype (ResidueTables p.primes)).bind (fun draws =>
        (PMF.uniformOfFintype (Fin 4)).bind (fun theta =>
          (quarterTurnLaw p D ρ theta).map (laneWithRows p D.order header.val (residueTableRows draws) theta))) := by
  have hp : ∀ q ∈ p.primes, 0 < q := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    exact p.prime_pos ⟨i, hi⟩
  unfold idealLaneLaw
  rw [tableDrawLaw_eq_uniformRows p.primes hp, PMF.bind_map]
  rfl

end LevelledHE.Lib.GRead

end
