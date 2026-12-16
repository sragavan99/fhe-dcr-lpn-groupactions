module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.PolyTime

/-! # Using a binary budget to drive a loop with a unary input -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Turing.MultiTapeTM

/-- Materialize a computed budget in unary and pass it to a polynomial-time kernel. The budget
can be larger than any polynomial in the original input bit length. -/
theorem timeAndSpace_with_unary_budget {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {budget : α → ℕ} {kernel : α × ℕ → β}
    (hbudget : ComputableInPolyTime budget encIn encNat)
    (hkernel : ComputableInPolyTime kernel (encProd encIn encUnary) encOut)
    (fallback : β) :
    ∃ c d : ℕ, ComputableInTimeAndSpace (fun a => kernel (a, budget a)) encIn encOut
      (fun a => c * (budget a + 1) * (3 * ((encIn a).length + budget a + 1) + 1) ^ d)
      (fun a => c * (3 * ((encIn a).length + budget a + 1) + 1) ^ d) := by
  let Payload := α × ℕ × ℕ
  let State := Option Payload
  let encPayload : Payload ↪ List Bool := encProd encIn (encProd encNat encUnary)
  let encode : State ↪ List Bool := encSilentOption encPayload
  let init (a : α) : State := some (a, budget a, 0)
  let step (s : State) : State := s.elim none fun p =>
    if p.2.1 = 0 then none else some (p.1, p.2.1 - 1, p.2.2 + 1)
  let finish (s : State) : β := s.elim fallback fun p => kernel (p.1, p.2.2)
  have hinit : ComputableInPolyTime init encIn encode := by
    exact (ComputableInPolyTime.optionSome encPayload).comp (ComputableInPolyTime.id'.prod
      (hbudget.prod (ComputableInPolyTime.const 0)))
  have hstep : ComputableInPolyTime step encode encode := by
    have hp : ComputableInPolyTime (id : Payload → Payload) encPayload encPayload :=
      ComputableInPolyTime.id'
    have hcond := ComputableInPolyTime.decide_eq' hp.snd'.fst' (ComputableInPolyTime.const 0)
    have hsub := ComputableInPolyTime.binary_sub' hp.snd'.fst' (ComputableInPolyTime.const 1)
    have hinc := ComputableInPolyTime.unary_add' hp.snd'.snd' (ComputableInPolyTime.const 1)
    have hsome := (ComputableInPolyTime.optionSome encPayload).comp
      (hp.fst'.prod (hsub.prod hinc))
    have hbranch : ComputableInPolyTime (fun p : Payload =>
        if p.2.1 = 0 then none else some (p.1, p.2.1 - 1, p.2.2 + 1)) encPayload encode := by
      refine (hcond.ite' (ComputableInPolyTime.const none) hsome).of_enc_eq ?_
      intro p
      simp only [decide_eq_true_eq, Function.comp_apply, id_eq, encode]
    exact ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const none) (hbranch.comp ComputableInPolyTime.id'.snd')
  have hfinish : ComputableInPolyTime finish encode encOut := by
    dsimp only [finish, encode]
    apply ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const fallback)
    exact hkernel.comp (ComputableInPolyTime.id'.snd'.fst'.prod
      ComputableInPolyTime.id'.snd'.snd'.snd')
  have hpath (a : α) (j : ℕ) (hj : j ≤ budget a) :
      step^[j] (init a) = some (a, budget a - j, j) := by
    induction j with
    | zero => simp only [init, Function.iterate_zero, id_eq, Nat.sub_zero]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      dsimp only [step, Option.elim]
      rw [ite_eq_right (show budget a - j ≠ 0 by omega),
        show budget a - j - 1 = budget a - (j + 1) by omega]
  let lengthBound (a : α) := 2 * (encIn a).length + 2 * budget a + 3
  have hlength (a : α) (j : ℕ) (hj : j ≤ budget a) :
      (encode (step^[j] (init a))).length ≤ lengthBound a := by
    rw [hpath a j hj]
    change (true :: encProd encIn (encProd encNat encUnary) (a, budget a - j, j)).length ≤
      2 * (encIn a).length + 2 * budget a + 3
    simp only [List.length_cons, length_encProd, length_encNat_eq_size,
      encUnary_apply, List.length_replicate]
    have hsize := Nat.size_le_self (budget a - j)
    omega
  have hnonempty (a : α) (j : ℕ) (hj : j < budget a) :
      encode (step^[j + 1] (init a)) ≠ [] := by
    rw [hpath a (j + 1) (by omega)]
    exact List.cons_ne_nil _ _
  have hdone (a : α) : encode (step^[budget a + 1] (init a)) = [] := by
    rw [Function.iterate_succ_apply', hpath a (budget a) le_rfl]
    simp only [step, Option.elim, Nat.sub_self, ite_true]
    rfl
  obtain ⟨c, d, hmachine⟩ := exists_computableInTimeAndSpace_iterateWhile
    hinit hstep hfinish hlength hnonempty hdone
  have hout : (fun a => finish (step^[budget a] (init a))) = (fun a => kernel (a, budget a)) := by
    funext a
    rw [hpath a (budget a) le_rfl]
    rfl
  rw [hout] at hmachine
  refine ⟨c, d, hmachine.mono (fun a => ?_) (fun a => ?_)⟩
  · apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp only [lengthBound]
    omega
  · apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp only [lengthBound]
    omega

/-- A unary-budget kernel has a polynomial schedule on support whenever the budget and the
original encoding length there are bounded by a polynomial in the size parameter. -/
theorem detTimedOn_with_unary_budget {ι α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {budget : α → ℕ} {kernel : α × ℕ → β} {f : α → β}
    {supported : ι → Set α} (size : α → ℕ)
    (hbudget : ComputableInPolyTime budget encIn encNat)
    (hkernel : ComputableInPolyTime kernel (encProd encIn encUnary) encOut)
    (fallback : β) (hcorrect : ∀ a, kernel (a, budget a) = f a)
    (p : Polynomial ℕ)
    (hlen : ∀ i, ∀ a ∈ supported i, (encIn a).length + budget a ≤ p.eval (size a)) :
    ∃ q : Polynomial ℕ, DetTimedOn encIn encOut f supported (fun _ a => q.eval (size a)) := by
  obtain ⟨c, d, hmachine⟩ := timeAndSpace_with_unary_budget hbudget hkernel fallback
  let q := Polynomial.C c * (p + 1) * (3 * (p + 1) + 1) ^ d
  have hfun : (fun a => kernel (a, budget a)) = f := funext hcorrect
  rw [hfun] at hmachine
  refine ⟨q, _, _, hmachine, fun i a ha => ?_⟩
  have hlen := hlen i a ha
  simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_pow]
  gcongr
  exact (Nat.le_add_left _ _).trans hlen

end LevelledHE.Lib.EfficiencyAlt

end
