module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Lib.EfficiencyAlt.ParametersRounding
import LevelledHE.Sanity.Params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Polynomial-time certificates for the initial parameter scalars and prime lists. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

/-- The canonical size representing a unary logarithm input, including the input zero. -/
abbrev paramSize (v : ℕ) : ℕ := 2 ^ v - 2

theorem logLam_paramSize (v : ℕ) : logLam (paramSize v) = max 1 v := by
  cases v with
  | zero => decide
  | succ v =>
    rw [max_eq_right (Nat.succ_le_succ (Nat.zero_le v))]
    exact Sanity.Params.logLam_two_pow_sub_two _ (Nat.succ_le_succ (Nat.zero_le v))

private theorem go_eq_take_findIdx (B acc : ℕ) (l : List ℕ) :
    takeUntilProductExceeds.go B acc l =
      l.take ((List.range l.length).findIdx fun i => decide (B < acc * (l.take i).prod)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [takeUntilProductExceeds.go, List.length_cons, List.range_succ_eq_map,
      List.findIdx_cons, List.take_zero, List.prod_nil, mul_one, decide_eq_true_eq]
    split_ifs with h
    · rfl
    · rw [List.findIdx_map, List.take_succ_cons, ih]
      simp only [Function.comp_def, List.take_succ_cons, List.prod_cons, Nat.mul_assoc]
      rfl

private theorem takeUntilProductExceeds_eq_take_findIdx (B : ℕ) (l : List ℕ) :
    takeUntilProductExceeds B l =
      l.take ((List.range l.length).findIdx fun i => decide (B < (l.take i).prod)) := by
  simpa only [takeUntilProductExceeds, one_mul] using go_eq_take_findIdx B 1 l

private theorem unary_range' {α : Type} {enc : α ↪ List Bool} {start count : α → ℕ}
    (hs : ComputableInPolyTime start enc encUnary)
    (hn : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun a => List.range' (start a) (count a)) enc (encList encUnary) := by
  simpa only [List.range'_eq_map_range, Function.comp_def] using mapWith unary_add hs (range.comp hn)

private theorem unary_prefix_product {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} {xs : α → List ℕ}
    (hB : ComputableInPolyTime B enc encNat)
    (hx : ComputableInPolyTime xs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => takeUntilProductExceeds (B a) (xs a)) enc (encList encUnary) := by
  simp only [takeUntilProductExceeds_eq_take_findIdx]
  have hp := fst enc encUnary
  have hi := snd enc encUnary
  have hprod := binary_prod.comp (reencodeList (listTakeWithInput (hx.comp hp) hi) unary_to_binary)
  exact listTakeWithInput hx (findIdxWithInput
    (range.comp ((length_list encUnary).comp hx)) (binary_lt' (hB.comp hp) hprod))

theorem unary_param_t (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).t) encUnary encUnary := by
  simpa only [LevelledSetup.prm, params, logLam_paramSize, Function.comp_def] using
    (unary_ceil_rat_rpow S.theta hθ).comp (unary_max' (const 1) id')

theorem unary_param_Kstar (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Kstar) encUnary encUnary :=
  unary_mul' (const (2 ^ 14)) ((unary_pow 2).comp (unary_param_t S hθ))

theorem unary_param_y (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).y) encUnary encUnary :=
  unary_two_pow_clog_two.comp
    (unary_mul' (const 4096) ((unary_pow 2).comp (unary_param_t S hθ)))

theorem unary_param_T (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).T) encUnary encUnary :=
  unary_mul' (unary_mul' (const 4) (unary_param_t S hθ))
    (unary_sub' (unary_mul' (const 2) (unary_param_y S hθ)) (const 2))

theorem unary_param_y' (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).y') encUnary encUnary :=
  unary_two_pow_clog_two.comp (unary_mul' (const 128) ((unary_pow 2).comp (unary_add' (const 64)
    ((unary_clog_const 2).comp (unary_add' (unary_param_T S hθ) (const 2))))))

theorem unary_param_Plist (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Plist) encUnary (encList encUnary) := by
  have hy := unary_param_y S hθ
  have ht := unary_param_t S hθ
  have hwidth := unary_mul' (const 4) ht
  have hlog := (unary_clog_const 2).comp (unary_add' (unary_param_Kstar S hθ) (const 1))
  have hB := binary_two_pow.comp
    (unary_mul' hwidth (unary_add' hwidth hlog))
  exact unary_prefix_product hB ((filter unary_decide_prime).comp (unary_range' hy hy))

theorem unary_param_Rlist (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Rlist) encUnary (encList encUnary) := by
  have hy := unary_param_y' S hθ
  have hc := unary_sub' (unary_mul' (const 2) hy) (const 3)
  have ht : ComputableInPolyTime (fun r : ℕ => decide (r.Prime ∧ r ≠ 2)) encUnary encBool := by
    exact bool_and' unary_decide_prime (bool_not.comp (unary_decide_eq id' (const 2)))
  have hB : ComputableInPolyTime (fun v => (S.prm (paramSize v)).T) encUnary encNat :=
    unary_to_binary.comp (unary_param_T S hθ)
  have hxs : ComputableInPolyTime (fun v => (List.range' 3 (2 * (S.prm (paramSize v)).y' - 3)).filter
      (fun r => decide (r.Prime ∧ r ≠ 2))) encUnary (encList encUnary) :=
    filterWithInput (unary_range' (const 3) hc) (ht.comp (snd encUnary encUnary))
  exact (unary_prefix_product hB hxs).of_enc_eq fun v => congrArg (encList encUnary)
    (Sanity.Params.Rlist_eq S.alpha S.theta S.delta' (paramSize v))

theorem binary_param_Plist (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Plist) encUnary (encList encNat) :=
  reencodeList (unary_param_Plist S hθ) unary_to_binary

theorem binary_param_Rlist (S : LevelledSetup) (hθ : 0 ≤ S.theta) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).Rlist) encUnary (encList encNat) :=
  reencodeList (unary_param_Rlist S hθ) unary_to_binary

theorem unary_param_nstar (S : LevelledSetup) (hα : 0 ≤ S.alpha) :
    ComputableInPolyTime (fun v => (S.prm (paramSize v)).nstar) encUnary encUnary := by
  have hv := unary_max' (const 1) id'
  simpa only [LevelledSetup.prm, params, logLam_paramSize, Function.comp_def] using
    unary_two_pow_clog_two.comp
      (unary_mul' (const 2) ((unary_ceil_rat_rpow S.alpha hα).comp hv))

private theorem unary_index_plus {base : ℕ → ℕ} {xs : ℕ → List ℕ}
    (hb : ComputableInPolyTime base encUnary encUnary)
    (hx : ComputableInPolyTime xs encUnary (encList encUnary)) :
    ComputableInPolyTime (fun p : ℕ × ℕ => base p.1 + (xs p.1).idxOf p.2)
      (encProd encUnary encUnary) encUnary := by
  have hl := fst encUnary encUnary
  have hr := snd encUnary encUnary
  have hi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.idxOf p.2)
      (encProd (encList encUnary) encUnary) encUnary := ComputableInPolyTime.idxOf encUnary
  exact unary_add' (hb.comp hl) (hi.comp ((hx.comp hl).prod hr))

theorem unary_param_n (S : LevelledSetup) (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (S.prm (paramSize p.1)).n p.2)
      (encProd encUnary encUnary) encUnary := by
  simp only [SchemeParams.n]
  exact unary_index_plus (base := fun v => (S.prm (paramSize v)).nstar)
    (xs := fun v => (S.prm (paramSize v)).Rlist) (unary_param_nstar S hα) (unary_param_Rlist S hθ)

theorem unary_param_d (S : LevelledSetup) (hθ : 0 ≤ S.theta) (hα : 0 ≤ S.alpha) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (S.prm (paramSize p.1)).d p.2)
      (encProd encUnary encUnary) encUnary :=
  unary_add' (unary_mul' (const 4) (unary_param_n S hθ hα)) (const 1)

end LevelledHE.Lib.EfficiencyAlt

end
