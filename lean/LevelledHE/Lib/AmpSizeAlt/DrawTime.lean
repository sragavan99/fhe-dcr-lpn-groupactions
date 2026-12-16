module

public import LevelledHE.Lib.AmpSize.Program
public import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-! Strict polynomial-time samplers for the amplifier's numerical draws. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.AmpSize

/-- The capped scalar sampler uses a binary bound and a unary retry budget. -/
theorem isPPTOn_cappedIndex {α : Type} {input : α ↪ List Bool} {bound attempts : α → ℕ}
    (hbound : ComputableInPolyTime bound input encNat)
    (hattempts : ComputableInPolyTime attempts input encUnary) :
    IsPPTOn input encNat (fun a => cappedIndex (bound a) (attempts a)) := by
  exact (isPPTOn_sampleUniformIntervalRetry hbound hattempts).map
    (by polytime : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
      (encSilentOption encNat) encNat)

theorem eval_cappedIndex_eq_cappedField (r attempts : ℕ) [NeZero r] :
    (cappedIndex r attempts).eval = (cappedField r attempts).eval.map ZMod.val := by
  rw [cappedField, ProbComp.eval_map, PMF.map_comp]
  refine (PMF.map_id _).symm.trans (PMF.map_congr_on_support _ _ _ ?_)
  intro i hi
  exact (ZMod.val_natCast_of_lt (mem_support_cappedIndex_lt (NeZero.pos r) hi)).symm

/-- A numeric nonzero draw, with one as the fallback. -/
noncomputable def cappedNonzeroWord (r attempts : ℕ) : ProbComp ℕ :=
  (· + 1) <$> cappedIndex (r - 1) attempts

theorem isPPTOn_cappedNonzeroWord {α : Type} {input : α ↪ List Bool} {r attempts : α → ℕ}
    (hr : ComputableInPolyTime r input encNat)
    (hattempts : ComputableInPolyTime attempts input encUnary) :
    IsPPTOn input encNat (fun a => cappedNonzeroWord (r a) (attempts a)) := by
  have hbound := binary_sub' hr (.const 1)
  exact (isPPTOn_cappedIndex hbound hattempts).map (binary_add' id' (.const 1))

theorem eval_cappedNonzeroWord (r attempts : ℕ) (hr : 2 ≤ r) :
    (cappedNonzeroWord r attempts).eval = (cappedNonzero r attempts hr).eval.map ZMod.val := by
  let _ : NeZero (r - 1) := ⟨by omega⟩
  simp only [cappedNonzeroWord, cappedNonzero, cappedFin, ProbComp.eval_map, PMF.map_comp]
  apply PMF.map_congr_on_support
  intro i hi
  have hi' := mem_support_cappedIndex_lt (show 0 < r - 1 by omega) hi
  have hval : (Fin.ofNat (r - 1) i).val = i := Nat.mod_eq_of_lt hi'
  simp only [Function.comp_apply, nonzeroOfIndex, hval]
  exact (ZMod.val_natCast_of_lt (show i + 1 < r by omega)).symm

/-- A vector encoded as a list of binary residues. -/
noncomputable def cappedVectorWords (r length attempts : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate length (cappedIndex r attempts)

theorem isPPTOn_cappedVectorWords {α : Type} {input : α ↪ List Bool}
    {r length attempts : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hlength : ComputableInPolyTime length input encUnary)
    (hattempts : ComputableInPolyTime attempts input encUnary) :
    IsPPTOn input (encList encNat) (fun a => cappedVectorWords (r a) (length a) (attempts a)) :=
  (isPPTOn_cappedIndex hr hattempts).replicate hlength

theorem eval_cappedVectorWords (r length attempts : ℕ) [NeZero r] :
    (cappedVectorWords r length attempts).eval =
      (cappedVector r length attempts).eval.map (fun v => List.ofFn fun i => (v i).val) :=
  ProbComp.eval_replicateFin_map (eval_cappedIndex_eq_cappedField r attempts) length

/-- A vector of nonzero field draws encoded as a list of binary residues. -/
noncomputable def cappedNonzeroVectorWords (r length attempts : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate length (cappedNonzeroWord r attempts)

theorem isPPTOn_cappedNonzeroVectorWords {α : Type} {input : α ↪ List Bool}
    {r length attempts : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hlength : ComputableInPolyTime length input encUnary)
    (hattempts : ComputableInPolyTime attempts input encUnary) :
    IsPPTOn input (encList encNat)
      (fun a => cappedNonzeroVectorWords (r a) (length a) (attempts a)) :=
  (isPPTOn_cappedNonzeroWord hr hattempts).replicate hlength

theorem eval_cappedNonzeroVectorWords (r length attempts : ℕ) (hr : 2 ≤ r) :
    (cappedNonzeroVectorWords r length attempts).eval =
      (ProbComp.eval (OracleComp.pi fun _ : Fin length => cappedNonzero r attempts hr)).map
        (fun v => List.ofFn fun i => (v i).val) :=
  ProbComp.eval_replicateFin_map (eval_cappedNonzeroWord r attempts hr) length

/-- Independent capped field draws in a rectangular list of rows. -/
noncomputable def cappedMatrixWords (r rows cols attempts : ℕ) : ProbComp (List (List ℕ)) :=
  OracleComp.replicate rows (cappedVectorWords r cols attempts)

theorem isPPTOn_cappedMatrixWords {α : Type} {input : α ↪ List Bool}
    {r rows cols attempts : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hrows : ComputableInPolyTime rows input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hattempts : ComputableInPolyTime attempts input encUnary) :
    IsPPTOn input (encList (encList encNat))
      (fun a => cappedMatrixWords (r a) (rows a) (cols a) (attempts a)) :=
  (isPPTOn_cappedVectorWords hr hcols hattempts).replicate hrows

theorem eval_cappedMatrixWords (r rows cols attempts : ℕ) [NeZero r] :
    (cappedMatrixWords r rows cols attempts).eval =
      (cappedMatrix r rows cols attempts).eval.map
        (fun M => List.ofFn fun i => List.ofFn fun j => (M i j).val) := by
  rw [cappedMatrix, ProbComp.eval_map, PMF.map_comp]
  exact ProbComp.eval_replicateFin_map (eval_cappedVectorWords r cols attempts) rows

/-- Numeric top-up noise with the same hardwired cut-off and interval budget as the amplifier. -/
noncomputable def cappedTopUpWord (r n cutoff : ℕ) : ProbComp ℕ := do
  let replaced ← cutoffCoin n cutoff
  if replaced then cappedIndex r (4 * n) else pure 0

theorem isPPTOn_cappedTopUpWord {α : Type} {input : α ↪ List Bool} {r n cutoff : α → ℕ}
    (hr : ComputableInPolyTime r input encNat) (hn : ComputableInPolyTime n input encUnary)
    (hcutoff : ComputableInPolyTime cutoff input encNat) :
    IsPPTOn input encNat (fun a => cappedTopUpWord (r a) (n a) (cutoff a)) := by
  have hcoin := isPPTOn_cutoffCoin.preprocess (hn.prod hcutoff)
  have hfield := isPPTOn_cappedIndex hr (unary_mul' (.const 4) hn)
  have hbranch := IsPPTOn.cond (snd input encBool) (hfield.preprocess (fst input encBool))
    (ComputableInPolyTime.const 0).isPPTOn
  exact hcoin.bind_with hbranch

theorem eval_cappedTopUpWord (r n cutoff : ℕ) [NeZero r] :
    (cappedTopUpWord r n cutoff).eval = (cappedTopUpNoise r n cutoff).eval.map ZMod.val := by
  simp only [cappedTopUpWord, cappedTopUpNoise, ProbComp.eval_bind, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext b
  cases b
  · simp [ZMod.val_zero]
  · exact eval_cappedIndex_eq_cappedField r (4 * n)

/-- Top-up noise encoded as a list of binary residues. -/
noncomputable def cappedTopUpVectorWords (r n cutoff length : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate length (cappedTopUpWord r n cutoff)

theorem isPPTOn_cappedTopUpVectorWords {α : Type} {input : α ↪ List Bool}
    {r n cutoff length : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hn : ComputableInPolyTime n input encUnary) (hcutoff : ComputableInPolyTime cutoff input encNat)
    (hlength : ComputableInPolyTime length input encUnary) :
    IsPPTOn input (encList encNat)
      (fun a => cappedTopUpVectorWords (r a) (n a) (cutoff a) (length a)) :=
  (isPPTOn_cappedTopUpWord hr hn hcutoff).replicate hlength

theorem eval_cappedTopUpVectorWords (r n cutoff length : ℕ) [NeZero r] :
    (cappedTopUpVectorWords r n cutoff length).eval =
      (cappedTopUpVector r n cutoff length).eval.map (fun v => List.ofFn fun i => (v i).val) :=
  ProbComp.eval_replicateFin_map (eval_cappedTopUpWord r n cutoff) length

end LevelledHE.Lib.AmpSizeAlt

end
