module

public import LevelledHE.Lib.EfficiencyAlt.KeyGenTransitionRows
public import LevelledHE.Lib.TransitionParamsAlt.KeyGenTransitionParameters
public import LevelledHE.Lib.Security.MonomialValue
import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! Compute the exponent and produce the ordered matrix and mask blocks and indicator variables. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM
open LevelledHE.Lib.TransitionParamsAlt LevelledHE.Lib.Security LevelledHE.Lib.EfficiencyAlt

/-- One block of indicator variables in coordinate and nonzero-residue order. -/
def transitionVariablesOf (p : TransitionPrime) : List TransitionVariable :=
  (List.range p.2.1).flatMap fun j => (List.range' 1 (p.1 - 1)).map fun a => (p.1, j, a)

/-- The indicator variables for the given ordered list of prime blocks. -/
def transitionVariables (rs : List TransitionPrime) : List TransitionVariable :=
  rs.flatMap transitionVariablesOf

theorem transitionVariables_eq (S : LevelledSetup) (lam : ℕ) :
    transitionVariables (transitionPrimes (S.paramTable lam)) = varTriples (S.tp lam) := by
  rw [transitionPrimes_eq, transitionVariables, List.flatMap_map]
  unfold varTriples
  apply congrArg (fun f => (rList (S.tp lam)).flatMap f)
  funext r
  unfold transitionVariablesOf varTriplesOf LevelledSetup.tp SchemeParams.toTransitionParams
  dsimp only [Function.comp_def]

private theorem polyTime_transitionVariablesOf :
    ComputableInPolyTime transitionVariablesOf encTransitionPrime (encList encTransitionVariable) := by
  let ei := encProd encTransitionPrime encNat
  let el := encProd ei encNat
  have hd : ComputableInPolyTime (fun p : TransitionPrime => p.2.1) encTransitionPrime encUnary :=
    by polytime [encTransitionPrime]
  have hr : ComputableInPolyTime (fun p : TransitionPrime × ℕ => p.1.1 - 1) ei encUnary :=
    by polytime [ei, encTransitionPrime]
  have hp : ComputableInPolyTime (fun q : (TransitionPrime × ℕ) × ℕ => q.1.1.1)
      el encNat := by polytime [el, ei, encTransitionPrime]
  have hj : ComputableInPolyTime (fun q : (TransitionPrime × ℕ) × ℕ => q.1.2)
      el encNat := by polytime [el, ei]
  have htriple : ComputableInPolyTime (fun q : (TransitionPrime × ℕ) × ℕ =>
      (q.1.1.1, q.1.2, 1 + q.2)) el encTransitionVariable :=
    hp.prod (hj.prod (ComputableInPolyTime.binary_add' (.const 1) (.snd ei encNat)))
  have hvals := ComputableInPolyTime.mapWithInput (f := fun p a => (p.1.1, p.2, 1 + a))
    (ComputableInPolyTime.range_binary.comp hr) htriple
  have hlist : ComputableInPolyTime (fun p : TransitionPrime × ℕ =>
      (List.range' 1 (p.1.1 - 1)).map fun a => (p.1.1, p.2, a)) ei (encList encTransitionVariable) := by
    simpa only [List.range'_eq_map_range, List.map_map, Function.comp_def] using hvals
  refine ComputableInPolyTime.flatMapWithInput
    (f := fun p j => (List.range' 1 (p.1 - 1)).map fun a => (p.1, j, a))
    (ComputableInPolyTime.range_binary.comp hd) hlist

theorem polyTime_transitionVariables :
    ComputableInPolyTime transitionVariables (encList encTransitionPrime) (encList encTransitionVariable) :=
  ComputableInPolyTime.flatMapWithInput (f := fun _ p => transitionVariablesOf p)
    ComputableInPolyTime.id'
    (polyTime_transitionVariablesOf.comp (ComputableInPolyTime.snd _ _))

abbrev TransitionRowsInput := ℕ × List ℕ × ℕ × List TransitionPrime

/-- Prime length, per-field mask caps, exponent and the list of prime blocks. -/
abbrev encTransitionRowsInput : TransitionRowsInput ↪ List Bool :=
  encProd encUnary (encProd (encList encNat) (encProd encNat (encList encTransitionPrime)))

/-- Draw the prime blocks independently in order, with each field's own mask cap. -/
noncomputable def drawTransitionRows (p : TransitionRowsInput) : DrawComp (List TransitionRow) :=
  (p.2.2.2.zip p.2.1).mapM fun q =>
    drawTransitionRow (p.1, q.1.1, q.1.2.1, q.1.2.2, q.2, p.2.2.1)

theorem isPPTOn_drawTransitionRows :
    IsPPTOn encTransitionRowsInput (encList encTransitionRow) (fun p => (drawTransitionRows p).run) := by
  let ep := encProd encTransitionPrime encNat
  let ei := encProd encTransitionRowsInput ep
  have hp : ComputableInPolyTime (fun p : TransitionRowsInput × (TransitionPrime × ℕ) =>
      (p.1.1, p.2.1.1, p.2.1.2.1, p.2.1.2.2, p.2.2, p.1.2.2.1)) ei encTransitionRowInput :=
    by polytime [ei, ep, encTransitionRowsInput, encTransitionRowInput, encTransitionPrime]
  have hprimes : ComputableInPolyTime (fun p : TransitionRowsInput => p.2.2.2)
      encTransitionRowsInput (encList encTransitionPrime) := by polytime [encTransitionRowsInput]
  have hweights : ComputableInPolyTime (fun p : TransitionRowsInput => p.2.1)
      encTransitionRowsInput (encList encNat) := by polytime [encTransitionRowsInput]
  have hlist := (ComputableInPolyTime.zip encTransitionPrime encNat).comp (hprimes.prod hweights)
  refine (IsPPTOn.mapMWith (program := fun p q =>
      (drawTransitionRow (p.1, q.1.1, q.1.2.1, q.1.2.2, q.2, p.2.2.1)).run)
    ((isPPTOn_drawTransitionRow isPPTOn_drawNoise).preprocess hp) hlist).congr fun p => ?_
  rw [drawTransitionRows, drawRun_mapM]
  rfl

end LevelledHE.Lib.Efficiency

end
