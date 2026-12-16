module

public import LevelledHE.Lib.Efficiency.EncryptionMachine
public import LevelledHE.Lib.Efficiency.DictionaryOrder
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Tactic.PolyTime

/-! Evaluate and encrypt a supplied family in dictionary order.
Adapted from the first version’s `Lib/EfficiencyAlt/KeyGenTransitionEncrypt.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionParamsAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open Efficiency (drawRun_mapM)
open LevelledHE.Lib.Security

abbrev TransitionMonomialInput :=
  ℕ × ℕ × List ℕ × List (List ℕ) × List (List TransitionVariable)

/-- Prime length, target modulus, ordered primes, masks and an ordered family of monomials. -/
abbrev encTransitionMonomialInput : TransitionMonomialInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd (encList encNat) (encProd (encList (encList encNat))
    (encList (encList encTransitionVariable)))))

/-- Encrypt the values of a list of monomials in order. -/
noncomputable def drawTransitionMonomials (p : TransitionMonomialInput) : DrawComp (List ℕ) :=
  p.2.2.2.2.mapM fun s =>
    drawEncrypt p.1 p.2.1 (monomialValueList p.2.2.1 p.2.2.2.1 s)

private theorem monomialValue_dictionaryRow (π : TransitionParams) (f : List (List ℕ))
    (I : Finset (Var π)) :
    monomialValueList (rList π) f (Efficiency.dictionaryRow I) = monomialValue π f I := by
  classical
  unfold monomialValueList monomialValue
  apply if_congr ?_ rfl rfl
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have hmem : v.val ∈ Efficiency.dictionaryRow I :=
      Efficiency.mem_dictionaryRow.mpr ⟨v, hv, rfl⟩
    exact beq_iff_eq.mp (h v.val hmem)
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Efficiency.mem_dictionaryRow.mp hv
    exact beq_iff_eq.mpr (h u hu)

/-- The capped draw traverses the public dictionary in its prescribed order. -/
theorem drawTransitionMonomials_eq (π : TransitionParams) (N' : ℕ) (f : List (List ℕ)) :
    drawTransitionMonomials (π.t, N', rList π, f, Efficiency.dictionaryRows π) =
      drawMonomials π N' f := by
  simp only [drawTransitionMonomials, drawMonomials, Efficiency.dictionaryRows, monomialSets,
    List.mapM_map, Function.comp_def, monomialValue_dictionaryRow]

set_option maxHeartbeats 500000 in
theorem isPPTOn_drawTransitionMonomials :
    IsPPTOn encTransitionMonomialInput (encList encNat) (fun p => (drawTransitionMonomials p).run) := by
  let es := encList encTransitionVariable
  let ei := encProd encTransitionMonomialInput es
  have hvalInput : ComputableInPolyTime (fun q : TransitionMonomialInput × List TransitionVariable =>
      (q.1.2.2.1, q.1.2.2.2.1, q.2)) ei encMonomialValueInput :=
    by polytime [ei, es, encTransitionMonomialInput, encMonomialValueInput]
  have hμ := ComputableInPolyTime.intBin_natCast.comp (polyTime_monomialValueList.comp hvalInput)
  have htail : ComputableInPolyTime (fun q : TransitionMonomialInput × List TransitionVariable =>
      (q.1.1, q.1.2.1, (monomialValueList q.1.2.2.1 q.1.2.2.2.1 q.2 : ℤ)))
      ei (encProd encUnary (encProd encNat encIntBin)) := by
    exact (by polytime [ei, encTransitionMonomialInput] :
      ComputableInPolyTime (fun q : TransitionMonomialInput × List TransitionVariable => q.1.1)
        ei encUnary).prod ((by polytime [ei, encTransitionMonomialInput] :
          ComputableInPolyTime (fun q : TransitionMonomialInput × List TransitionVariable => q.1.2.1)
            ei encNat).prod hμ)
  have hlist : ComputableInPolyTime (fun p : TransitionMonomialInput => p.2.2.2.2)
      encTransitionMonomialInput (encList es) := by polytime [encTransitionMonomialInput]
  refine (IsPPTOn.mapMWith (program := fun p s =>
    (drawEncrypt p.1 p.2.1 (monomialValueList p.2.2.1 p.2.2.2.1 s)).run)
    (Efficiency.isPPTOn_drawEncrypt.preprocess htail) hlist).congr fun p => ?_
  rw [drawTransitionMonomials, drawRun_mapM]

end LevelledHE.Lib.TransitionParamsAlt

end
