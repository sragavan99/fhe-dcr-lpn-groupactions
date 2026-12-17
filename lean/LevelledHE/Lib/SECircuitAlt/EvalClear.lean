module

public import LevelledHE.Lib.SEClosed.EvalBranches
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

@[expose] public section

namespace LevelledHE.Lib.SECircuitAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The levelled and closed clear branches evaluate the same single-output circuit on the
leading bits of the supplied words, using false for an absent bit or word. -/
theorem clearEval_polyTime :
    ComputableInPolyTime
      (fun a : SEClosed.PackedCircuit × List (List Bool) =>
        [a.1.2.eval SE.schemeInterpretation (fun i => (a.2.getD i []).headD false) 0])
      (encProd SE.encSchemeCircuit (encList encBits)) encBits := by
  have h := id' (encIn := encProd SE.encSchemeCircuit (encList encBits))
  exact SEClosed.clearEvalWord_polyTime.comp ((const 0).prod ((const []).prod h))

end LevelledHE.Lib.SECircuitAlt

end
