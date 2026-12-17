module

public import LevelledHE.Statements.lem_se_efficiency
public import LevelledHE.Proofs.lem_se_param_cost
public import LevelledHE.Lib.SECircuit.DecTime
public import LevelledHE.Lib.SECircuit.EncTime
public import LevelledHE.Lib.SECircuit.EvalPrefix
public import LevelledHE.Lib.SECircuit.KeyGenTime
public import LevelledHE.Lib.SECircuitAlt.EvalClocks
public import LevelledHE.Lib.SEInfraAlt.OrdinaryEval
public import LevelledHE.Lib.SELevelledAlt.EvalCountdown
import LevelledHE.Lib.Efficiency.Timing

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Turing.MultiTapeTM
open Lib.SECircuit Lib.SECircuitAlt Lib.Efficiency

theorem lem_se_efficiency : Statements.lem_se_efficiency := by
  intro samplerClock
  obtain ⟨a, _, ha, _⟩ := lem_se_param_cost
  obtain ⟨b, hb⟩ := levelledKeyGen_timed samplerClock
  obtain ⟨c, hc⟩ := levelledEvalKey_length
  obtain ⟨d, hd⟩ := freshEnc_timed
  obtain ⟨e, he⟩ := levelledDec_timed
  have heval := levelledEval_ppt_of_ordinary
    (Lib.SEInfraAlt.ordinaryEval_ppt_of_iterate Lib.SELevelledAlt.evalStateIterate_ppt)
    Lib.SEInfraAlt.ordinaryEval_law
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := levelledEval_clocks_of_ppt heval
  let q := a + b + c + d + e + f + g
  refine ⟨q, fun P hP => ?_⟩
  refine ⟨detTimedOn_mono ha ?_, timedOn_mono (hb P hP) ?_, ?_,
    timedOn_mono (hd P) ?_, detTimedOn_mono (he P) ?_, timedOn_mono (hf P) ?_,
    timedOn_mono hg ?_, levelledEval_take_prefix⟩
  · intro _ _
    simp only [q, Polynomial.eval_add]
    omega
  · intro _ _
    simp only [q, Polynomial.eval_add]
    omega
  · intro lam L keys hk
    exact (hc P lam L keys hk).trans (Nat.mul_le_mul_left (L + 1) (by
      simp only [q, Polynomial.eval_add]
      omega))
  all_goals
    intro _ _
    simp only [q, Polynomial.eval_add]
    omega

end LevelledHE

end
