module

public import LevelledHE.Statements.thm_se_security_quant
import LevelledHE.Lib.SESecurity.Quantitative
import LevelledHE.Lib.SESecurity.Threshold
import LevelledHE.Proofs.lem_se_ideal
import LevelledHE.Proofs.lem_se_hybrid_step
import LevelledHE.Proofs.lem_se_instance
import LevelledHE.Proofs.lem_se_tests
import LevelledHE.Proofs.lem_se_uniform_sampler

@[expose] public section

namespace LevelledHE

theorem thm_se_security_quant : Statements.thm_se_security_quant :=
  ⟨fun ε h0 h1 => Lib.SESecurity.hardness_margin_eventually_iff lem_se_instance ε h0 h1,
   Lib.SESecurity.exists_quantitative_reduction lem_se_ideal lem_se_hybrid_step
     lem_se_instance lem_se_tests lem_se_uniform_sampler⟩

end LevelledHE

end
