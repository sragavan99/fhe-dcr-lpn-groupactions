module

public import LevelledHE.Statements.thm_se_levelled
public import LevelledHE.Proofs.lem_se_efficiency
public import LevelledHE.Lib.SELevelled.WrapperSecurity
public import LevelledHE.Lib.SELevelled.WrapperEval
public import LevelledHE.Lib.SECircuit.DecTime
public import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Sanity.Delta

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.SELevelled

private theorem uniform_negligible (P : SE.PrimeSampler) (hP : P.IsUniform) :
    P.NegligibleErrors := by
  obtain ⟨Q, hQ, _, hnegl, _⟩ := lem_se_uniform_sampler.2
  have hδ : P.delta = Q.delta := hP.2.2.1.trans hQ.2.2.1.symm
  have hε : P.epsilon = Q.epsilon := hP.2.2.2.trans hQ.2.2.2.symm
  exact ⟨by simpa only [hδ] using hnegl.1, by simpa only [hε] using hnegl.2⟩

theorem thm_se_levelled : Statements.thm_se_levelled := by
  intro P eps hcoverage hε hε' hddh
  dsimp only
  obtain ⟨p, hp⟩ := lem_se_efficiency P.clock
  have htime := hp P rfl
  refine ⟨raw_correctness_bounds P, (fun lam evk C cs _ hc => eval_width lam evk C cs hc),
    width_one, width_le, ⟨p, htime⟩, (thm_se_levelled_secure P eps hε hε' hddh).1, ?_⟩
  intro hnegl
  have hany := wrapper_anyArityCorrect P hcoverage (hnegl.elim id (uniform_negligible P))
  refine ⟨?_, hany⟩
  exact {
    correct := Sanity.Delta.anyArityCorrect_imp_correct (SE.levelledScheme P) hany
    fixedWidth := wrapper_fixedWidth P
    compact := wrapper_width_polyBounded
    evaluate_length_le := fun n _ keys _ C _ cs _ hc => (wrapper_eval_width P n keys.1 C cs hc).le
    keyGen_ppt := wrapper_keyGen_ppt htime
    encrypt_ppt := wrapper_encrypt_ppt htime.1 Lib.SECircuit.freshEnc_isPPTOn
    evaluate_ppt := wrapper_evaluate_ppt htime
    decrypt_polyTime := Lib.SECircuit.levelledDec_polyTime
    secure := wrapper_secure htime.1 hε hε' hddh hnegl }

end LevelledHE

end
