module

public import LevelledHE.Statements.rem_se_cycle_loop
public import LevelledHE.Lib.SECycle.DirectDegree
public import LevelledHE.Lib.SECycle.LoopWiring
public import LevelledHE.Proofs.lem_se_uniform_sampler

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Lib.SECycle

private noncomputable def widerCycleGame (P : SE.PrimeSampler) (lam : ℕ) (z : Bool) : PMF (List Bool) :=
  let p := SE.params lam
  SE.keyCycleGameWith P lam { p.toTransitionParams with d := directDegree p p.Rlist } (SE.keyCycleChallenge z)

/-- An arbitrary uniform certificate induces the same modulus law, because the
conditioned law depends only on the sampler's procedure. -/
private theorem uniform_cycle_modulus (P : SE.PrimeSampler) (hP : P.IsUniform) (lam : ℕ) (ht : SE.SetupTests lam) :
    let p := SE.params lam
    p.t ∈ P.lengths ∧ P.modulusLaw p.t = (dcrModulusLaw p.t).map (fun factors => some factors.val) := by
  let p := SE.params lam
  obtain ⟨Q, hQ, _, _, hmod, _, htest⟩ := lem_se_uniform_sampler.2
  have hlenQ := (htest lam ht).1
  have hlenP : p.t ∈ P.lengths := (hP.2.1.trans hQ.2.1.symm) ▸ hlenQ
  refine ⟨hlenP, ?_⟩
  rw [← (hmod p.t hlenQ).2.2]
  unfold SE.PrimeSampler.modulusLaw SE.drawModulus
  rw [hP.1.trans hQ.1.symm]

set_option maxHeartbeats 600000 in
/-- The wider game projects by retaining the size-ordered prefix of rows. The two
other encodings in `rem:se-cycle-loop`, s11_closed.tex, are related by fixed wiring. -/
theorem rem_se_cycle_loop : Statements.rem_se_cycle_loop := by
  refine ⟨?_, ?_, ?_, uniform_cycle_modulus, ?_, keyCycle_endian_wiring, keyCycle_dictionary_wiring⟩
  · intro lam p primes hpre
    have hd : p.d ≤ directDegree p primes := seDegree_le_directDegree lam primes hpre
    exact ⟨hd, dictionaryList_take_degree p.toTransitionParams hd⟩
  · intro P lam hp
    let p := SE.params lam
    let π := p.toTransitionParams
    let wide := { π with d := directDegree p p.Rlist }
    have hd : p.d ≤ wide.d := seDegree_le_directDegree lam p.Rlist List.prefix_rfl
    have hJ : p.J ≤ SE.numMonomials wide := by
      have hpre : (SE.dictionaryList π).IsPrefix (SE.dictionaryList wide) :=
        dictionaryList_degree_prefix π (show π.d ≤ wide.d from hd)
      simpa only [length_dictionaryList] using hpre.length_le
    refine ⟨?_, fixedWiring_truncateTableWord (t := p.t) hJ⟩
    intro z
    exact keyCycleGame_map_truncateTable P lam hp hd z
  · intro P h
    change NonuniformlyIndistinguishable (fun lam => widerCycleGame P lam false)
      (fun lam => widerCycleGame P lam true) at h
    exact keyCycleGameWith_truncate_security P (fun lam => (SE.params lam).d)
      (fun lam => directDegree (SE.params lam) (SE.params lam).Rlist)
      (fun lam _ => seDegree_le_directDegree lam (SE.params lam).Rlist List.prefix_rfl)
      (fun _ _ => le_rfl) h
  · intro P hP lam hlam
    have ht := lem_se_tests.2.1 lam hlam
    exact ⟨ht, (uniform_cycle_modulus P hP lam ht).1⟩

end LevelledHE

end
