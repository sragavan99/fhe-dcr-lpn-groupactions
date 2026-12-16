module

public import LevelledHE.Lib.Lanes.KeyEncryption
public import LevelledHE.Lib.Lanes.MaskedSupport
import LevelledHE.Lib.Paillier.Algebra

/-! Validity of supported transition draws, adapted from the first version's
`Lib/Lanes/MonomialSupport.lean` and `Lib/Lanes/TransitionSupport.lean` to the dictionary. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability

private theorem monomialValue_eq_truePoint {π : TransitionParams} {f : List (List ℕ)}
    (hf : ∀ r ∈ π.R, ∀ j : Fin (π.d r), (f.getD ((rList π).idxOf r) []).getD j 0 < r)
    (I : Finset (Var π)) :
    monomialValue π f I = if ∀ v ∈ I, truePoint
      (fun r j => ((f.getD ((rList π).idxOf r) []).getD j 0 : ZMod r)) v then 1 else 0 := by
  classical
  have hpoint (v : Var π) :
      (truePoint (fun r j => ((f.getD ((rList π).idxOf r) []).getD j 0 : ZMod r)) v : Prop) ↔
        (f.getD ((rList π).idxOf v.r) []).getD v.j 0 = v.a := by
    obtain ⟨hr, _, _, ha⟩ := TransitionParams.mem_varSet.mp v.2
    have hv := hf v.r hr v.jFin
    change v.a < v.r at ha
    change (f.getD ((rList π).idxOf v.r) []).getD v.j 0 < v.r at hv
    simp only [truePoint, decide_eq_true_eq, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt ha, Var.jFin]
  simp only [monomialValue, hpoint]

/-- Every supported dictionary ciphertext is a unit with the prescribed plaintext. -/
theorem mem_drawMonomials (samplers : Statements.lem_samplers) (paillier : Statements.lem_paillier)
    {π : TransitionParams} {N' : ℕ} (ht : 64 ≤ π.t) (hN' : IsModulus π.t N')
    {f : List (List ℕ)}
    (hf : ∀ r ∈ π.R, ∀ j : Fin (π.d r), (f.getD ((rList π).idxOf r) []).getD j 0 < r)
    {mons : List ℕ} (hm : mons ∈ (ProbComp.eval (DrawComp.run (drawMonomials π N' f))).support)
    (I : Finset (Var π)) (hI : I ∈ dictionary π) :
    IsUnit (mons.getD ((monomialSets π).idxOf I) 1 : ZMod (N' ^ 2)) ∧
      plaintext N' (mons.getD ((monomialSets π).idxOf I) 1) = if ∀ v ∈ I, truePoint
        (fun r j => ((f.getD ((rList π).idxOf r) []).getD j 0 : ZMod r)) v then 1 else 0 := by
  classical
  let o := fun q : SamplerRequest => ProbComp.eval q.sampler.run
  let xs := monomialSets π
  let draw := fun J => drawEncrypt π.t N' (monomialValue π f J)
  have hmem : I ∈ xs := by
    simpa only [xs, monomialSets, dictionaryList, Finset.mem_sort] using hI
  let j : Fin xs.length := ⟨xs.idxOf I, List.idxOf_lt_length_iff.mpr hmem⟩
  let c := mons.getD j 1
  have hj : xs.get j = I := List.idxOf_get j.isLt
  rw [eval_run_eq_evalWith, drawMonomials] at hm
  have hc : c ∈ ((OracleComp.evalWith o (xs.mapM draw)).map (fun ys => ys.getD j 1)).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨mons, hm, rfl⟩
  rw [evalWith_mapM_getD o xs draw 1 j, hj, ← eval_run_eq_evalWith] at hc
  let m := monomialValue π f I
  obtain ⟨_, ρ, hρ, henc⟩ := mem_drawEncrypt samplers ht hN' m hc
  have ht' : 3 ≤ π.t := by omega
  have hNgt := (Paillier.one_lt_and_odd_of_isModulus ht' hN').1
  let _ : NeZero N' := ⟨(modulus_pos hN').ne'⟩
  have hunit : IsUnit (c : ZMod (N' ^ 2)) := henc.symm ▸ Paillier.isUnit_encrypt (m : ℤ) hρ
  have hp := paillier π.t N' ht' hN'
  have hplain : IsPlaintext N' (hunit.unit : ZMod (N' ^ 2)) (res (m : ℤ) N') := by
    rw [IsUnit.unit_spec, henc]
    exact hp.2.2.2.2.2.2.1 _ _ hρ
  have hmessage := Paillier.plaintext_eq_of_isPlaintext hp.1 hplain
  rw [IsUnit.unit_spec] at hmessage
  have hm_le : m ≤ 1 := by
    simp only [m, monomialValue]
    split <;> omega
  have hres : res (m : ℤ) N' = m := by
    rw [Paillier.res_eq_val, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hm_le.trans_lt hNgt)]
  exact ⟨hunit, hmessage.trans (hres.trans (monomialValue_eq_truePoint hf I))⟩

/-- On valid source and destination moduli, each supported draw has a mask satisfying all three
conditions of the transition key, including the encrypted monomial values. -/
theorem drawTransition_valid (samplers : Statements.lem_samplers) (paillier : Statements.lem_paillier)
    (P : SchemeParams) (hπ : P.toTransitionParams.Admissible) {N N' : ℕ}
    (hN : IsModulus P.t N) (hN' : IsModulus P.t N')
    {d : TransitionData} {f : List (List ℕ)}
    (h : (d, f) ∈ (ProbComp.eval (DrawComp.run (drawTransition P N N'))).support) :
    ∃ mask : Mask P.toTransitionParams,
      (⟨d.toPublic P.toTransitionParams, mask⟩ : TransitionKey P.toTransitionParams).Valid := by
  let π := P.toTransitionParams
  rw [Sanity.Samplers.support_run] at h
  simp only [drawTransition, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨m, hm, mons, hmons, rfl, rfl⟩ := h
  rw [← Sanity.Samplers.support_run] at hm hmons
  have hrow := drawMasked_spec P N N' m.1 m.2.1 m.2.2 mons (fun r hr => (hπ.oddPrime_R r hr).1.pos) hm
  have hf (r : ℕ) (hr : r ∈ π.R) : ∀ j : Fin (π.d r),
      (m.2.1.getD ((rList π).idxOf r) []).getD j 0 < r := (hrow r hr).1
  have hm' := mem_drawMonomials samplers paillier hπ.t_ge hN' hf hmons
  let mask : Mask π := fun r j => ((m.2.1.getD ((rList π).idxOf r) []).getD j 0 : ZMod r)
  exact ⟨mask, hN, hN', fun r hr => (hrow r hr).2.1, fun r hr => (hrow r hr).2.2,
    fun I hI => (hm' I hI).1, fun I hI => (hm' I hI).2⟩

end LevelledHE.Lib.Lanes

end
