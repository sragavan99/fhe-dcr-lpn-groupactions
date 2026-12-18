module

public import LevelledHE.Lib.SEClosed.Codecs
public import LevelledHE.Lib.SESecurity.SetupSupport
import LevelledHE.Lib.SELevelled.Distribution
import LevelledHE.Proofs.lem_se_pair
import LevelledHE.Proofs.lem_se_samplers

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability SE
open Lib.SESecurity Lib.SELevelled

theorem testsPass_of_tests {lam : ℕ} (ht : SE.SetupTests lam) : SE.paramsTestsPass lam = true := by
  simpa only [SE.paramsTestsPass, decide_eq_true_eq] using ht

private theorem mod_sq_neZero {t N : ℕ} (hN : IsModulus t N) : NeZero (N ^ 2) :=
  ⟨pow_ne_zero _ (pos_of_isModulus hN).ne'⟩

private theorem res_nat_eq_of_lt {a N : ℕ} (ha : a < N) : res (a : ℤ) N = a := by
  unfold res
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg a) (by exact_mod_cast ha), Int.toNat_natCast]

/-- Encryption of the half-turn bit is valid and has the intended decoded bit
for every randomizer, by `lem_se_pair`. -/
theorem correctLane_encryptPair {π : SE.TransitionParams} {N g x : ℕ}
    (hN : SE.IsKeyModulus π N) (hNtwo : 2 ≤ N) (hg : IsUnit (g : ZMod (N ^ 2)))
    (b : Bool) (ρ : ℕ) :
    SE.CorrectLane N x
      (SE.encryptPair N g (SE.publicPower N g x) ((N / 2 * b.toNat : ℕ) : ℤ) ρ) b := by
  let μ := N / 2 * b.toNat
  have hμ : μ < N := by cases b <;> simp [μ] <;> omega
  have hp := (lem_se_pair π N x hN).2.2.1 g hg (μ : ℤ) ρ
  rw [res_nat_eq_of_lt hμ] at hp
  have hb := (lem_se_pair π N x hN).2.2.2.2.2.2.2 _ _ hp
  refine ⟨⟨μ, hp⟩, hb.1.trans (hb.2.trans ?_)⟩
  cases b
  · simp only [μ, Bool.toNat_false, Nat.mul_zero, decodeBit, decide_eq_false_iff_not]
    omega
  · simp only [μ, Bool.toNat_true, Nat.mul_one, decodeBit, decide_eq_true_eq]
    omega

/-- A correct single lane constitutes a good singleton under the seven-eighths predicate. -/
theorem goodBundle_singleton {N x : ℕ} {c : SE.Pair} {b : Bool}
    (hc : SE.CorrectLane N x c b) : SE.GoodBundle N x [c] b := by
  classical
  norm_num [SE.GoodBundle, LaneVotes.IsGood, LaneVotes.correctCount, hc]

/-- Constants in closed and levelled Eval use the zero-randomizer case. -/
theorem correctLane_constantPair {π : SE.TransitionParams} {N x : ℕ}
    (hN : SE.IsKeyModulus π N) (hNtwo : 2 ≤ N) (b : Bool) :
    SE.CorrectLane N x (SE.constantPair N b) b := by
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  simpa only [SE.constantPair, SE.publicPower, Nat.cast_one, one_pow, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (show 1 < N ^ 2 from one_lt_pow₀ (by omega) (by decide))] using
    (correctLane_encryptPair (g := 1) (x := x) hN hNtwo (by simpa only [Nat.cast_one] using
      (isUnit_one : IsUnit (1 : ZMod (N ^ 2)))) b 0)

/-- Every successful fresh Enc on a well-formed public key yields the word of a correct pair. -/
theorem freshEnc_pair {lam N g x : ℕ} (ht : SE.SetupTests lam)
    (hN : IsModulus (SE.params lam).t N) (hkey : SE.IsKeyModulus (SE.params lam).toTransitionParams N)
    (hglt : g < N ^ 2) (hg : IsUnit (g : ZMod (N ^ 2)))
    (b : Bool) {word : List Bool}
    (hw : word ∈ (SE.freshEnc lam (SE.publicKeyWord (SE.params lam).t
      ⟨N, g, SE.publicPower N g x⟩) b).run.eval.support) :
    ∃ c, SE.CorrectLane N x c b ∧ word = SE.pairWord (SE.params lam).t c := by
  let := mod_sq_neZero hN
  have hread := readPublicKey_publicKeyWord hkey hglt
    (ZMod.val_lt ((g : ZMod (N ^ 2)) ^ x))
  change SE.readPublicKey (SE.params lam).toTransitionParams
    (SE.publicKeyWord (SE.params lam).t ⟨N, g, SE.publicPower N g x⟩) =
      some ⟨N, g, SE.publicPower N g x⟩ at hread
  simp only [SE.freshEnc, testsPass_of_tests ht, ite_true, SE.freshEncAt, hread, eval_draw_map,
    PMF.mem_support_map_iff, SE.drawPair] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  obtain ⟨ρ, _, rfl⟩ := hc
  exact ⟨_, correctLane_encryptPair hkey (one_lt_of_isModulus hN) hg b ρ, rfl⟩

/-- The bit sampler always returns a number fitting the requested width. -/
theorem drawBits_lt {n x : ℕ} (h : x ∈ (SE.drawBits n).run.eval.support) : x < 2 ^ n := by
  rw [eval_draw_bits, Lib.Samplers.eval_run_drawBits, PMF.mem_support_iff, Sanity.Samplers.eval_fairNumber] at h
  by_contra! hx
  exact h (ite_eq_right (Nat.not_lt_of_ge hx))

/-- The unit fallback preserves base validity in every successful capped setup. -/
theorem capped_setup_base_unit (P : SE.PrimeSampler) {t N g : ℕ} (ht : 64 ≤ t)
    (h : some (N, g) ∈ (SE.drawModulusAndBase P t).eval.support) :
    IsUnit (g : ZMod (N ^ 2)) := by
  have hN := isModulus_of_capped_setup P (by omega) h
  rw [SE.drawModulusAndBase, SE.drawSetup, ProbComp.eval_map, ProbComp.eval_map,
    PMF.mem_support_map_iff] at h
  obtain ⟨o, ho, hg⟩ := h
  rw [PMF.mem_support_map_iff] at ho
  obtain ⟨os, hos, ho⟩ := ho
  rw [SE.drawSetupSample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hos
  obtain ⟨opq, _, hos⟩ := hos
  cases opq with
  | none =>
    simp only [SE.drawSetupSampleAt, eval_draw_pure, PMF.mem_support_pure_iff] at hos
    subst os
    cases ho
    cases hg
  | some pq =>
    rcases pq with ⟨p, q⟩
    let req : SE.DrawComp (Option ℕ) := OracleComp.query (SE.SamplerRequest.unit t (p * q))
    change os ∈ (SE.DrawComp.run (((fun seed => some (p * q, seed)) <$> req))).eval.support at hos
    rw [eval_draw_map, PMF.mem_support_map_iff] at hos
    obtain ⟨seed, hs, rfl⟩ := hos
    subst o
    obtain ⟨rfl, rfl⟩ : p * q = N ∧ SE.baseFromSeed (p * q) (seed.getD 1) = g := by simpa using hg
    have hγ : seed.getD 1 ∈ (SE.drawUnit t (p * q)).run.eval.support := by
      change seed.getD 1 ∈ (SE.DrawComp.run ((fun seed : Option ℕ => seed.getD 1) <$> req)).eval.support
      rw [eval_draw_map, PMF.mem_support_map_iff]
      exact ⟨seed, hs, rfl⟩
    have hunit := ((lem_se_samplers.2.1 _ _ ht hN).2.1 _ hγ).2
    let := mod_sq_neZero hN
    simpa only [SE.baseFromSeed, ZMod.natCast_zmod_val] using hunit.pow (2 * (p * q))

private theorem monomialValue_le_one {π : SE.TransitionParams} (x : ℕ) (I : Finset (SE.Var π)) :
    SE.monomialValue x I ≤ 1 := by
  unfold SE.monomialValue
  calc
    _ ≤ ∏ i ∈ I, (1 : ℕ) := Finset.prod_le_prod fun i _ => by cases SE.truePoint x i <;> decide
    _ = 1 := Finset.prod_const_one

private theorem canonicalPair_eq {N : ℕ} {c : SE.Pair} (hc : SE.PairInRange N c) :
    SE.canonicalPair N c = c := by
  rcases c with ⟨a, b⟩
  exact Prod.ext (Nat.mod_eq_of_lt hc.1) (Nat.mod_eq_of_lt hc.2)

/-- Soundness of a generated transition, uniformly in the table's capped draw outcomes. -/
theorem drawTransition_valid {π : SE.TransitionParams} {N g x y : ℕ}
    (hN : SE.IsKeyModulus π N) (hNtwo : 2 ≤ N) (hg : IsUnit (g : ZMod (N ^ 2)))
    (hx : x < 2 ^ π.ell) (hy : y < 2 ^ π.ell) {d : SE.TransitionData}
    (hd : d ∈ (SE.drawTransition π N g (SE.publicPower N g y) x).run.eval.support) :
    d.N = N ∧ d.monomials.length = SE.numMonomials π ∧
      (∀ c ∈ d.monomials, SE.PairInRange N c) ∧
      (SE.TransitionKey.mk (d.toPublic π) x y).Valid := by
  let D := SE.dictionaryList π
  let enc (I : Finset (SE.Var π)) :=
    SE.drawPair π.t N g (SE.publicPower N g y) (SE.monomialValue x I)
  rw [SE.drawTransition, eval_draw_bind] at hd
  simp only [eval_draw_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hd
  obtain ⟨rows, hrows, rfl⟩ := hd
  change rows ∈ (SE.DrawComp.run (D.mapM enc)).eval.support at hrows
  have hlen := length_of_mem_draw_mapM D enc hrows
  have hrow (j : Fin D.length) : SE.IsPairPlaintext N y (rows.getD j (1, 1))
      (SE.monomialValue x (D.get j)) := by
    have hm : rows.getD j (1, 1) ∈ ((SE.DrawComp.run (D.mapM enc)).eval.map
        (fun xs => xs.getD j (1, 1))).support := by
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨rows, hrows, rfl⟩
    simp only [eval_draw, Lib.Lanes.evalWith_mapM_getD] at hm
    rw [← eval_draw] at hm
    simp only [enc, SE.drawPair, eval_draw_map, PMF.mem_support_map_iff] at hm
    obtain ⟨ρ, _, hρ⟩ := hm
    rw [← hρ]
    have hμ : SE.monomialValue x (D.get j) < N :=
      (monomialValue_le_one _ _).trans_lt hNtwo
    have hp := (lem_se_pair π N y hN).2.2.1 g hg (SE.monomialValue x (D.get j)) ρ
    rwa [res_nat_eq_of_lt hμ] at hp
  refine ⟨rfl, hlen.trans (length_dictionaryList π), ?_, ⟨hN, hx, hy, ?_⟩⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hh := hrow ⟨j, hlen ▸ hj⟩
    rw [List.getD_eq_getElem _ _ hj] at hh
    exact hh.1.1
  · intro I hI
    have hmem : I ∈ D := by
      simpa only [D, SE.dictionaryList, P2.monomialDictionaryList, Finset.mem_sort, SE.dictionary] using hI
    let j : Fin D.length := ⟨D.idxOf I, List.idxOf_lt_length_of_mem hmem⟩
    have hh := hrow j
    have hget : D.get j = I := by
      rw [List.get_eq_getElem]
      exact List.getElem_idxOf j.isLt
    rw [hget] at hh
    change SE.IsPairPlaintext N y (SE.canonicalPair N (rows.getD j (1, 1)))
      (SE.monomialValue x I)
    rw [canonicalPair_eq hh.1.1]
    exact hh

end LevelledHE.Lib.SEClosed

end
