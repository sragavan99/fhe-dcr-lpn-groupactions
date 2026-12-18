module

public import LevelledHE.Lib.SEClosed.Setup
import LevelledHE.Proofs.lem_se_admissible
import LevelledHE.Proofs.lem_se_samplers
import LevelledHE.Lib.SELevelled.Distribution
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability SE
open Lib.SESecurity Lib.SELevelled

private theorem eval_closedSecretFrom_some (ell N g : ℕ) :
    (SE.closedSecretFrom ell (some (N, g))).run.eval =
      (SE.drawBits ell).run.eval.map (fun x => some (⟨N, g, SE.publicPower N g x⟩, x)) := by
  simp only [SE.closedSecretFrom, eval_draw_bind, eval_draw_pure]
  exact PMF.bind_pure_comp _ _

/-- Every supported key at passing parameters is the dummy key or the encoding of a valid
self-transition. This adapts Part I's closed key support classification. -/
theorem closedKeyGen_supported (P : SE.PrimeSampler) {lam : ℕ} (ht : SE.SetupTests lam)
    {keys : SE.ClosedKeys} (hkeys : keys ∈ (SE.closedKeyGen P lam).eval.support) :
    keys = ⟨[false], [false], [false]⟩ ∨
      ∃ key : SE.ClosedKey (SE.params lam).toTransitionParams, key.Valid ∧ keys = key.words := by
  let p := SE.params lam
  simp only [SE.closedKeyGen, testsPass_of_tests ht, ite_true, SE.closedKeyGenAt, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hkeys
  obtain ⟨secret, hsecret, hkeys⟩ := hkeys
  cases secret with
  | none =>
    left
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hkeys
  | some secret =>
    rcases secret with ⟨pub, x⟩
    rw [SE.drawClosedSecret, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsecret
    obtain ⟨setup, hsetup, hsecret⟩ := hsecret
    cases setup with
    | none =>
      simp only [SE.closedSecretFrom, eval_draw_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hsecret
    | some pair =>
      rcases pair with ⟨N, g⟩
      rw [eval_closedSecretFrom_some, PMF.mem_support_map_iff] at hsecret
      obtain ⟨y, hy, he⟩ := hsecret
      obtain ⟨rfl, rfl⟩ :
          (⟨N, g, SE.publicPower N g y⟩ : SE.PublicData) = pub ∧ y = x := by simpa using he
      have hN := isModulus_of_capped_setup P (by have := ht.t_ge; omega) hsetup
      have hmod := keyModulus_of_tests lem_se_admissible ht hN
      have hglt := capped_setup_base_lt P (by have := ht.t_ge; omega) hsetup
      have hg := capped_setup_base_unit P ht.t_ge hsetup
      have hy' := drawBits_lt hy
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hkeys
      obtain ⟨d, hd, rfl⟩ := hkeys
      obtain ⟨hdN, hdlen, hdrange, hdvalid⟩ :=
        drawTransition_valid hmod (one_lt_of_isModulus hN) hg hy' hy' hd
      right
      refine ⟨⟨⟨N, g, SE.publicPower N g y⟩, y, d.monomials⟩, ?_, rfl⟩
      refine ⟨hN, hglt, (ZMod.isUnit_iff_coprime _ _).mp hg, rfl, hdlen, hdrange, ?_⟩
      cases d
      subst_vars
      exact hdvalid

/-- For an ordinary closed key, its secret word decodes to its modulus and exponent. -/
theorem readClosedKey_secret {π : SE.TransitionParams} {key : SE.ClosedKey π} (hk : key.Valid) :
    SE.readSecretKey π key.words.sk = some (key.publicData.N, key.x) :=
  readSecretKey_secretKeyWord hk.2.2.2.2.2.2.modulus hk.2.2.2.2.2.2.src_lt

/-- For an ordinary closed key, its public word decodes to its public residues. -/
theorem readClosedKey_public {π : SE.TransitionParams} {key : SE.ClosedKey π} (hk : key.Valid) :
    SE.readPublicKey π key.words.pk = some key.publicData := by
  have : NeZero (key.publicData.N ^ 2) :=
    ⟨pow_ne_zero _ (pos_of_isModulus hk.1).ne'⟩
  have hh : key.publicData.h < key.publicData.N ^ 2 := by
    rw [hk.2.2.2.1, SE.publicPower]
    exact ZMod.val_lt _
  exact readPublicKey_publicKeyWord hk.2.2.2.2.2.2.modulus hk.2.1 hh

/-- Every output of Enc on a generated ordinary key is a good singleton. -/
theorem closedEnc_good {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    (b : Bool) {word : List Bool} (hw : word ∈ (SE.freshEnc lam key.words.pk b).run.eval.support) :
    SE.closedGood lam key.words.sk word b := by
  let p := SE.params lam
  let N := key.publicData.N
  let g := key.publicData.g
  change word ∈ (SE.freshEnc lam (SE.publicKeyWord p.t
    ⟨N, g, key.publicData.h⟩) b).run.eval.support at hw
  rw [hk.2.2.2.1] at hw
  obtain ⟨c, hc, rfl⟩ := freshEnc_pair ht hk.1 hk.2.2.2.2.2.2.modulus hk.2.1
    ((ZMod.isUnit_iff_coprime _ _).mpr hk.2.2.1) b hw
  simp only [SE.closedGood, testsPass_of_tests ht, ite_true]
  refine ⟨N, key.x, [c], readClosedKey_secret hk, ?_, goodBundle_singleton hc⟩
  have ht0 : 0 < p.t := (by decide : 0 < 64).trans_le ht.t_ge
  have hν : 0 < p.nu := Nat.pow_pos (by decide)
  obtain ⟨μ, hμ⟩ := hc.1
  have hN := pair_field_bound hk.2.2.2.2.2.2.modulus
  have hread := readClosedLanes_pairWord (t := p.t) (ν := p.nu) (B := [c])
    ht0 hν (Or.inl rfl) (fun d hd => by
      rw [List.mem_singleton.mp hd]
      exact ⟨hμ.1.1.1.trans hN, hμ.1.1.2.trans hN⟩)
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hread

private theorem map_isNone_drawModulusAndBase (P : SE.PrimeSampler) (t : ℕ) :
    (SE.drawModulusAndBase P t).eval.map Option.isNone =
      (SE.drawModulus P t).eval.map Option.isNone := by
  simp only [SE.drawModulusAndBase, SE.drawSetup, SE.drawSetupSample, ProbComp.eval_map,
    PMF.map_comp, ProbComp.eval_bind, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (SE.drawModulus P t).eval) (funext fun o => ?_)
  cases o with
  | none => simp [SE.drawSetupSampleAt, eval_draw_pure, Function.comp_def]
  | some pq =>
    rcases pq with ⟨p, q⟩
    let req : SE.DrawComp (Option ℕ) := OracleComp.query (SE.SamplerRequest.unit t (p * q))
    change ((SE.DrawComp.run (req >>= fun seed => pure (some (p * q, seed)))).eval).map _ = _
    simp only [eval_draw_bind, eval_draw_pure, PMF.map_bind, PMF.pure_map, Function.comp_apply,
      Option.map_some, Option.isNone_some]
    exact PMF.bind_const _ _

private theorem map_isNone_drawClosedSecret (P : SE.PrimeSampler) (t ell : ℕ) :
    (SE.drawClosedSecret P t ell).eval.map Option.isNone =
      (SE.drawModulusAndBase P t).eval.map Option.isNone := by
  rw [SE.drawClosedSecret, ProbComp.eval_bind, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (SE.drawModulusAndBase P t).eval) (funext fun o => ?_)
  cases o with
  | none => simp [SE.closedSecretFrom, eval_draw_pure]
  | some pair =>
    rcases pair with ⟨N, g⟩
    rw [eval_closedSecretFrom_some, PMF.map_comp]
    exact PMF.map_const _ _

/-- The dummy secret key occurs precisely on prime failure or collision. -/
theorem closedKeyGen_dummy_probability (P : SE.PrimeSampler) {lam : ℕ} (ht : SE.SetupTests lam) :
    Pr[(SE.closedKeyGen P lam).eval, {keys | keys.sk = [false]}] =
      ((SE.drawModulus P (SE.params lam).t).eval none).toReal := by
  let p := SE.params lam
  let dummy := fun keys : SE.ClosedKeys => decide (keys.sk = [false])
  have hmap : (SE.closedKeyGen P lam).eval.map dummy =
      (SE.drawClosedSecret P p.t p.ell).eval.map Option.isNone := by
    simp only [SE.closedKeyGen, testsPass_of_tests ht, ite_true, SE.closedKeyGenAt,
      ProbComp.eval_bind, PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind (SE.drawClosedSecret P p.t p.ell).eval) (funext fun o => ?_)
    cases o with
    | none => simp [dummy, ProbComp.eval_pure]
    | some s =>
      rcases s with ⟨pub, x⟩
      simp only [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure, PMF.pure_map,
        Function.comp_apply, Option.isNone_some, dummy, SE.ClosedKey.words, SE.secretKeyWord,
        List.cons.injEq, Bool.true_eq_false, false_and, decide_false]
      exact PMF.bind_const _ _
  have hpre : {keys : SE.ClosedKeys | keys.sk = [false]} = dummy ⁻¹' {true} := by
    ext keys
    simp [dummy]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, hmap,
    map_isNone_drawClosedSecret, map_isNone_drawModulusAndBase, PMF.map_apply_eq_toOuterMeasure]
  rw [← PMF.toOuterMeasure_apply_singleton]
  congr 2
  ext o
  cases o <;> simp

end LevelledHE.Lib.SEClosed

end
