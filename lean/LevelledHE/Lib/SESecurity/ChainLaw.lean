module

public import LevelledHE.Lib.SESecurity.SetupSupport
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE

private theorem mapM_flatMap_rows {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (ks : List α) (sites : α → List β) (f : β → m γ) :
    (ks.flatMap sites).mapM f = List.flatten <$> ks.mapM (fun k => (sites k).mapM f) := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [List.flatMap_cons, List.mapM_append, ih]

private theorem honest_position_draws (p : SE.SchemeParams) (L N g : ℕ) (b : Bool)
    (x : List ℕ) (h : List ℕ) :
    ((chainPositions p.J (p.M L)).zipIdx.mapM fun row => do
      if row.2 < p.U L then
        let rho ← SE.drawRange p.t (N ^ 2)
        let μ := row.1.plaintext (SE.dictionaryList p.toTransitionParams) N b x
        pure (encryptPair N g (h.getD row.1.keyIndex 0) μ rho)
      else
        let rhoPrime ← SE.drawRange p.t (N ^ 2)
        let s ← SE.drawRange p.t (N ^ 2)
        let a ← SE.drawRange p.t N
        pure (seddhRandomPairAt N g rhoPrime s a)) = (do
      let c ← drawPair p.t N g (h.getD 0 0) ((N / 2 * b.toNat : ℕ) : ℤ)
      let rows ← (List.range (p.M L - 1)).mapM fun k =>
        sampleTable p.toTransitionParams N g (h.getD (k + 1) 0) (x.getD k 0)
          (SE.drawRange p.t (N ^ 2))
      pure (c :: rows.flatten)) := by
  let entry (pos : ChainPosition) :=
    drawPair p.t N g (h.getD pos.keyIndex 0)
      (pos.plaintext (SE.dictionaryList p.toTransitionParams) N b x : ℤ)
  have hzip : List.map Prod.fst (chainPositions p.J (p.M L)).zipIdx =
      chainPositions p.J (p.M L) := by simp
  calc
    _ = ((chainPositions p.J (p.M L)).zipIdx.mapM fun row => entry row.1) := by
      apply List.mapM_congr_left
      rintro ⟨pos, i⟩ hi
      have hi' := (List.mem_zipIdx hi).2.1
      rw [length_chainPositions, Nat.zero_add] at hi'
      change i < p.U L at hi'
      simp only [ite_eq_left hi', entry, drawPair, map_eq_pure_bind]
    _ = (chainPositions p.J (p.M L)).mapM entry := by
      change ((chainPositions p.J (p.M L)).zipIdx.mapM (entry ∘ Prod.fst)) = _
      rw [← List.mapM_map, hzip]
    _ = _ := by
      rw [chainPositions, List.mapM_cons, mapM_flatMap_rows]
      simp only [bind_map_left]
      simp only [List.mapM_map, entry, ChainPosition.keyIndex, ChainPosition.plaintext]
      congr 1
      funext c
      congr 1
      apply List.mapM_congr_left
      intro k _
      simp only [sampleTable, drawPair]
      have hd : (SE.dictionaryList p.toTransitionParams).length = p.J :=
        length_dictionaryList p.toTransitionParams
      rw [← hd]
      conv_rhs =>
        rw [← List.map_getD_range (SE.dictionaryList p.toTransitionParams) (∅ : Finset (Fin p.ell))]
        rw [List.mapM_map]
      rfl

private theorem evalWith_mapM_support_length
    {α β : Type} (oracle : SE.SamplerRequest → PMF (Option ℕ)) (input : List α)
    (draw : α → SE.DrawComp β) {output : List β}
    (h : output ∈ (OracleComp.evalWith oracle (input.mapM draw)).support) :
    output.length = input.length := by
  rw [OracleComp.support_evalWith, OracleComp.mem_supportWith_mapM_iff] at h
  exact h.length_eq.symm

private theorem evalWith_rows_support (p : SE.SchemeParams) (L N g : ℕ) (x h : List ℕ)
    (oracle : SE.SamplerRequest → PMF (Option ℕ)) {rows : List (List SE.Pair)}
    (hr : rows ∈ (OracleComp.evalWith oracle ((List.range (p.M L - 1)).mapM fun k =>
       sampleTable p.toTransitionParams N g (h.getD (k + 1) 0) (x.getD k 0)
         (SE.drawRange p.t (N ^ 2)))).support) :
    rows.length = p.M L - 1 ∧ ∀ row ∈ rows, row.length = p.J := by
  rw [OracleComp.support_evalWith, OracleComp.mem_supportWith_mapM_iff] at hr
  have hlen := hr.length_eq.symm
  simp only [List.length_range] at hlen
  refine ⟨hlen, fun row hrow => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
  have hi' : i < (List.range (p.M L - 1)).length := by simpa [hlen] using hi
  have h := hr.get hi' hi
  rw [← OracleComp.support_evalWith] at h
  unfold sampleTable at h
  have hd : (SE.dictionaryList p.toTransitionParams).length = p.J :=
    length_dictionaryList p.toTransitionParams
  rw [← hd]
  exact evalWith_mapM_support_length oracle _ _ h

private theorem freshEnc_view_law_normal_form (lam L N g : ℕ) (b : Bool) (x h : List ℕ)
    (rows : List (List SE.Pair)) (ht : SE.SetupTests lam)
    (hN : IsKeyModulus (SE.params lam).toTransitionParams N)
    (hg : g < N ^ 2) (hh : h.headD 0 < N ^ 2) :
    let p := SE.params lam
    levelledViewFromKeys lam (LevelledKeyData.words p ⟨⟨L, N, g, h, rows⟩, x⟩) b =
      (fun c => (publicKeyWord p.t ⟨N, g, h.headD 0⟩,
        evalKeyWord p.t ⟨L, N, g, h, rows⟩, pairWord p.t c)) <$>
        drawPair p.t N g (h.getD 0 0) ((N / 2 * b.toNat : ℕ) : ℤ) := by
  have ht' : paramsTestsPass lam = true := decide_eq_true ht
  have hk := readPublicKey_publicKeyWord hN hg hh
  change readPublicKey (SE.params lam).toTransitionParams
    (publicKeyWord (SE.params lam).t ⟨N, g, h.headD 0⟩) = _ at hk
  simp only [levelledViewFromKeys, LevelledKeyData.words, freshEnc, ht', ite_true, freshEncAt]
  rw [hk, Functor.map_map]
  simp only [List.headD_eq_getD]
  rfl

private theorem evalWith_view_eq_chain_of_finish (p : SE.SchemeParams) (L N g : ℕ) (b : Bool)
    (oracle : SE.SamplerRequest → PMF (Option ℕ))
    (finish : LevelledKeyData → SE.DrawComp LevelledView)
    (hfinish : ∀ x rs, let h := x.map (publicPower N g)
       finish ⟨⟨L, N, g, h, rs⟩, x⟩ =
       (fun c => (publicKeyWord p.t ⟨N, g, h.headD 0⟩,
         evalKeyWord p.t ⟨L, N, g, h, rs⟩, pairWord p.t c)) <$>
       drawPair p.t N g (h.getD 0 0) ((N / 2 * b.toNat : ℕ) : ℤ)) :
    OracleComp.evalWith oracle (drawLevelledKeyData p L N g >>= finish) =
    OracleComp.evalWith oracle (chainViewFromSetup p L b (some (N, g))) := by
  have hr (k : ℕ) (x h : List ℕ) :
      SE.TransitionData.monomials <$> SE.drawTransition p.toTransitionParams N g
        (h.getD (k + 1) 0) (x.getD k 0) =
      sampleTable p.toTransitionParams N g (h.getD (k + 1) 0) (x.getD k 0)
        (SE.drawRange p.t (N ^ 2)) := by
    simp only [SE.drawTransition, map_bind, map_pure, bind_pure]
    rfl
  simp only [drawLevelledKeyData, chainViewFromSetup, sampleChain, bind_assoc, pure_bind,
    OracleComp.evalWith_bind]
  congr 1
  funext x
  let h := x.map (publicPower N g)
  let rows := (List.range (p.M L - 1)).mapM (fun k =>
    sampleTable p.toTransitionParams N g (h.getD (k + 1) 0) (x.getD k 0)
      (SE.drawRange p.t (N ^ 2)))
  let challenge := drawPair p.t N g (h.getD 0 0) ((N / 2 * b.toNat : ℕ) : ℤ)
  erw [honest_position_draws p L N g b x (x.map (publicPower N g))]
  simp only [hr, hfinish, OracleComp.evalWith_map, OracleComp.evalWith_bind, PMF.bind_bind,
    OracleComp.evalWith_pure, PMF.pure_bind]
  change (OracleComp.evalWith oracle rows).bind (fun rs =>
      (OracleComp.evalWith oracle challenge).bind fun c =>
        PMF.pure (publicKeyWord p.t ⟨N, g, h.headD 0⟩,
          evalKeyWord p.t ⟨L, N, g, h, rs⟩, pairWord p.t c)) = _
  rw [PMF.bind_comm (OracleComp.evalWith oracle rows) (OracleComp.evalWith oracle challenge)]
  congr 1
  funext c
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro rs hrs
  obtain ⟨hlen, hw⟩ := evalWith_rows_support p L N g x h oracle hrs
  rw [assembleChainView_cons_flatten p L N g h c rs hlen hw]

/-- The common continuation after a genuine modulus and base, for any independent
request laws. The challenge draw commutes with the rows as in Part I's
`LevelledHE.Lib.Chain.evalWith_view_eq_chainView`. -/
theorem evalWith_levelledViewFromKeys_eq_chain (lam L N g : ℕ) (b : Bool)
    (ht : SE.SetupTests lam) (hN : IsKeyModulus (SE.params lam).toTransitionParams N)
    (hg : g < N ^ 2) (oracle : SE.SamplerRequest → PMF (Option ℕ)) :
    OracleComp.evalWith oracle (do
      let data ← drawLevelledKeyData (SE.params lam) L N g
      levelledViewFromKeys lam (data.words (SE.params lam)) b) =
    OracleComp.evalWith oracle (chainViewFromSetup (SE.params lam) L b (some (N, g))) := by
  apply evalWith_view_eq_chain_of_finish
  have hpos : 0 < N := (Nat.pow_pos (by decide : 0 < 2)).trans_le hN.2.1
  have : NeZero (N ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt hpos)⟩
  have hheads (x : List ℕ) : (x.map (publicPower N g)).headD 0 < N ^ 2 := by
    cases x with
    | nil => exact pow_pos hpos 2
    | cons x xs => exact ZMod.val_lt _
  intro x rs
  exact freshEnc_view_law_normal_form lam L N g b x _ rs ht hN hg (hheads x)

/-- The actual capped view uses the chain continuation after the same setup draw. -/
theorem capped_view_eq_chain (hAdmissible : LevelledHE.Statements.lem_se_admissible)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool) (ht : SE.SetupTests lam) :
    ProbComp.eval (levelledView P lam L b) = ProbComp.eval (chainViewAt P (SE.params lam) L b) := by
  have htest : paramsTestsPass lam = true := decide_eq_true ht
  simp only [levelledView, SE.keyGen, htest, ite_true, keyGenAt, chainViewAt,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro setup hsetup
  cases setup with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, Option.map_none, Option.getD_none,
      chainViewFromSetup, levelledViewFromKeys, freshEnc, htest, ite_true, freshEncAt,
      LevelledKeys.dummy]
    have hread : readPublicKey (SE.params lam).toTransitionParams [false] = none := by
      simp [readPublicKey, ordinaryKeyHeader]
    rw [hread]
    simp [SE.DrawComp.run, cappedRun]
    rfl
  | some pair =>
    obtain ⟨N, g⟩ := pair
    have hmod := isModulus_of_capped_setup P (by have := ht.t_ge; omega) hsetup
    have hg := capped_setup_base_lt P (by have := ht.t_ge; omega) hsetup
    simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def, Option.map_some, Option.getD_some,
      SE.DrawComp.run, Lib.Samplers.eval_cappedRun]
    simpa only [OracleComp.evalWith_bind] using
      evalWith_levelledViewFromKeys_eq_chain lam L N g b ht
        (keyModulus_of_tests hAdmissible ht hmod) hg
        (fun q => ProbComp.eval (SE.SamplerRequest.sampler q).run)

/-- On the sampler's domain the exact view uses the chain continuation after the
same joint conditional setup and uniform unit seed. -/
theorem exact_view_eq_chain (hSamplers : LevelledHE.Statements.lem_se_samplers)
    (hAdmissible : LevelledHE.Statements.lem_se_admissible)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool) (ht : SE.SetupTests lam)
    (htP : (SE.params lam).t ∈ P.lengths) :
    exactLevelledView P lam L b = exactChainViewAt P (SE.params lam) L b := by
  have htest : paramsTestsPass lam = true := decide_eq_true ht
  simp only [exactLevelledView, htest, ite_true, exactChainViewAt]
  apply Cslib.Probability.PMF.bind_congr_on_support
  rintro ⟨N, gamma⟩ hsetup
  have hmod := isModulus_of_exact_setup hSamplers P ht.t_ge htP hsetup
  have : NeZero (N ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt (pos_of_isModulus hmod))⟩
  have hg : baseFromSeed N gamma < N ^ 2 := ZMod.val_lt _
  simpa only [SE.DrawComp.exactEval, exactRun, OracleComp.evalWith_bind] using
    evalWith_levelledViewFromKeys_eq_chain lam L N (baseFromSeed N gamma) b ht
      (keyModulus_of_tests hAdmissible ht hmod) hg (fun q => (SE.SamplerRequest.sampler q).exact)

end LevelledHE.Lib.SESecurity

end
