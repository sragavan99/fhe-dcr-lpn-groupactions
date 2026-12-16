module

public import LevelledHE.Lib.GCycle.Comparison
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import LevelledHE.Lib.GLevelled.WordLength
public import LevelledHE.Proofs.lem_g_params
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Lib.GCycle Lib.GLevelled Cslib Cslib.Encoding Cslib.Probability

theorem eval_closedKeyAtTape {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (tape : List Bool) :
    ProbComp.eval (closedKeyAtTape F p D tape) =
      let draw := ProbComp.eval (drawActor p.b D.order)
      draw.bind fun origin => draw.bind fun secret =>
        (Probability.PMF.piFin (fun _ : Fin p.grid.dictionaryList.length => draw)).map
          (closedKeyFromActors F p D tape origin secret) := by
  let draw := drawActor p.b D.order
  simp only [closedKeyAtTape, ProbComp.eval_bind]
  apply congrArg (ProbComp.eval draw).bind
  funext origin
  apply congrArg (ProbComp.eval draw).bind
  funext secret
  let rawPair (j : Fin p.grid.dictionaryList.length) (actor : ℕ) :=
    (closedKeyFromActors F p D tape origin secret (fun _ => actor)).pairs j
  change (ProbComp.eval (OracleComp.pi (fun j => do let a ← draw; pure (rawPair j a)))).bind
    (fun pairs => ProbComp.eval (pure ({ (closedKeyFromActors F p D tape origin secret (fun _ => 0))
      with pairs := pairs } : ClosedKey p))) = _
  rw [show (fun j => do let a ← draw; pure (rawPair j a)) =
      (fun j => rawPair j <$> draw) from by
        funext j
        exact (map_eq_bind_pure_comp (m := ProbComp) (rawPair j) draw).symm,
    ProbComp.eval_pi_map, ProbComp.eval_pi_eq_piFin, PMF.bind_map, PMF.map]
  rfl

private theorem keyAtTape_hasActors {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    {tape : List Bool} {key : ClosedKey p}
    (h : key ∈ (ProbComp.eval (closedKeyAtTape F p D tape)).support) :
    ∃ origin secret actors, key = closedKeyFromActors F p D tape origin secret actors := by
  rw [eval_closedKeyAtTape] at h
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨origin, _, secret, _, actors, _, hk⟩ := h
  exact ⟨origin, secret, actors, hk.symm⟩

/-- Every word emitted by the closed sampler is either the failure tuple or the publication
of a supported description, a width-correct saved tape, and the sampled actors. -/
theorem closedKeyGen_support (F : ActionFamily) (p : Params)
    {keys : P2.QuantumKeys} (hkeys : keys ∈ (ProbComp.eval (closedKeyGen F p)).support) :
    keys = closedKeyWords (p := p) none ∨
      ∃ (D : GroupAction p.b) (tape : List Bool) (origin secret : ℕ)
        (actors : Fin p.grid.dictionaryList.length → ℕ),
        F.ValidDescription D ∧ tape.length = F.tapeBits p.b ∧
          keys = closedKeyWords (some (closedKeyFromActors F p D tape origin secret actors)) := by
  rw [closedKeyGen, ProbComp.eval_map, eval_closedKeyGenWitness] at hkeys
  obtain ⟨key, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  obtain ⟨o, ho, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
  cases o with
  | none =>
    simp only [closedKeyAfterSetup, Option.bind_none, PMF.mem_support_pure_iff] at hk
    exact Or.inl (congrArg closedKeyWords hk)
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp ho
    have hpp := F.descriptionWord p.b pp D hD
    subst pp
    simp only [closedKeyAfterSetup, Option.bind_some, hD, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hk
    obtain ⟨tape, ht, key, hkey, rfl⟩ := hk
    have ht' := BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_sampleList] using ht)
    obtain ⟨origin, secret, actors, rfl⟩ := keyAtTape_hasActors hkey
    exact Or.inr ⟨D, tape, origin, secret, actors, hD, ht', rfl⟩

private def closedKeyWidth (F : ActionFamily) (p : Params) : ℕ :=
  2 * F.descriptionBits p.b + 1 + F.tapeBits p.b + p.b +
    (p.grid.dictionaryList.length + 1) * (2 * F.pointBits p.b)

private theorem closedKeyWords_width (F : ActionFamily) (p : Params)
    {keys : P2.QuantumKeys} (hkeys : keys ∈ (ProbComp.eval (closedKeyGen F p)).support) :
    max keys.publicKey.length (max keys.evalKey.length keys.secretKey.length) ≤ closedKeyWidth F p := by
  rcases closedKeyGen_support F p hkeys with rfl | ⟨D, tape, origin, secret, actors, hD, ht', rfl⟩
  · exact Nat.zero_le _
  · let key := closedKeyFromActors F p D tape origin secret actors
    have hd : key.pp.length = F.descriptionBits p.b :=
      F.descriptionWidth p.b _ ((F.descriptionSupport ..).mpr ⟨D, hD⟩)
    have hw : D.pointBits = F.pointBits p.b := F.pointWidth p.b D.pp D hD
    have hx : key.points.1.length = F.pointBits p.b := (closedTapeAction_length ..).trans hw
    have hy : key.points.2.length = F.pointBits p.b := (closedTapeAction_length ..).trans hw
    have hp (j : Fin p.grid.dictionaryList.length) :
        (key.pairs j).1.length = F.pointBits p.b ∧ (key.pairs j).2.length = F.pointBits p.b :=
      ⟨(closedTapeAction_length ..).trans hw, (closedTapeAction_length ..).trans hw⟩
    have hpair : (closedPairTableWord id key.pairs).length =
        p.grid.dictionaryList.length * (2 * F.pointBits p.b) := by
      rw [closedPairTableWord, flatMap_fixed_width _ _ (2 * F.pointBits p.b) (fun j _ => by
        simp only [List.length_append, id_eq, (hp j).1, (hp j).2, two_mul]), List.length_finRange]
    have ht'' : key.tape.length = F.tapeBits p.b := ht'
    change max (closedPublicKeyWord key.pp key.tape key.points).length
      (max (closedEvalKeyWord key.pp key.points key.pairs).length
        (closedSecretKeyWord p.b key.pp key.tape key.secret).length) ≤ closedKeyWidth F p
    simp only [closedPublicKeyWord, closedEvalKeyWord, closedSecretKeyWord, List.length_append,
      length_delimit, Sanity.Levelled.length_writeBits, hd, ht'', hx, hy, hpair, closedKeyWidth, max_le_iff]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem closedKeyLaw_widths (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ lam keys, keys ∈ ((closedScheme F).keyLaw lam ()).support →
      max keys.publicKey.length (max keys.evalKey.length keys.secretKey.length) ≤ P.eval lam := by
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  have hd := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have ht := F.tapeSize.comp hb
  have hw := F.pointSize.comp hb
  have hj : PolynomiallyBounded (fun lam => (G.params lam).grid.dictionaryList.length) := by
    simpa only [show ∀ lam, (G.params lam).grid.dictionaryList.length = (G.params lam).J from
      fun lam => (lem_g_params.1 lam).2.2.2.2] using
      Lib.GSecurity.dictionarySize_polynomiallyBounded lem_g_params
  have hsize : PolynomiallyBounded (fun lam => closedKeyWidth F (G.params lam)) := by
    unfold closedKeyWidth
    fun_prop
  obtain ⟨P, hP⟩ := hsize.exists_polynomial_le
  exact ⟨P, fun lam _ hkeys => (closedKeyWords_width F (G.params lam) hkeys).trans (hP lam).2⟩

end LevelledHE.Lib.GClosed
end
