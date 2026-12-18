module

public import LevelledHE.Defs.SE.Cycle
public import LevelledHE.Lib.GRead.Dictionary
public import LevelledHE.Sanity.Levelled
public import LevelledHE.Lib.Params.Growth
public import LevelledHE.Proofs.lem_se_instance
public import LevelledHE.Proofs.lem_se_tests
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Probability Filter

theorem length_dictionaryList (π : SE.TransitionParams) :
    (SE.dictionaryList π).length = SE.numMonomials π := by
  exact (Finset.length_sort _).trans (Lib.GRead.card_monomialDictionary π.ell π.d)

@[simp]
theorem length_publicResiduesWord (t : ℕ) (pub : SE.PublicData) :
    (SE.publicResiduesWord t pub).length = 12 * t := by
  simp only [SE.publicResiduesWord, List.length_append, Sanity.Levelled.length_writeBits]
  omega

@[simp]
theorem length_pairWord (t : ℕ) (c : SE.Pair) : (SE.pairWord t c).length = 8 * t := by
  simp only [SE.pairWord, List.length_append, Sanity.Levelled.length_writeBits]
  omega

@[simp]
theorem length_tableWord (t : ℕ) (table : List SE.Pair) :
    (table.flatMap (SE.pairWord t)).length = 8 * t * table.length := by
  induction table with
  | nil => simp
  | cons c table ih =>
    simp only [List.flatMap_cons, List.length_append, length_pairWord, ih, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]

theorem length_encKeyCycleView (t : ℕ) (view : SE.KeyCycleView) :
    (SE.encKeyCycleView t view).length = SE.keyCycleViewWidth t view.table.length := by
  simp only [SE.encKeyCycleView, SE.keyCycleViewWidth, List.length_append,
    length_publicResiduesWord, length_tableWord, length_pairWord]
  omega

theorem length_encSEDDHInput (t : ℕ) (view : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (SE.encSEDDHInput t view).length = 20 * t := by
  rcases view with ⟨N, g, h, A, B⟩
  simp only [SE.encSEDDHInput, Sanity.Levelled.length_writeBits, List.length_append]
  omega

theorem length_of_mem_mapM {α β : Type} (xs : List α) (f : α → PMF β)
    {ys : List β} (hys : ys ∈ (xs.mapM f).support) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    change ys ∈ (PMF.pure []).support at hys
    simp only [PMF.mem_support_pure_iff] at hys
    cases hys
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hys
    obtain ⟨y, _, tail, htail, rfl⟩ := hys
    simp only [List.length_cons, ih htail]

theorem table_length_of_mem_sampleTable (π : SE.TransitionParams)
    (N g h x : ℕ) (law : PMF ℕ) {table : List SE.Pair}
    (htab : table ∈ (SE.sampleTable π N g h x law).support) :
    table.length = SE.numMonomials π :=
  (length_of_mem_mapM _ _ htab).trans (length_dictionaryList π)

theorem table_length_of_mem_keyCycleView {P : SE.PrimeSampler} {π : SE.TransitionParams}
    {challenge : ℕ → ℕ → ℕ → PMF SE.Pair} {view : SE.KeyCycleView}
    (hview : view ∈ (SE.keyCycleView P π challenge).support) :
    view.table.length = SE.numMonomials π := by
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hview
  rw [PMF.mem_support_bind_iff] at hview
  obtain ⟨⟨N, g, x⟩, _, hview⟩ := hview
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hview
  obtain ⟨table, htab, c, _, hv⟩ := hview
  subst view
  exact table_length_of_mem_sampleTable _ _ _ _ _ _ htab

theorem keyCycleGameWith_of_defined {P : SE.PrimeSampler} {lam : ℕ} {π : SE.TransitionParams}
    (h : SE.SetupTests lam) (ht : π.t ∈ P.lengths) (challenge : ℕ → ℕ → ℕ → PMF SE.Pair) :
    SE.keyCycleGameWith P lam π challenge =
      (SE.keyCycleView P π challenge).map (SE.encKeyCycleView π.t) := by
  simp only [SE.keyCycleGameWith, SE.paramsTestsPass, decide_eq_true h, ite_true, ite_eq_left ht]

theorem keyCycleGameWith_off_domain {P : SE.PrimeSampler} {lam : ℕ} {π : SE.TransitionParams}
    (h : ¬ (SE.SetupTests lam ∧ π.t ∈ P.lengths)) (challenge : ℕ → ℕ → ℕ → PMF SE.Pair) :
    SE.keyCycleGameWith P lam π challenge = PMF.pure [] := by
  by_cases ht : SE.SetupTests lam
  · have hp : π.t ∉ P.lengths := fun hp => h ⟨ht, hp⟩
    simp only [SE.keyCycleGameWith, SE.paramsTestsPass, decide_eq_true ht, ite_true, ite_eq_right hp]
  · simp only [SE.keyCycleGameWith, SE.paramsTestsPass, decide_eq_false ht, Bool.false_eq_true, ite_false]

theorem length_of_mem_keyCycleGameWith {P : SE.PrimeSampler} {lam : ℕ} {π : SE.TransitionParams}
    {challenge : ℕ → ℕ → ℕ → PMF SE.Pair} {word : List Bool}
    (ht : SE.SetupTests lam) (hp : π.t ∈ P.lengths)
    (hw : word ∈ (SE.keyCycleGameWith P lam π challenge).support) :
    word.length = SE.keyCycleViewWidth π.t (SE.numMonomials π) := by
  rw [keyCycleGameWith_of_defined ht hp, PMF.mem_support_map_iff] at hw
  obtain ⟨view, hv, rfl⟩ := hw
  rw [length_encKeyCycleView, table_length_of_mem_keyCycleView hv]

theorem params_v_pos (lam : ℕ) : 1 ≤ (SE.params lam).v :=
  Lib.Params.one_le_logLam lam

theorem params_v_two_le_of_tests {lam : ℕ} (ht : SE.SetupTests lam) :
    2 ≤ (SE.params lam).v := by
  let p := SE.params lam
  have h : 64 ≤ p.v ^ 4 := ht.t_ge
  change 2 ≤ p.v
  by_contra! hv
  have hv' : p.v ≤ 1 := by omega
  have hpow := Nat.pow_le_pow_left hv' 4
  omega

theorem params_seT_of_tests {lam : ℕ} (ht : SE.SetupTests lam) :
    SE.seT (SE.params lam).ell = (SE.params lam).t :=
  (lem_se_instance _ (params_v_two_le_of_tests ht)).2.2.2.1

theorem keyCycleDefined_eventually (P : SE.PrimeSampler)
    (h : ∃ t₁, P.CoversFourthPowersFrom t₁) : ∀ᶠ lam in atTop, SE.KeyCycleDefined P lam := by
  obtain ⟨t₁, h⟩ := h
  filter_upwards [eventually_ge_atTop SE.setupCutoff, Lib.Params.logLam_bounds,
    Lib.Params.tendsto_logSize.eventually_ge_atTop (max t₁ 1 : ℕ)] with lam hcut hv ht₁
  refine ⟨lem_se_tests.2.1 lam hcut, ?_⟩
  have hlarge : max t₁ 1 ≤ (SE.params lam).v := by
    exact_mod_cast ht₁.trans hv.1
  have hle : t₁ ≤ (SE.params lam).v ^ 4 := by
    calc
      t₁ ≤ max t₁ 1 := le_max_left _ _
      _ ≤ (SE.params lam).v := hlarge
      _ ≤ (SE.params lam).v ^ 4 := Nat.le_self_pow (by decide) _
  exact h _ hle

theorem keyCycleProjection_encKeyCycleView (t : ℕ) (view : SE.KeyCycleView) :
    SE.keyCycleProjection t view.table.length (SE.encKeyCycleView t view) =
      SE.publicResiduesWord t view.publicData ++ SE.pairWord t view.challenge := by
  let pub := SE.publicResiduesWord t view.publicData
  let table := view.table.flatMap (SE.pairWord t)
  let chal := SE.pairWord t view.challenge
  have hp : pub.length = 12 * t := length_publicResiduesWord _ _
  have ht : (pub ++ table).length = 12 * t + 8 * t * view.table.length := by
    simp only [List.length_append, hp, table, length_tableWord]
  change ((pub ++ table) ++ chal).take (12 * t) ++
    ((pub ++ table) ++ chal).drop (12 * t + 8 * t * view.table.length) = pub ++ chal
  rw [List.append_assoc pub, List.take_left' hp, ← List.append_assoc pub, List.drop_left' ht]

/-- The challenge and setup draws are independent of the table randomizers. -/
theorem keyCycleView_project (P : SE.PrimeSampler) (π : SE.TransitionParams)
    (challenge : ℕ → ℕ → ℕ → PMF SE.Pair) :
    ((SE.keyCycleView P π challenge).map (SE.encKeyCycleView π.t)).map
      (SE.keyCycleProjection π.t (SE.numMonomials π)) =
      (SE.seddhSetup P (fun _ => π.t) π.ell).bind fun (N, g, x) =>
        (challenge N g x).map fun c =>
          SE.encSEDDHInput π.t (N, g, SE.publicPower N g x, c.1, c.2) := by
  rw [PMF.map_comp]
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
    PMF.pure_map, Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun ⟨N, g, x⟩ => ?_)
  let step := (challenge N g x).map fun c =>
    SE.encSEDDHInput π.t (N, g, SE.publicPower N g x, c.1, c.2)
  change _ = step
  conv_rhs => rw [← PMF.bind_const (SE.sampleTable π N g (SE.publicPower N g x) x
    (SE.uniformRange (N ^ 2))) step]
  apply PMF.bind_congr_on_support
  intro table ht
  rw [← table_length_of_mem_sampleTable π N g (SE.publicPower N g x) x _ ht]
  simp only [step, PMF.map]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  have hproj := keyCycleProjection_encKeyCycleView π.t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩
  change SE.keyCycleProjection π.t table.length _ = _ at hproj
  rw [hproj]
  simp only [SE.encSEDDHInput, SE.publicResiduesWord, SE.pairWord, List.append_assoc, Function.comp_apply]

theorem keyCycleGame_project (P : SE.PrimeSampler) (lam : ℕ) (hp : SE.KeyCycleDefined P lam)
    (z : Bool) :
    (SE.keyCycleGame P lam z).map (SE.keyCycleProjection (SE.params lam).t (SE.params lam).J) =
      SE.tableFreeDDHGame P lam z := by
  classical
  let p := SE.params lam
  have ht := params_seT_of_tests hp.1
  rw [SE.keyCycleGame, keyCycleGameWith_of_defined hp.1 hp.2]
  change ((SE.keyCycleView P p.toTransitionParams (SE.keyCycleChallenge z)).map
    (SE.encKeyCycleView p.toTransitionParams.t)).map
    (SE.keyCycleProjection p.toTransitionParams.t (SE.numMonomials p.toTransitionParams)) = _
  rw [keyCycleView_project, SE.tableFreeDDHGame, ite_eq_left hp]
  change _ = if z then SE.seddhRandom P SE.seT p.ell else SE.seddhReal P SE.seT p.ell
  have hsetup : SE.seddhSetup P SE.seT p.ell = SE.seddhSetup P (fun _ => p.t) p.ell := by
    unfold SE.seddhSetup
    rw [ht]
  cases z
  · change _ = SE.seddhReal P SE.seT p.ell
    unfold SE.seddhReal
    rw [hsetup, ht]
    rfl
  · change _ = SE.seddhRandom P SE.seT p.ell
    unfold SE.seddhRandom
    rw [hsetup, ht]
    rfl

end LevelledHE.Lib.SECycle

end
