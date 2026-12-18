module

public import LevelledHE.Lib.SECycle.AcyclicLaw
public import LevelledHE.Lib.SECycle.Wiring
public import LevelledHE.Lib.SELevelled.Distribution
public import LevelledHE.Statements.lem_se_admissible
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import CslibFrontier.Foundations.Control.Monad.MapM

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SE
open Lib.SESecurity Lib.SELevelled
open scoped ENNReal

theorem keyCycleSamplingError_nonneg (P : PrimeSampler) {p : SE.SchemeParams} (ht : p.t ∈ P.lengths) :
    0 ≤ SE.keyCycleSamplingError P p := by
  unfold SE.keyCycleSamplingError
  exact add_nonneg (setupError_nonneg P ht) (by positivity)

/-- Once the setup has been chosen, the short exponent has its exact law. -/
private theorem closeTo_drawClosedSecret (hs : Statements.lem_se_samplers) (P : PrimeSampler)
    (t ell : ℕ) (ht : 64 ≤ t) (htP : t ∈ P.lengths) :
    CloseTo (ProbComp.eval (drawClosedSecret P t ell))
      ((seddhSetup P (fun _ => t) ell).map fun (N, g, x) => some (⟨N, g, publicPower N g x⟩, x))
      (ENNReal.ofReal (setupError P t)) := by
  have hsetup := (hs.2.2.2.2 P t ht htP).2
  let withBase (o : Option (ℕ × ℕ)) := o.map fun (N, gamma) => (N, baseFromSeed N gamma)
  have h := (hsetup.map withBase).bind_left (fun o => ProbComp.eval (closedSecretFrom ell o).run)
  simp only [drawClosedSecret, ProbComp.eval_bind, drawModulusAndBase, ProbComp.eval_map,
    seddhSetup, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, withBase, Option.map_some] at h ⊢
  convert h using 1
  apply congrArg (PMF.bind _)
  funext ⟨N, gamma⟩
  simp only [closedSecretFrom, eval_draw_bind, eval_draw_pure, capped_drawBits_eq_uniformRange, PMF.map, Function.comp_def]

theorem lam_pos_of_tests {lam : ℕ} (ht : SE.SetupTests lam) : 1 ≤ lam := by
  by_contra! h
  have he : lam = 0 := by omega
  subst lam
  have hg := ht.t_ge
  change 64 ≤ (1 : ℕ) at hg
  omega

private theorem freshEnc_of_setup (ha : Statements.lem_se_admissible) {lam N g x : ℕ}
    (ht : SE.SetupTests lam) (hN : IsModulus (SE.params lam).t N) (hg : g < N ^ 2) (b : Bool) :
    let p := SE.params lam
    let pub : PublicData := ⟨N, g, publicPower N g x⟩
    ProbComp.eval (freshEnc lam (publicKeyWord p.t pub) b).run =
      (ProbComp.eval (drawRange p.t (N ^ 2)).run).map fun r =>
        pairWord p.t (encryptPair N g (publicPower N g x) ((N / 2 * b.toNat : ℕ) : ℤ) r) := by
  let p := SE.params lam
  let pub : PublicData := ⟨N, g, publicPower N g x⟩
  have hNpos := (Lib.Paillier.one_lt_and_odd_of_isModulus (by have hh := ht.t_ge; omega) hN).1.pos
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hNpos.ne'⟩
  have hkey := ((ha lam (lam_pos_of_tests ht)).2.2 ht).2.2.2.1 N hN
  have hread : readPublicKey p.toTransitionParams (publicKeyWord p.t pub) = some pub :=
    readPublicKey_publicKeyWord hkey hg (ZMod.val_lt ((g : ZMod (N ^ 2)) ^ x))
  have hpass : paramsTestsPass lam = true := decide_eq_true ht
  change ProbComp.eval (freshEnc lam (publicKeyWord p.t pub) b).run = _
  simp only [freshEnc, hpass, ite_true]
  change ProbComp.eval (freshEncAt p.toTransitionParams (publicKeyWord p.t pub) b).run = _
  rw [freshEncAt, hread]
  simp only [drawPair, eval_draw_map, PMF.map_comp, Function.comp_def, pub]
  rfl

private theorem closedSecret_exact_support {P : PrimeSampler} {t ell : ℕ} (ht : t ∈ P.lengths)
    {o : Option (PublicData × ℕ)}
    (ho : o ∈ ((seddhSetup P (fun _ => t) ell).map fun (N, g, x) =>
      some (⟨N, g, publicPower N g x⟩, x)).support) :
    ∃ N g x : ℕ, o = some (⟨N, g, publicPower N g x⟩, x) ∧ IsModulus t N ∧ g < N ^ 2 := by
  rw [PMF.mem_support_map_iff] at ho
  obtain ⟨⟨N, g, x⟩, hdraw, rfl⟩ := ho
  obtain ⟨hN, γ, rfl⟩ := seddhSetup_support ht hdraw
  have hpos := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hN).1.pos
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
  exact ⟨N, baseFromSeed N (γ : ZMod (N ^ 2)).val, x, rfl, hN, ZMod.val_lt _⟩

private theorem acyclic_word_canonical (t N g x : ℕ) (c : SE.Pair) :
    acyclicViewWord t (publicKeyWord t ⟨N, g, publicPower N g x⟩) (pairWord t c) =
      true :: encSEDDHInput t (N, g, publicPower N g x, c.1, c.2) := by
  have hlen : (publicKeyWord t ⟨N, g, publicPower N g x⟩ ++ pairWord t c).length = 1 + 20 * t := by
    simp only [List.length_append, publicKeyWord, List.length_cons, length_publicResiduesWord, length_pairWord]
    omega
  unfold acyclicViewWord Lib.Main.padWord
  rw [List.take_of_length_le hlen.le, hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
  simp only [publicKeyWord, List.cons_append, publicResiduesWord, pairWord, encSEDDHInput, List.append_assoc]

theorem acyclicINDCPALaw_closeTo_exact (hs : Statements.lem_se_samplers)
    (ha : Statements.lem_se_admissible) (P : PrimeSampler) (lam : ℕ) (hp : KeyCycleDefined P lam)
    (b : Bool) :
    let p := SE.params lam
    CloseTo (acyclicINDCPALaw P lam b) ((acyclicExactBitLaw P p.t p.ell b).map (List.cons true))
      (ENNReal.ofReal (SE.keyCycleSamplingError P p)) := by
  let p := SE.params lam
  let X : PMF (Option (PublicData × ℕ)) := (seddhSetup P (fun _ => p.t) p.ell).map fun (N, g, x) =>
    some (⟨N, g, publicPower N g x⟩, x)
  let cap : Option (PublicData × ℕ) → PMF (List Bool) := fun o =>
    let pk := o.elim [false] (fun d => publicKeyWord p.t d.1)
    (ProbComp.eval (freshEnc lam pk b).run).map (acyclicViewWord p.t pk)
  let exactLaw : Option (PublicData × ℕ) → PMF (List Bool) := fun o => match o with
    | none => PMF.pure []
    | some (pub, _) => (uniformRange (pub.N ^ 2)).map fun r =>
      acyclicViewWord p.t (publicKeyWord p.t pub)
        (pairWord p.t (encryptPair pub.N pub.g pub.h ((pub.N / 2 * b.toNat : ℕ) : ℤ) r))
  have hset : CloseTo (ProbComp.eval (drawClosedSecret P p.t p.ell)) X
      (ENNReal.ofReal (setupError P p.t)) := closeTo_drawClosedSecret hs P p.t p.ell hp.1.t_ge hp.2
  have hcap : acyclicINDCPALaw P lam b = (ProbComp.eval (drawClosedSecret P p.t p.ell)).bind cap := by
    have hpass : paramsTestsPass lam = true := decide_eq_true hp.1
    simp only [acyclicINDCPALaw, acyclicKeyGen, hpass, ite_true, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, p]
    congr 1
    funext o
    cases o with
    | none =>
      dsimp only [cap, Option.elim_none]
      rw [ProbComp.eval_pure, PMF.pure_bind]
      rfl
    | some d =>
      obtain ⟨pub, x⟩ := d
      dsimp only [cap, Option.elim_some]
      rw [ProbComp.eval_pure, PMF.pure_bind]
      rfl
  have hex : (acyclicExactBitLaw P p.t p.ell b).map (List.cons true) = X.bind exactLaw := by
    simp only [acyclicExactBitLaw, X, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      exactLaw, acyclic_word_canonical, keyCycleCpaChallenge]
  have hclose := hset.bind (f := cap) (g := exactLaw) (δ := ENNReal.ofReal (rangeDrawError p.t))
    (fun o ho => by
      obtain ⟨N, g, x, rfl, hN, hg⟩ := closedSecret_exact_support (P := P) hp.2 ho
      dsimp only [cap, exactLaw, Option.elim_some]
      rw [freshEnc_of_setup ha hp.1 hN hg]
      have hN' := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ hp.2) hN).1
      have hbelow := closeTo_capped_drawRange_uniformRange hs hp.1.t_ge (m := N ^ 2) (by nlinarith)
      simpa only [PMF.map_comp, Function.comp_def] using
        hbelow.map (fun r => acyclicViewWord p.t (publicKeyWord p.t ⟨N, g, publicPower N g x⟩)
          (pairWord p.t (encryptPair N g (publicPower N g x) ((N / 2 * b.toNat : ℕ) : ℤ) r))))
  change CloseTo (acyclicINDCPALaw P lam b) ((acyclicExactBitLaw P p.t p.ell b).map (List.cons true)) _
  rw [hcap, hex]
  apply hclose.mono
  rw [← ENNReal.ofReal_add (setupError_nonneg P hp.2) (rangeDrawError_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold SE.keyCycleSamplingError rangeDrawError
  change setupError P p.t + (2 : ℝ) ^ (-((p.t : ℝ) ^ 2)) ≤
    setupError P p.t + (p.J + 1 : ℕ) * (2 : ℝ) ^ (-((p.t : ℝ) ^ 2))
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos p.J))

/-- Two comparisons for corresponding challenge bits cost at most twice their common
error in the real-valued acceptance gap. -/
theorem wordAdvantage_abs_sub_le_closeTo {X₀ X₁ Y₀ Y₁ : PMF (List Bool)} {err : ℝ}
    (herr : 0 ≤ err) (h₀ : CloseTo X₀ Y₀ (ENNReal.ofReal err))
    (h₁ : CloseTo X₁ Y₁ (ENNReal.ofReal err)) (A : List Bool → ProbComp Bool) :
    |(SE.wordAdvantage X₀ X₁ A : ℝ) - (SE.wordAdvantage Y₀ Y₁ A : ℝ)| ≤ 2 * err := by
  let p (X : PMF (List Bool)) := (distinguishingGame X A).succProbability
  have hone {X Y : PMF (List Bool)} (h : CloseTo X Y (ENNReal.ofReal err)) :
      |(p X : ℝ) - p Y| ≤ err := by
    let δ := Real.toNNReal err
    have hδ : (δ : ℝ) = err := Real.coe_toNNReal _ herr
    have h' : CloseTo X Y (δ : ℝ≥0∞) := by simpa only [← ENNReal.ofReal_coe_nnreal, hδ] using h
    have he := NNReal.coe_le_coe.mpr (Lib.FHE.distinguishing_advantage_le_close h' A)
    simpa only [hδ, Game.coe_advantage, p] using he
  have hdist := dist_dist_dist_le (p X₀ : ℝ) (p X₁ : ℝ) (p Y₀ : ℝ) (p Y₁ : ℝ)
  have h := hdist.trans (add_le_add (hone h₀) (hone h₁))
  simpa only [Real.dist_eq, two_mul, SE.wordAdvantage, Game.coe_advantage, p] using h

theorem wordAdvantage_map {X Y : PMF (List Bool)} (f : List Bool → List Bool)
    (A : List Bool → ProbComp Bool) :
    SE.wordAdvantage (X.map f) (Y.map f) A = SE.wordAdvantage X Y (A ∘ f) := by
  simp only [SE.wordAdvantage, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_map, Function.comp_def]

private theorem wordAdvantage_triangle (X Y Z : PMF (List Bool)) (A : List Bool → ProbComp Bool) :
    SE.wordAdvantage X Z A ≤ SE.wordAdvantage X Y A + SE.wordAdvantage Y Z A := by
  exact Game.advantage_triangle _ _ _

theorem acyclicINDCPALaw_advantage (hs : Statements.lem_se_samplers) (ha : Statements.lem_se_admissible)
    (P : PrimeSampler) (lam : ℕ) (hp : KeyCycleDefined P lam) (A : List Bool → ProbComp Bool) :
    let p := SE.params lam
    let X := seddhReal P seT p.ell
    let Y := seddhRandom P seT p.ell
    let f := List.cons true
    (SE.wordAdvantage (acyclicINDCPALaw P lam false) (acyclicINDCPALaw P lam true) A : ℝ) ≤
      (SE.wordAdvantage X Y (A ∘ f) : ℝ) +
      (SE.wordAdvantage X Y (A ∘ f ∘ keyCycleShift p.t) : ℝ) + 2 * SE.keyCycleSamplingError P p := by
  let p := SE.params lam
  let X := seddhReal P (fun _ => p.t) p.ell
  let Y := seddhRandom P (fun _ => p.t) p.ell
  let f := List.cons true
  let s := keyCycleShift p.t
  let Xb := acyclicExactBitLaw P p.t p.ell
  have hzero : Xb false = X := acyclicExactBitLaw_zero P p.t p.ell hp.2
  have hone : X.map s = Xb true := acyclicExactBitLaw_map_shift P p.t p.ell hp.2 false
  have hY : Y.map s = Y := acyclicExactBitLaw_map_shift P p.t p.ell hp.2 true
  have hcap := wordAdvantage_abs_sub_le_closeTo (keyCycleSamplingError_nonneg P hp.2)
    (acyclicINDCPALaw_closeTo_exact hs ha P lam hp false) (acyclicINDCPALaw_closeTo_exact hs ha P lam hp true) A
  change |(SE.wordAdvantage (acyclicINDCPALaw P lam false) (acyclicINDCPALaw P lam true) A : ℝ) -
    (SE.wordAdvantage ((Xb false).map f) ((Xb true).map f) A : ℝ)| ≤ 2 * SE.keyCycleSamplingError P p at hcap
  rw [hzero, ← hone, wordAdvantage_map] at hcap
  have htri := wordAdvantage_triangle X Y (X.map s) (A ∘ f)
  have hsym : SE.wordAdvantage Y (X.map s) (A ∘ f) = SE.wordAdvantage (X.map s) Y (A ∘ f) :=
    Game.advantage_comm _ _
  rw [hsym, ← hY, wordAdvantage_map, hY] at htri
  have htri' := NNReal.coe_le_coe.mpr htri
  push_cast at htri'
  have ht : seT p.ell = p.t := params_seT_of_tests hp.1
  have hX : seddhReal P seT p.ell = X := by unfold seddhReal seddhSetup X; rw [ht]; rfl
  have hY' : seddhRandom P seT p.ell = Y := by unfold seddhRandom seddhSetup Y; rw [ht]; rfl
  change _ ≤ (SE.wordAdvantage (seddhReal P seT p.ell) (seddhRandom P seT p.ell) (A ∘ f) : ℝ) +
    (SE.wordAdvantage (seddhReal P seT p.ell) (seddhRandom P seT p.ell) (A ∘ f ∘ s) : ℝ) +
      2 * SE.keyCycleSamplingError P p
  rw [hX, hY']
  have hcomp : (A ∘ f) ∘ s = A ∘ f ∘ s := rfl
  rw [hcomp] at htri'
  linarith only [(abs_le.mp hcap).2, htri']

private theorem closeTo_tableLaw {π : SE.TransitionParams} {N g h x : ℕ} {r₀ r₁ : PMF ℕ}
    {δ : ℝ≥0∞} (hr : CloseTo r₀ r₁ δ) :
    CloseTo (SE.sampleTable π N g h x r₀) (SE.sampleTable π N g h x r₁) (SE.numMonomials π * δ) := by
  let rows := SE.dictionaryList π
  let draw (r : PMF ℕ) (I : Finset (SE.Var π)) := r.map (encryptPair N g h (SE.monomialValue x I))
  change CloseTo (rows.mapM (draw r₀)) (rows.mapM (draw r₁)) _
  rw [← length_dictionaryList π]
  change CloseTo (rows.mapM (draw r₀)) (rows.mapM (draw r₁)) (rows.length * δ)
  induction rows with
  | nil => simpa only [List.mapM_nil, PMF.monad_pure_eq_pure, List.length_nil, Nat.cast_zero, zero_mul] using
      (CloseTo.refl (PMF.pure ([] : List SE.Pair)))
  | cons I rows ih =>
    simp only [List.mapM_cons, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ δ]
    exact (hr.map (encryptPair N g h (SE.monomialValue x I))).bind fun c _ =>
      ih.bind_left (fun cs => PMF.pure (c :: cs))

private theorem eval_run_drawTransition (π : SE.TransitionParams) (N g h x : ℕ) :
    (SE.drawTransition π N g h x).run.eval =
      (SE.sampleTable π N g h x (drawRange π.t (N ^ 2)).run.eval).map (SE.TransitionData.mk N) := by
  simp only [SE.drawTransition, eval_draw_bind, eval_draw_pure]
  congr 1
  let oracle := fun q : SE.SamplerRequest => q.sampler.run.eval
  have hhom : IsMonadHom SE.DrawComp PMF
      (fun {α : Type} (program : SE.DrawComp α) => OracleComp.evalWith oracle program) :=
    OracleComp.isMonadHom_evalWith oracle
  simp only [eval_draw, SE.sampleTable, hhom.map_listMapM, OracleComp.evalWith_map, Function.comp_def, oracle]
  rfl

private theorem closed_word_canonical (π : SE.TransitionParams) (pub : PublicData) (x : ℕ)
    (table : List SE.Pair) (c : SE.Pair) (hJ : table.length = SE.numMonomials π) :
    closedViewWord π.t (SE.numMonomials π) (ClosedKey.words (π := π) ⟨pub, x, table⟩) (pairWord π.t c) =
      SE.keyCycleReformat π.t (SE.encKeyCycleView π.t ⟨pub, table, c⟩) := by
  let pk := publicKeyWord π.t pub
  let evk := closedEvaluationWord π.t pub table
  let w := pk ++ evk ++ pairWord π.t c
  have hwl : w.length = SE.closedViewWidth π.t (SE.numMonomials π) := by
    simp only [w, pk, evk, closedEvaluationWord, publicKeyWord, List.length_append, List.length_cons,
      length_publicResiduesWord, length_tableWord, length_pairWord, SE.closedViewWidth, hJ]
    omega
  have hprefix : (SE.encKeyCycleView π.t ⟨pub, table, c⟩).take (12 * π.t) = publicResiduesWord π.t pub := by
    unfold SE.encKeyCycleView
    rw [List.append_assoc, List.take_left' (length_publicResiduesWord _ _)]
  change Lib.Main.padWord (SE.closedViewWidth π.t (SE.numMonomials π)) w = _
  unfold Lib.Main.padWord
  rw [List.take_of_length_le hwl.le, hwl, Nat.sub_self, List.replicate_zero, List.append_nil]
  unfold SE.keyCycleReformat
  rw [hprefix]
  simp only [w, pk, evk, publicKeyWord, closedEvaluationWord, SE.encKeyCycleView, List.cons_append, List.append_assoc]

private theorem exactTableWordLaw (π : SE.TransitionParams) (N g x : ℕ) (b : Bool) :
    let pub : PublicData := ⟨N, g, publicPower N g x⟩
    let below := uniformRange (N ^ 2)
    let tables := SE.sampleTable π N g pub.h x below
    let row (r : ℕ) := encryptPair N g pub.h ((N / 2 * b.toNat : ℕ) : ℤ) r
    tables.bind (fun table => below.bind (fun r => PMF.pure
      (SE.keyCycleReformat π.t (SE.encKeyCycleView π.t ⟨pub, table, row r⟩)))) =
      tables.bind (fun table => below.bind (fun r => PMF.pure
        (closedViewWord π.t (SE.numMonomials π) (ClosedKey.words (π := π) ⟨pub, x, table⟩)
          (pairWord π.t (row r))))) := by
  dsimp only
  apply PMF.bind_congr_on_support
  intro table htable
  have hJ := table_length_of_mem_sampleTable π N g (publicPower N g x) x (uniformRange (N ^ 2)) htable
  apply congrArg (PMF.bind (uniformRange (N ^ 2)))
  funext r
  exact congrArg PMF.pure (closed_word_canonical π ⟨N, g, publicPower N g x⟩ x table _ hJ).symm

theorem closedINDCPALaw_closeTo_exact (hs : Statements.lem_se_samplers)
    (ha : Statements.lem_se_admissible) (P : PrimeSampler) (lam : ℕ) (hp : KeyCycleDefined P lam)
    (b : Bool) :
    let p := SE.params lam
    CloseTo (closedINDCPALaw P lam b) ((keyCycleCpaGame P lam b).map (SE.keyCycleReformat p.t))
      (ENNReal.ofReal (SE.keyCycleSamplingError P p)) := by
  let p := SE.params lam
  let π := p.toTransitionParams
  let X : PMF (Option (PublicData × ℕ)) := (seddhSetup P (fun _ => p.t) p.ell).map fun (N, g, x) =>
    some (⟨N, g, publicPower N g x⟩, x)
  let capOut (kb : SE.ClosedKeys) : PMF (List Bool) :=
    (ProbComp.eval (freshEnc lam kb.pk b).run).map (closedViewWord p.t p.J kb)
  let cap : Option (PublicData × ℕ) → PMF (List Bool) := fun o => match o with
    | none => capOut ⟨[false], [false], [false]⟩
    | some (pub, x) => (SE.drawTransition π pub.N pub.g pub.h x).run.eval.bind fun d =>
      capOut (ClosedKey.words (π := π) ⟨pub, x, d.monomials⟩)
  let out (pub : PublicData) (x : ℕ) (table : List SE.Pair) (r : ℕ) : List Bool :=
    closedViewWord p.t p.J (ClosedKey.words (π := π) ⟨pub, x, table⟩)
      (pairWord p.t (encryptPair pub.N pub.g pub.h ((pub.N / 2 * b.toNat : ℕ) : ℤ) r))
  let exactLaw : Option (PublicData × ℕ) → PMF (List Bool) := fun o => match o with
    | none => PMF.pure []
    | some (pub, x) => (SE.sampleTable π pub.N pub.g pub.h x (uniformRange (pub.N ^ 2))).bind fun table =>
      (uniformRange (pub.N ^ 2)).map (out pub x table)
  have hset : CloseTo (ProbComp.eval (drawClosedSecret P p.t p.ell)) X
      (ENNReal.ofReal (setupError P p.t)) := closeTo_drawClosedSecret hs P p.t p.ell hp.1.t_ge hp.2
  have hcap : closedINDCPALaw P lam b = (ProbComp.eval (drawClosedSecret P p.t p.ell)).bind cap := by
    have hpass : paramsTestsPass lam = true := decide_eq_true hp.1
    simp only [closedINDCPALaw, SE.closedKeyGen, SE.closedKeyGenAt, hpass, ite_true, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, p]
    congr 1
    funext o
    cases o with
    | none =>
      dsimp only [cap, capOut]
      rw [ProbComp.eval_pure, PMF.pure_bind]
      rfl
    | some d =>
      obtain ⟨pub, x⟩ := d
      dsimp only [cap, capOut]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rfl
  have hex : (keyCycleCpaGame P lam b).map (SE.keyCycleReformat p.t) = X.bind exactLaw := by
    rw [keyCycleCpaGame, keyCycleGameWith_of_defined (π := π) hp.1 hp.2]
    simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, X, Function.comp_def,
      exactLaw, keyCycleCpaChallenge, PMF.map, PMF.bind_bind, PMF.pure_bind]
    apply congrArg (PMF.bind (seddhSetup P (fun _ => p.t) p.ell))
    funext ⟨N, g, x⟩
    exact exactTableWordLaw π N g x b
  let δ := ENNReal.ofReal (rangeDrawError p.t)
  have hclose := hset.bind (f := cap) (g := exactLaw) (δ := (p.J : ℝ≥0∞) * δ + δ)
    (fun o ho => by
      obtain ⟨N, g, x, rfl, hN, hg⟩ := closedSecret_exact_support (P := P) hp.2 ho
      dsimp only [cap, exactLaw, capOut]
      rw [eval_run_drawTransition, PMF.bind_map]
      have hN' := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ hp.2) hN).1
      have hr : CloseTo (drawRange p.t (N ^ 2)).run.eval (uniformRange (N ^ 2)) δ :=
        closeTo_capped_drawRange_uniformRange hs hp.1.t_ge (m := N ^ 2) (by nlinarith)
      have htable := closeTo_tableLaw (π := π) (N := N) (g := g) (h := publicPower N g x) (x := x) hr
      apply htable.bind
      intro table _
      have hfresh := freshEnc_of_setup (x := x) ha hp.1 hN hg b
      change CloseTo ((freshEnc lam (publicKeyWord p.t ⟨N, g, publicPower N g x⟩) b).run.eval.map
        (closedViewWord p.t p.J (ClosedKey.words (π := π) ⟨⟨N, g, publicPower N g x⟩, x, table⟩))) _ δ
      rw [hfresh, PMF.map_comp]
      exact hr.map (out ⟨N, g, publicPower N g x⟩ x table))
  change CloseTo (closedINDCPALaw P lam b) ((keyCycleCpaGame P lam b).map (SE.keyCycleReformat p.t)) _
  rw [hcap, hex]
  have herr : ENNReal.ofReal (SE.keyCycleSamplingError P p) =
      ENNReal.ofReal (setupError P p.t) + ((p.J : ℝ≥0∞) * δ + δ) := by
    change ENNReal.ofReal (setupError P p.t + (p.J + 1 : ℕ) * rangeDrawError p.t) = _
    rw [ENNReal.ofReal_add (setupError_nonneg P hp.2) (mul_nonneg (Nat.cast_nonneg _) (rangeDrawError_nonneg _)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rwa [herr]

end LevelledHE.Lib.SECycle

end
