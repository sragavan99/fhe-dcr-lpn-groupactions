module

public import LevelledHE.Defs.Chain
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Samplers
import CslibFrontier.Probability.PMF.Bind

/-! Reordering independent draws in the view of the levelled scheme. -/

@[expose] public section

namespace LevelledHE.Lib.Chain

open Cslib

private theorem map_listMapM {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (xs : List α) (f : α → m β) (g : β → γ) :
    List.map g <$> xs.mapM f = xs.mapM (fun a => g <$> f a) := by
  induction xs with
  | nil => simp only [List.mapM_nil, map_pure, List.map_nil]
  | cons x xs ih =>
    simp only [List.mapM_cons, map_bind, map_pure, List.map_cons, bind_map_left]
    simp only [← ih, bind_map_left]

/-- Two independent traversals of the same list can draw together at each index. -/
private theorem evalWith_mapM_pair {α β γ δ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (xs : List α) (f : α → DrawComp β) (g : α → DrawComp γ)
    (k : List β → List γ → DrawComp δ) :
    OracleComp.evalWith o (do
      let bs ← xs.mapM f
      let cs ← xs.mapM g
      k bs cs) =
    OracleComp.evalWith o (do
      let ps ← xs.mapM fun x => do
        let b ← f x
        let c ← g x
        pure (b, c)
      k (ps.map Prod.fst) (ps.map Prod.snd)) := by
  induction xs generalizing k with
  | nil => simp only [List.mapM_nil, pure_bind, List.map_nil]
  | cons x xs ih =>
    simp only [List.mapM_cons, OracleComp.evalWith_bind, OracleComp.evalWith_pure, PMF.bind_bind,
      PMF.pure_bind, List.map_cons]
    refine congrArg (PMF.bind (OracleComp.evalWith o (f x))) (funext fun b => ?_)
    rw [PMF.bind_comm (OracleComp.evalWith o (xs.mapM f)) (OracleComp.evalWith o (g x))]
    refine congrArg (PMF.bind (OracleComp.evalWith o (g x))) (funext fun c => ?_)
    simpa only [OracleComp.evalWith_bind] using ih (fun bs cs => k (b :: bs) (c :: cs))

/-- Under fresh answers the challenge can precede both independent traversals. -/
private theorem evalWith_reorder_groups {α β γ χ δ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (xs : List α) (f : α → DrawComp β) (g : α → DrawComp γ) (challenge : DrawComp χ)
    (k : List β → List γ → χ → DrawComp δ) :
    OracleComp.evalWith o (do
      let bs ← xs.mapM f
      let cs ← xs.mapM g
      let c ← challenge
      k bs cs c) =
    OracleComp.evalWith o (do
      let c ← challenge
      let ps ← xs.mapM fun x => do
        let b ← f x
        let c ← g x
        pure (b, c)
      k (ps.map Prod.fst) (ps.map Prod.snd) c) := by
  have h := evalWith_mapM_pair o xs f g (fun bs cs => challenge >>= k bs cs)
  rw [h]
  simp only [OracleComp.evalWith_bind]
  exact PMF.bind_comm _ _ _

private theorem prime_of_mem_support_exact {t v p : ℕ} {avoid : Option ℕ}
    (h : some p ∈ (SamplerRequest.prime t v avoid).sampler.exact.support) : p.Prime := by
  unfold CappedSampler.exact OracleComp.totalConditionedSome at h
  split at h
  · rw [OracleComp.conditionedSome, PMF.support_filter] at h
    have hp := h.2
    rw [CappedSampler.attemptOption, ProbComp.eval_map, PMF.mem_support_map_iff] at hp
    obtain ⟨q, -, hq⟩ := hp
    split at hq
    · next hgood =>
      injection hq with heq
      subst p
      exact hgood.1
    · cases hq
  · simp only [PMF.support_pure, Set.mem_singleton_iff, reduceCtorEq] at h

private theorem modOf_ne_zero_of_mem_support_drawModulus (o : SamplerRequest → PMF (Option ℕ))
    (ho : ∀ t v avoid p, some p ∈ (o (.prime t v avoid)).support → p.Prime)
    {t v : ℕ} {pq : ℕ × ℕ}
    (h : some pq ∈ OracleComp.supportWith (fun q => (o q).support) (drawModulus t v)) :
    modOf pq ≠ 0 := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨p, hp, h⟩ := h
  cases p with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨q, hq, h⟩ := h
    cases q with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa only [OracleComp.supportWith_pure,
        Set.mem_singleton_iff, Option.some.injEq] using h
      subst pq
      exact Nat.mul_ne_zero (ho t v none p hp).ne_zero (ho t v (some p) q hq).ne_zero

private theorem first_boundary_modulus_ne_zero (o : SamplerRequest → PMF (Option ℕ))
    (ho : ∀ t v avoid p, some p ∈ (o (.prime t v avoid)).support → p.Prime)
    {L t v : ℕ} {raw : List (Option (ℕ × ℕ))} {bnd : List (ℕ × ℕ)}
    (hr : raw ∈ (OracleComp.evalWith o ((List.range (L + 1)).mapM fun _ => drawModulus t v)).support)
    (hb : raw.mapM id = some bnd) : modOf (bnd.getD 0 (0, 0)) ≠ 0 := by
  rw [OracleComp.support_evalWith] at hr
  have h := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hr
  cases hrange : List.range (L + 1) with
  | nil =>
    have hl := congrArg List.length hrange
    simp at hl
  | cons i is =>
    rw [hrange] at h
    cases h with
    | cons h0 hs =>
      cases (List.mapM_eq_some_iff_forall₂.mp hb) with
      | cons h1 ht =>
        simp only [id_eq] at h1
        exact modOf_ne_zero_of_mem_support_drawModulus o ho (h1 ▸ h0)

private theorem map_fst_drawTransition (P : SchemeParams) (N N' : ℕ) :
    Prod.fst <$> drawTransition P N N' = (do
      let m ← drawMasked P fun i => (decExp N P.toTransitionParams.Q).testBit i
      let mons ← drawMonomials P.toTransitionParams N' m.2.1
      pure (⟨N, N', m.1, m.2.2, mons⟩ : TransitionData)) := by
  simp only [drawTransition, map_bind, map_pure]

/-- The view has the chain law for any independent oracle answers whose successful prime
requests return primes. -/
private theorem evalWith_view_eq_chainView (o : SamplerRequest → PMF (Option ℕ))
    (ho : ∀ t v avoid p, some p ∈ (o (.prime t v avoid)).support → p.Prime)
    (S : LevelledSetup) (lam L : ℕ) (b : Bool) :
    OracleComp.evalWith o (S.view lam L b) = OracleComp.evalWith o (S.chainView lam L b) := by
  by_cases hT : S.Tests lam
  · simp only [LevelledSetup.view, LevelledSetup.keyGen, LevelledSetup.chainView, ite_eq_left hT,
      bind_assoc, OracleComp.evalWith_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rawBoundary hBoundary
    congr 1
    funext rawInner
    cases hb : rawBoundary.mapM id with
    | none => simp only [Keys.dummy, LevelledSetup.enc, ite_eq_left hT,
        OracleComp.evalWith_pure, PMF.pure_bind, eq_self, ite_true]
    | some bnd =>
      cases hi : rawInner.mapM (·.mapM id) with
      | none => simp only [Keys.dummy, LevelledSetup.enc, ite_eq_left hT,
          OracleComp.evalWith_pure, PMF.pure_bind, eq_self, ite_true]
      | some inn =>
        have hN := first_boundary_modulus_ne_zero o ho hBoundary hb
        simp only [LevelledSetup.enc, ite_eq_left hT, OracleComp.evalWith_bind,
          OracleComp.evalWith_pure, PMF.bind_bind, PMF.pure_bind, ite_eq_right hN,
          map_eq_pure_bind]
        let P := S.prm lam
        let M (ι : ℕ) := modOf (bnd.getD ι (0, 0))
        let N (ι h : ℕ) := if h < P.Gamma then modOf ((inn.getD ι []).getD h (0, 0))
          else M (ι + 1)
        let keyBits (ι : ℕ) := drawKeyBits P.t (N ι 0) fun i => (decExpOne (M ι)).testBit i
        let trans (ι : ℕ) := (List.range P.Gamma).mapM fun h =>
          drawTransition P (N ι h) (N ι (h + 1))
        let publicTrans (ι : ℕ) := (List.range P.Gamma).mapM fun h => do
          let m ← drawMasked P fun i => (decExp (N ι h) P.toTransitionParams.Q).testBit i
          let mons ← drawMonomials P.toTransitionParams (N ι (h + 1)) m.2.1
          pure (⟨N ι h, N ι (h + 1), m.1, m.2.2, mons⟩ : TransitionData)
        let finish (bits : List (List ℕ)) (keys : List (List TransitionData)) (c : ℕ) : DrawComp View :=
          pure ⟨.modulus (M 0), .key
            { boundary := (List.range (L + 1)).map M
              inner := (List.range L).map fun ι => (List.range P.Gamma).map (N ι)
              keyBits := bits
              transitions := keys }, writeBits (4 * P.t) c⟩
        have htrans : List.map (List.map Prod.fst) <$> (List.range L).mapM trans =
            (List.range L).mapM publicTrans := by
          simp only [trans, publicTrans, map_listMapM, map_fst_drawTransition]
        have h := evalWith_reorder_groups o (List.range L) keyBits publicTrans
          (drawCleanBit P.t (M 0) b) finish
        simp only [← htrans, bind_map_left] at h
        simpa only [P, M, N, keyBits, trans, publicTrans, finish, LevelledSetup.tp,
          OracleComp.evalWith_bind, OracleComp.evalWith_pure] using h
  · simp only [LevelledSetup.view, LevelledSetup.keyGen, LevelledSetup.chainView, ite_eq_right hT,
      pure_bind, LevelledSetup.enc, Keys.clear]

/-- The capped draws give the same law in KeyGen order and chain order. -/
theorem eval_run_view_eq_chainView (S : LevelledSetup) (lam L : ℕ) (b : Bool) :
    ProbComp.eval (DrawComp.run (S.view lam L b)) =
      ProbComp.eval (DrawComp.run (S.chainView lam L b)) := by
  simp only [DrawComp.run, cappedRun, ProbComp.eval_interpret, ← OracleComp.evalWith_eq_interpret]
  exact evalWith_view_eq_chainView _
    (fun _ _ _ _ h => (Sanity.Samplers.good_of_mem_support_prime h).1) S lam L b

/-- The exact draws give the same law in KeyGen order and chain order. -/
theorem exactEval_view_eq_chainView (S : LevelledSetup) (lam L : ℕ) (b : Bool) :
    DrawComp.exactEval (S.view lam L b) = DrawComp.exactEval (S.chainView lam L b) :=
  evalWith_view_eq_chainView _ (fun _ _ _ _ h => prime_of_mem_support_exact h) S lam L b

end LevelledHE.Lib.Chain

end
