module

public import LevelledHE.Sanity.Chain
public import LevelledHE.Sanity.Samplers
public import LevelledHE.Sanity.Params
public import LevelledHE.Lib.Efficiency.MonomialStructure

/-! Lengths and entry bounds for lists in the support of key generation. Adapted from the
first version's `Lib/EfficiencyAlt/KeyGenLengthSupport.lean` for the field-specific cap. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Sanity.Chain

/-- Dimensions and entry bounds for one public transition key. -/
structure TransitionBounds (P : SchemeParams) (D : ℕ) (key : TransitionData) : Prop where
  modulus_lt : key.N < 2 ^ (2 * P.t)
  next_modulus_lt : key.N' < 2 ^ (2 * P.t)
  matrices_length : key.A.length ≤ P.Rlist.length
  matrix_rows : ∀ matrix ∈ key.A,
    matrix.length = 4 * P.t ∧ ∀ row ∈ matrix,
      row.length ≤ D ∧ ∀ a ∈ row, a < 2 ^ P.t
  exponents_length : key.y.length ≤ P.Rlist.length
  exponent_rows : ∀ row ∈ key.y, row.length = 4 * P.t ∧ ∀ a ∈ row, a < 2 ^ P.t
  monomials_length : key.monomials.length = numMonomials P.toTransitionParams
  monomials_lt : ∀ c ∈ key.monomials, c < 2 ^ (4 * P.t)

/-- Dimensions and entry bounds for an ordinary evaluation key. -/
structure EvaluationKeyBounds (P : SchemeParams) (D L : ℕ) (key : EvalKey) : Prop where
  boundary_length : key.boundary.length = L + 1
  boundary_lt : ∀ N ∈ key.boundary, N < 2 ^ (2 * P.t)
  inner_length : key.inner.length = L
  inner_rows : ∀ row ∈ key.inner, row.length = P.Gamma ∧ ∀ N ∈ row, N < 2 ^ (2 * P.t)
  bits_length : key.keyBits.length = L
  bits_rows : ∀ row ∈ key.keyBits, row.length = 4 * P.t ∧ ∀ c ∈ row, c < 2 ^ (4 * P.t)
  transitions_length : key.transitions.length = L
  transitions_rows : ∀ row ∈ key.transitions, row.length = P.Gamma ∧
    ∀ key ∈ row, TransitionBounds P D key

private noncomputable abbrev CappedSupport (q : SamplerRequest) : Set (Option ℕ) :=
  (ProbComp.eval q.sampler.run).support

private theorem support_mapM {α β : Type} {f : α → DrawComp β} {xs : List α} {ys : List β}
    (h : ys ∈ OracleComp.supportWith CappedSupport (xs.mapM f)) :
    ys.length = xs.length ∧ ∀ b ∈ ys, ∃ a ∈ xs, b ∈ OracleComp.supportWith CappedSupport (f a) := by
  have hF := forall₂_of_mem_supportWith_mapM f xs ys h
  refine ⟨hF.length_eq.symm, ?_⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < xs.length := hF.length_eq.symm ▸ hi
  exact ⟨xs[i], List.getElem_mem _, forall₂_getElem hF i hi' hi⟩

private theorem some_mem_of_mem_mapM_id {α : Type} {l : List (Option α)} {l' : List α}
    (h : l.mapM id = some l') {a : α} (ha : a ∈ l') : some a ∈ l := by
  induction l generalizing l' with
  | nil => simp at h; subst l'; simp at ha
  | cons o l ih =>
    cases o with
    | none => simp [List.mapM_cons] at h
    | some b =>
      simp only [List.mapM_cons, id_eq] at h
      cases he : l.mapM id with
      | none => simp [he] at h
      | some bs =>
        simp [he] at h
        subst l'
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih he ha)

private theorem mem_of_mem_mapM {α β : Type} (f : α → Option β) {l : List α} {l' : List β}
    (h : l.mapM f = some l') {b : β} (hb : b ∈ l') : ∃ a ∈ l, f a = some b := by
  have hm : (l.map f).mapM id = some l' := by simpa only [List.mapM_map, Function.id_comp] using h
  exact List.mem_map.mp (some_mem_of_mem_mapM_id hm hb)

private theorem getD_satisfies {α : Type} {l : List α} {P : α → Prop} (h : ∀ a ∈ l, P a)
    (i : ℕ) {d : α} (hd : P d) : P (l.getD i d) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact hd

private theorem prime_lt_of_mem_capped {t v : ℕ} {avoid : Option ℕ} {p : ℕ} (ht : 1 ≤ t)
    (h : some p ∈ CappedSupport (.prime t v avoid)) : p < 2 ^ t := by
  change some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support at h
  rw [ProbComp.support_eval] at h
  unfold CappedSampler.run at h
  let _ := (SamplerRequest.prime t v avoid).sampler.decGood
  have htrial := (OracleComp.mem_supportWith_retry h).2
  have hp : p ∈ (ProbComp.eval (primeAttempt t)).support := by
    rw [ProbComp.support_eval]
    exact htrial
  have hprob : ProbComp.eval (primeAttempt t) p ≠ 0 := hp
  by_contra hbig
  rw [Sanity.Samplers.eval_primeAttempt t ht, ite_eq_right (fun hp => hbig hp.2)] at hprob
  exact hprob rfl

private theorem factors_lt_of_mem_capped {t v : ℕ} {pq : ℕ × ℕ} (ht : 1 ≤ t)
    (h : some pq ∈ OracleComp.supportWith CappedSupport (drawModulus t v)) :
    pq.1 < 2 ^ t ∧ pq.2 < 2 ^ t := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨a, ha', h⟩ := h
    cases a with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa using h
      subst pq
      exact ⟨prime_lt_of_mem_capped ht ha, prime_lt_of_mem_capped ht ha'⟩

private theorem modulus_lt_of_factors_lt {t : ℕ} {pq : ℕ × ℕ}
    (h : pq.1 < 2 ^ t ∧ pq.2 < 2 ^ t) : modOf pq < 2 ^ (2 * t) := by
  rw [Nat.mul_comm 2 t, pow_mul, pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt h.1 h.2

private theorem modulus_lt_of_mem_capped {t v : ℕ} {pq : ℕ × ℕ} (ht : 1 ≤ t)
    (h : some pq ∈ OracleComp.supportWith CappedSupport (drawModulus t v)) : modOf pq < 2 ^ (2 * t) :=
  modulus_lt_of_factors_lt (factors_lt_of_mem_capped ht h)

private theorem field_lt_of_mem_capped {t r a : ℕ} (hr : 0 < r)
    (h : a ∈ OracleComp.supportWith CappedSupport (drawField t r)) : a < r := by
  simp only [drawField, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at h
  obtain ⟨o, ho, rfl⟩ := h
  cases o with
  | none => exact hr
  | some a =>
    change some a ∈ (ProbComp.eval (SamplerRequest.field t r).sampler.run).support at ho
    rw [ProbComp.support_eval] at ho
    unfold CappedSampler.run at ho
    let _ := (SamplerRequest.field t r).sampler.decGood
    exact (OracleComp.mem_supportWith_retry ho).1

private theorem encrypt_lt_of_mem_capped {t N c : ℕ} {μ : ℤ} (ht : 1 ≤ t) (hN : N < 2 ^ (2 * t))
    (h : c ∈ OracleComp.supportWith CappedSupport (drawEncrypt t N μ)) : c < 2 ^ (4 * t) := by
  simp only [drawEncrypt, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨ρ, _, rfl⟩ := h
  by_cases hzero : N = 0
  · subst N
    simp only [encrypt, Nat.cast_zero, add_zero, one_pow, pow_zero, one_mul]
    exact Nat.one_lt_two_pow (by omega)
  · have : NeZero (N ^ 2) := ⟨pow_ne_zero _ hzero⟩
    have hv := ZMod.val_lt (encrypt N μ (ρ : ZMod (N ^ 2)))
    refine hv.trans ?_
    rw [show 4 * t = (2 * t) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hN (by decide)

private theorem key_bits_bounds {t N : ℕ} {x : ℕ → Bool} {bits : List ℕ}
    (ht : 1 ≤ t) (hN : N < 2 ^ (2 * t))
    (h : bits ∈ OracleComp.supportWith CappedSupport (drawKeyBits t N x)) :
    bits.length = 4 * t ∧ ∀ c ∈ bits, c < 2 ^ (4 * t) := by
  have hb := support_mapM h
  refine ⟨by simpa only [List.length_range] using hb.1, ?_⟩
  intro c hc
  obtain ⟨i, _, hi⟩ := hb.2 c hc
  exact encrypt_lt_of_mem_capped ht hN hi

private theorem monomial_bounds {P : SchemeParams} {N : ℕ} {f : List (List ℕ)} {mons : List ℕ}
    (ht : 1 ≤ P.t) (hN : N < 2 ^ (2 * P.t))
    (h : mons ∈ OracleComp.supportWith CappedSupport (drawMonomials P.toTransitionParams N f)) :
    mons.length = numMonomials P.toTransitionParams ∧ ∀ c ∈ mons, c < 2 ^ (4 * P.t) := by
  have hm := support_mapM h
  refine ⟨by simpa only [LevelledHE.Lib.Efficiency.length_monomialSets] using hm.1, ?_⟩
  intro c hc
  obtain ⟨I, _, hI⟩ := hm.2 c hc
  exact encrypt_lt_of_mem_capped ht hN hI

private theorem matrix_bounds {t r d D : ℕ} {A : List (List ℕ)} (hr₀ : 0 < r) (hr : r < 2 ^ t)
    (hd : d ≤ D)
    (h : A ∈ OracleComp.supportWith CappedSupport
      ((List.range (4 * t)).mapM fun _ => (List.range d).mapM fun _ => drawField t r)) :
    A.length = 4 * t ∧ ∀ row ∈ A, row.length ≤ D ∧ ∀ a ∈ row, a < 2 ^ t := by
  have hA := support_mapM h
  refine ⟨by simpa only [List.length_range] using hA.1, ?_⟩
  intro row hrow
  obtain ⟨i, _, hi⟩ := hA.2 row hrow
  have hh := support_mapM hi
  refine ⟨by simpa only [List.length_range, hh.1] using hd, ?_⟩
  intro a ha
  obtain ⟨j, _, hj⟩ := hh.2 a ha
  exact (field_lt_of_mem_capped hr₀ hj).trans hr

private theorem masked_exponent_bounds {t r : ℕ} (hr₀ : 0 < r) (hr : r < 2 ^ t)
    (A : List (List ℕ)) (f : List ℕ) (x : ℕ → Bool) :
    (maskedExponent t r A f x).length = 4 * t ∧ ∀ a ∈ maskedExponent t r A f x, a < 2 ^ t := by
  refine ⟨by simp only [maskedExponent, List.length_map, List.length_range], ?_⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact (Nat.mod_lt _ hr₀).trans hr

private theorem length_rList_le (P : SchemeParams) :
    (rList P.toTransitionParams).length ≤ P.Rlist.length := by
  rw [rList, Finset.length_sort]
  exact List.toFinset_card_le _

private theorem mem_Rlist_of_mem_rList {P : SchemeParams} {r : ℕ}
    (hr : r ∈ rList P.toTransitionParams) : r ∈ P.Rlist := by
  simpa only [rList, Finset.mem_sort, SchemeParams.toTransitionParams, List.mem_toFinset] using hr

private theorem masked_parts_bounds {P : SchemeParams} {D : ℕ} {x : ℕ → Bool}
    {m : List (List (List ℕ)) × List (List ℕ) × List (List ℕ)}
    (hR : ∀ r ∈ P.Rlist, 0 < r ∧ r < 2 ^ P.t ∧ P.d r ≤ D)
    (h : m ∈ OracleComp.supportWith CappedSupport (drawMasked P x)) :
    (m.1.length ≤ P.Rlist.length ∧ ∀ matrix ∈ m.1, matrix.length = 4 * P.t ∧
      ∀ row ∈ matrix, row.length ≤ D ∧ ∀ a ∈ row, a < 2 ^ P.t) ∧
    (m.2.2.length ≤ P.Rlist.length ∧ ∀ row ∈ m.2.2, row.length = 4 * P.t ∧ ∀ a ∈ row, a < 2 ^ P.t) := by
  simp only [drawMasked, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨rows, hrows, rfl⟩ := h
  have hp := support_mapM hrows
  have hlen := hp.1.trans_le (length_rList_le P)
  have hb (a : List (List ℕ) × List ℕ × List ℕ) (ha : a ∈ rows) :
      (a.1.length = 4 * P.t ∧ ∀ row ∈ a.1, row.length ≤ D ∧ ∀ n ∈ row, n < 2 ^ P.t) ∧
      (a.2.2.length = 4 * P.t ∧ ∀ n ∈ a.2.2, n < 2 ^ P.t) := by
    obtain ⟨r, hr, hk⟩ := hp.2 a ha
    obtain ⟨hr₀, hrt, hd⟩ := hR r (mem_Rlist_of_mem_rList hr)
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hk
    obtain ⟨A, hA, f, _, rfl⟩ := hk
    exact ⟨matrix_bounds hr₀ hrt hd hA,
      masked_exponent_bounds hr₀ hrt A (capMask (P.w r) f) x⟩
  refine ⟨⟨by simpa only [List.length_map] using hlen, ?_⟩,
    ⟨by simpa only [List.length_map] using hlen, ?_⟩⟩
  · intro matrix hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact (hb a ha).1
  · intro row hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (hb a ha).2

private theorem transition_bounds {P : SchemeParams} {D N N' : ℕ} {tr : TransitionData × List (List ℕ)}
    (ht : 1 ≤ P.t) (hR : ∀ r ∈ P.Rlist, 0 < r ∧ r < 2 ^ P.t ∧ P.d r ≤ D)
    (hN : N < 2 ^ (2 * P.t)) (hN' : N' < 2 ^ (2 * P.t))
    (h : tr ∈ OracleComp.supportWith CappedSupport (drawTransition P N N')) :
    TransitionBounds P D tr.1 := by
  simp only [drawTransition, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨m, hm, mons, hmons, rfl⟩ := h
  obtain ⟨hA, hy⟩ := masked_parts_bounds hR hm
  obtain ⟨hlen, hmem⟩ := monomial_bounds ht hN' hmons
  exact ⟨hN, hN', hA.1, hA.2, hy.1, hy.2, hlen, hmem⟩

/-- A supported ordinary evaluation key has the dimensions of the tables drawn by `keyGen`,
and all their entries fit in the corresponding bit widths. -/
theorem evaluation_key_bounds_of_mem_keyGen {S : LevelledSetup} {lam L D : ℕ} {keys : Keys} {ek : EvalKey}
    (hT : S.Tests lam) (hA : (S.tp lam).Admissible)
    (hD : ∀ r ∈ (S.prm lam).Rlist, (S.prm lam).d r ≤ D)
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support) (hek : keys.evk = .key ek) :
    EvaluationKeyBounds (S.prm lam) D L ek := by
  rw [Sanity.Samplers.support_run] at hkeys
  change keys ∈ OracleComp.supportWith CappedSupport (S.keyGen lam L) at hkeys
  have ht₆₄ : 64 ≤ (S.prm lam).t := hT.t_ge
  have hR (r : ℕ) (hr : r ∈ (S.prm lam).Rlist) : 0 < r ∧ r < 2 ^ (S.prm lam).t ∧ (S.prm lam).d r ≤ D := by
    have hr' : r ∈ (S.tp lam).R := List.mem_toFinset.mpr hr
    exact ⟨(hA.oddPrime_R r hr').1.pos,
      Sanity.Params.Rlist_lt_two_pow_t S.alpha S.theta S.delta' lam ht₆₄ r hr, hD r hr⟩
  simp only [LevelledSetup.keyGen, ite_eq_left hT, OracleComp.mem_supportWith_bind_iff] at hkeys
  generalize hp : S.prm lam = P at hkeys hR ht₆₄ ⊢
  have ht : 1 ≤ P.t := (by decide : 1 ≤ 64).trans ht₆₄
  obtain ⟨bnd, hbnd, inn, hinn, hgen⟩ := hkeys
  split at hgen
  · next bnd' inn' hb hi =>
    have hzero : modOf (0, 0) < 2 ^ (2 * P.t) := by simp only [modOf, Nat.zero_mul, Nat.pow_pos (by decide : 0 < 2)]
    have hmod (pq : ℕ × ℕ) (h : some pq ∈ OracleComp.supportWith CappedSupport (drawModulus P.t (logLam lam))) :
        modOf pq < 2 ^ (2 * P.t) := modulus_lt_of_mem_capped ht h
    have hbs (pq : ℕ × ℕ) (h : pq ∈ bnd') : modOf pq < 2 ^ (2 * P.t) := by
      obtain ⟨i, _, hpq⟩ := (support_mapM hbnd).2 (some pq) (some_mem_of_mem_mapM_id hb h)
      exact hmod pq hpq
    have his (row : List (ℕ × ℕ)) (hrow : row ∈ inn') (pq : ℕ × ℕ) (hpq : pq ∈ row) :
        modOf pq < 2 ^ (2 * P.t) := by
      obtain ⟨orow, horow, hmap⟩ := mem_of_mem_mapM (fun l : List (Option (ℕ × ℕ)) => l.mapM id) hi hrow
      obtain ⟨i, _, hi'⟩ := (support_mapM hinn).2 orow horow
      obtain ⟨j, _, hj'⟩ := (support_mapM hi').2 (some pq) (some_mem_of_mem_mapM_id hmap hpq)
      exact hmod pq hj'
    let M := fun i => modOf (bnd'.getD i (0, 0))
    let N := fun i h => if h < P.Gamma then modOf ((inn'.getD i []).getD h (0, 0)) else M (i + 1)
    have hM (i : ℕ) : M i < 2 ^ (2 * P.t) := getD_satisfies hbs i hzero
    have hN (i h : ℕ) : N i h < 2 ^ (2 * P.t) := by
      dsimp only [N]
      split
      · have hh (row : List (ℕ × ℕ)) (hr : row ∈ inn') : modOf (row.getD h (0, 0)) < 2 ^ (2 * P.t) :=
          getD_satisfies (his row hr) h hzero
        exact getD_satisfies hh i hzero
      · exact hM (i + 1)
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hgen
    obtain ⟨bits, hbits, trans, htrans, rfl⟩ := hgen
    simp only [EvaluationKey.key.injEq] at hek
    subst ek
    have hbits' := support_mapM hbits
    have htrans' := support_mapM htrans
    refine ⟨by simp only [List.length_map, List.length_range], ?_,
      by simp only [List.length_map, List.length_range], ?_,
      hbits'.1.trans List.length_range, ?_, by simpa only [List.length_map, List.length_range] using htrans'.1, ?_⟩
    · intro m hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact hM i
    · intro row hrow
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
      refine ⟨by simp only [List.length_map, List.length_range], ?_⟩
      intro n hn
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
      exact hN i j
    · intro row hrow
      obtain ⟨i, _, hh⟩ := hbits'.2 row hrow
      exact key_bits_bounds ht (hN i 0) hh
    · intro row hrow
      obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨i, _, hts'⟩ := htrans'.2 ts hts
      have hrow' := support_mapM hts'
      refine ⟨by simpa only [List.length_map, List.length_range] using hrow'.1, ?_⟩
      intro k hk
      obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp hk
      obtain ⟨j, _, hj⟩ := hrow'.2 tr htr
      exact transition_bounds ht hR (hN i j) (hN i (j + 1)) hj
  · have hh : keys = Keys.dummy := hgen
    subst keys
    cases hek

/-- The public modulus and both secret factors fit the bit widths of the parameters,
including the zero encodings returned on sampler exhaustion. -/
theorem public_secret_key_bounds_of_mem_keyGen {S : LevelledSetup} {lam L : ℕ} {keys : Keys}
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support) :
    (keys.pk = .empty ∨ ∃ M : ℕ, keys.pk = .modulus M ∧ M < 2 ^ (2 * (S.prm lam).t)) ∧
    (keys.sk = .empty ∨ ∃ p q : ℕ, keys.sk = .factors p q ∧
      p < 2 ^ (S.prm lam).t ∧ q < 2 ^ (S.prm lam).t) := by
  rw [Sanity.Samplers.support_run] at hkeys
  change keys ∈ OracleComp.supportWith CappedSupport (S.keyGen lam L) at hkeys
  by_cases hT : S.Tests lam
  · have ht : 1 ≤ (S.prm lam).t := (by decide : 1 ≤ 64).trans hT.t_ge
    simp only [LevelledSetup.keyGen, ite_eq_left hT, OracleComp.mem_supportWith_bind_iff] at hkeys
    generalize hp : S.prm lam = P at hkeys ht ⊢
    obtain ⟨bnd, hbnd, inn, _, hgen⟩ := hkeys
    split at hgen
    · next bnd' inn' hb hi =>
      have hbs (pq : ℕ × ℕ) (h : pq ∈ bnd') : pq.1 < 2 ^ P.t ∧ pq.2 < 2 ^ P.t := by
        obtain ⟨i, _, hpq⟩ := (support_mapM hbnd).2 (some pq) (some_mem_of_mem_mapM_id hb h)
        exact factors_lt_of_mem_capped ht hpq
      have hzero : (0 : ℕ) < 2 ^ P.t := Nat.pow_pos (by decide)
      have hbnd' (i : ℕ) : (bnd'.getD i (0, 0)).1 < 2 ^ P.t ∧ (bnd'.getD i (0, 0)).2 < 2 ^ P.t :=
        getD_satisfies hbs i ⟨hzero, hzero⟩
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hgen
      obtain ⟨bits, _, trans, _, rfl⟩ := hgen
      exact ⟨Or.inr ⟨_, rfl, modulus_lt_of_factors_lt (hbnd' 0)⟩,
        Or.inr ⟨_, _, rfl, hbnd' L⟩⟩
    · have hh : keys = Keys.dummy := hgen
      subst keys
      exact ⟨Or.inr ⟨0, rfl, Nat.pow_pos (by decide)⟩,
        Or.inr ⟨0, 0, rfl, Nat.pow_pos (by decide), Nat.pow_pos (by decide)⟩⟩
  · simp only [LevelledSetup.keyGen, ite_eq_right hT, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hkeys
    subst keys
    exact ⟨Or.inl rfl, Or.inl rfl⟩

end LevelledHE.Lib.Efficiency

end
