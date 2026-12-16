module

public import LevelledHE.Lib.Lanes.KeySupport
public import LevelledHE.Sanity.SlotCost

/-! Exact dimensions, modulus consistency and residue ranges of generated evaluation keys. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability

private noncomputable abbrev CappedSupport (q : SamplerRequest) : Set (Option ℕ) :=
  (ProbComp.eval q.sampler.run).support

private theorem mapM_shape {α β : Type} {f : α → DrawComp β} {xs : List α} {ys : List β}
    (hs : ys ∈ OracleComp.supportWith CappedSupport (xs.mapM f)) :
    ys.length = xs.length ∧
      ∀ b ∈ ys, ∃ a ∈ xs, b ∈ OracleComp.supportWith CappedSupport (f a) := by
  have h := Sanity.Chain.forall₂_of_mem_supportWith_mapM f xs ys hs
  refine ⟨h.length_eq.symm, ?_⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < xs.length := h.length_eq.symm ▸ hi
  exact ⟨xs[i], List.getElem_mem hi', Sanity.Chain.forall₂_getElem h i hi' hi⟩

private theorem drawEncrypt_lt {t N c : ℕ} {m : ℤ} (hN : IsModulus t N)
    (hc : c ∈ OracleComp.supportWith CappedSupport (drawEncrypt t N m)) : c < N ^ 2 := by
  have hNpos : 0 < N := by
    obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
    exact Nat.mul_pos hp.pos hq.pos
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hNpos.ne'⟩
  simp only [drawEncrypt, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hc
  obtain ⟨ρ, _, rfl⟩ := hc
  exact ZMod.val_lt (encrypt N m (ρ : ZMod (N ^ 2)))

private theorem matrix_shape {t r d : ℕ} {A : List (List ℕ)} (hr : 0 < r)
    (hA : A ∈ OracleComp.supportWith CappedSupport
      ((List.range (4 * t)).mapM fun _ => (List.range d).mapM fun _ => drawField t r)) :
    A.length = 4 * t ∧ ∀ row ∈ A, row.length = d ∧ ∀ a ∈ row, a < r := by
  obtain ⟨hAlen, hrows⟩ := mapM_shape hA
  refine ⟨hAlen.trans List.length_range, ?_⟩
  intro row hrow
  obtain ⟨_, _, hdraw⟩ := hrows row hrow
  obtain ⟨hlen, hvals⟩ := mapM_shape hdraw
  refine ⟨hlen.trans List.length_range, ?_⟩
  intro a ha
  obtain ⟨_, _, hfield⟩ := hvals a ha
  simp only [drawField, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hfield
  obtain ⟨o, ho, rfl⟩ := hfield
  exact Sanity.SlotCost.getD_lt_of_mem_field hr ho

private theorem masked_shape {P : SchemeParams} {x : ℕ → Bool}
    {m : List (List (List ℕ)) × List (List ℕ) × List (List ℕ)}
    (hR : ∀ r ∈ P.toTransitionParams.R, 0 < r)
    (hm : m ∈ OracleComp.supportWith CappedSupport (drawMasked P x)) :
    List.Forall₂ (fun A r =>
      A.length = 4 * P.t ∧ ∀ row ∈ A, row.length = P.d r ∧ ∀ a ∈ row, a < r)
      m.1 (rList P.toTransitionParams) ∧
    List.Forall₂ (fun y r => y.length = 4 * P.t ∧ ∀ a ∈ y, a < r)
      m.2.2 (rList P.toTransitionParams) := by
  simp only [drawMasked, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hm
  obtain ⟨rows, hrows, rfl⟩ := hm
  have hs := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hrows
  have hs' := (List.forall₂_and_left (p := fun r : ℕ => 0 < r) _ _).mpr
    ⟨fun r hr => hR r (by simpa only [rList, Finset.mem_sort] using hr), hs⟩
  have hrow := hs'.imp (S := fun r a =>
      (a.1.length = 4 * P.t ∧ ∀ row ∈ a.1, row.length = P.d r ∧ ∀ n ∈ row, n < r) ∧
      (a.2.2.length = 4 * P.t ∧ ∀ n ∈ a.2.2, n < r)) (by
    rintro r a ⟨hr, ha⟩
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at ha
    obtain ⟨A, hA, f, _, rfl⟩ := ha
    refine ⟨matrix_shape hr hA, ⟨by simp [maskedExponent, SchemeParams.toTransitionParams], ?_⟩⟩
    intro n hn
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    exact Nat.mod_lt _ hr)
  exact ⟨List.forall₂_map_left_iff.mpr (hrow.imp (fun _ _ h => h.1)).flip,
    List.forall₂_map_left_iff.mpr (hrow.imp (fun _ _ h => h.2)).flip⟩

/-- Supported draws of a transition between valid moduli have the dimensions and entry ranges
of a transition key. -/
theorem wellFormed_of_mem_drawTransition {P : SchemeParams} {N N' : ℕ}
    {d : TransitionData} {f : List (List ℕ)} (hR : ∀ r ∈ P.toTransitionParams.R, 0 < r)
    (hN : IsModulus P.t N) (hN' : IsModulus P.t N')
    (hd : (d, f) ∈ (ProbComp.eval (drawTransition P N N').run).support) :
    d.WellFormed P.toTransitionParams := by
  rw [Sanity.Samplers.support_run] at hd
  simp only [drawTransition, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hd
  obtain ⟨m, hm, mons, hmons, rfl, _⟩ := hd
  obtain ⟨hA, hy⟩ := masked_shape hR hm
  obtain ⟨hlen, hentries⟩ := mapM_shape hmons
  refine ⟨hN, hN', hA, hy, hlen, ?_⟩
  intro c hc
  obtain ⟨_, _, hdraw⟩ := hentries c hc
  exact drawEncrypt_lt hN' hdraw

/-- On the ordinary branch, a generated evaluation key gives a well-formed chain in each layer,
and its encrypted key bits lie within the first transition's ciphertext range. -/
theorem keyGen_evalKey_shape (S : LevelledSetup) (lam L : ℕ) (ek : EvalKey) (keys : Keys)
    (hT : S.Tests lam) (hA : (S.tp lam).Admissible)
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support) (hek : keys.evk = .key ek) :
    ek.boundary.length = L + 1 ∧ ∀ k < L,
      let row := ek.transitions.getD k []
      IsModulus (S.prm lam).t (ek.boundary.getD k 0) ∧
      row.length = (S.prm lam).Gamma ∧
      (∀ d ∈ row, d.WellFormed (S.tp lam)) ∧
      (∀ h, h + 1 < row.length → (row.getD h default).N' = (row.getD (h + 1) default).N) ∧
      (∀ c ∈ ek.keyBits.getD k [], c < (row.headD default).N ^ 2) := by
  have hs := Lanes.keyDrawSupport_of_mem_keyGen S lam L hT keys ek hek hkeys
  refine ⟨hs.boundary_length, ?_⟩
  intro k hk
  let row := ek.transitions.getD k []
  have hlen : row.length = (S.prm lam).Gamma := hs.transition_length k hk
  have hpos : 0 < row.length := hlen.symm ▸ Lanes.gamma_pos S.alpha S.theta S.delta' lam
  have hdata (h : ℕ) (hh : h < row.length) :
      (row.getD h default).N = Lanes.layerModulus S lam ek k h ∧
      (row.getD h default).N' = Lanes.layerModulus S lam ek k (h + 1) ∧
      (row.getD h default).WellFormed (S.tp lam) := by
    obtain ⟨f, hf⟩ := hs.transition k hk h (hlen ▸ hh)
    obtain ⟨hN, hN'⟩ := Lanes.endpoints_of_mem_drawTransition hf
    exact ⟨hN, hN', wellFormed_of_mem_drawTransition
      (fun r hr => (hA.oddPrime_R r hr).1.pos)
      (hs.chain_modulus k hk h) (hs.chain_modulus k hk (h + 1)) hf⟩
  refine ⟨hs.boundary_modulus k hk.le, hlen, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨h, hh, rfl⟩ := List.mem_iff_getElem.mp hd
    simpa only [List.getD_eq_getElem row default hh] using (hdata h hh).2.2
  · intro h hh
    exact (hdata h (Nat.lt_trans (Nat.lt_succ_self h) hh)).2.1.trans (hdata (h + 1) hh).1.symm
  · intro c hc
    have hhead : row.headD default = row.getD 0 default := by cases row <;> rfl
    have hbits := hs.key_bits k hk
    rw [Sanity.Samplers.support_run] at hbits
    obtain ⟨i, _, hi⟩ := (mapM_shape hbits).2 c hc
    rw [hhead, (hdata 0 hpos).1]
    exact drawEncrypt_lt (hs.chain_modulus k hk 0) hi

end LevelledHE.Lib.EfficiencyAlt

end
