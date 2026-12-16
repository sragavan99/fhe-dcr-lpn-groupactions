module

public import LevelledHE.Lib.Efficiency.KeyGenLengthSupport
public import LevelledHE.Lib.Efficiency.FieldBounds
public import LevelledHE.Statements.lem_admissible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Tactic.EncLen

/-! The binary evaluation key has length linear in the number of layers with a polynomial
coefficient in the security parameter.
Adapted from the first version's `Lib/EfficiencyAlt/KeyGenLength.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

private def framedListBound (length entryLength : ℕ) : ℕ := length * (2 * entryLength + 1)

private theorem length_encList_le_framedListBound {α : Type} (enc : α ↪ List Bool) {l : List α}
    {n b : ℕ} (hlen : l.length ≤ n) (hb : ∀ a ∈ l, (enc a).length ≤ b) :
    (encList enc l).length ≤ framedListBound n b :=
  (length_encList_le enc l hb).trans (Nat.mul_le_mul_right _ hlen)

private def transitionLengthBound (t R D J : ℕ) : ℕ :=
  let b := 4 * t + 1
  16 * (b + b + framedListBound R (framedListBound (4 * t) (framedListBound D b)) +
    framedListBound R (framedListBound (4 * t) b) + framedListBound J b + 1)

private def evaluationKeyLengthBound (t Γ R D J : ℕ) : ℕ :=
  let b := 4 * t + 1
  16 * ((2 * b + 1) + (2 * framedListBound Γ b + 1) + (2 * framedListBound (4 * t) b + 1) +
    (2 * framedListBound Γ (transitionLengthBound t R D J) + 1) + 1)

private theorem length_encNat_of_lt {n t k : ℕ} (hn : n < 2 ^ k) (hk : k ≤ 4 * t) :
    (encNat n).length ≤ 4 * t + 1 :=
  (length_encNat_eq_size n).trans_le ((Nat.size_le.mpr hn).trans (hk.trans (Nat.le_succ _)))

private theorem length_encTransitionData_le {P : SchemeParams} {D J : ℕ} {key : TransitionData}
    (h : TransitionBounds P D key) (hJ : numMonomials P.toTransitionParams ≤ J) :
    (encTransitionData key).length ≤ transitionLengthBound P.t P.Rlist.length D J := by
  let b := 4 * P.t + 1
  let A := framedListBound P.Rlist.length (framedListBound (4 * P.t) (framedListBound D b))
  let y := framedListBound P.Rlist.length (framedListBound (4 * P.t) b)
  let m := framedListBound J b
  have hN : (encNat key.N).length ≤ b := length_encNat_of_lt h.modulus_lt (by omega)
  have hN' : (encNat key.N').length ≤ b := length_encNat_of_lt h.next_modulus_lt (by omega)
  have hA : (encList (encList (encList encNat)) key.A).length ≤ A := by
    apply length_encList_le_framedListBound _ h.matrices_length
    intro matrix hm
    obtain ⟨hlen, hrows⟩ := h.matrix_rows matrix hm
    apply length_encList_le_framedListBound _ hlen.le
    intro row hr
    obtain ⟨hlen, hvals⟩ := hrows row hr
    exact length_encList_le_framedListBound _ hlen fun a ha => length_encNat_of_lt (hvals a ha) (by omega)
  have hy : (encList (encList encNat) key.y).length ≤ y := by
    apply length_encList_le_framedListBound _ h.exponents_length
    intro row hr
    obtain ⟨hlen, hvals⟩ := h.exponent_rows row hr
    exact length_encList_le_framedListBound _ hlen.le fun a ha => length_encNat_of_lt (hvals a ha) (by omega)
  have hm : (encList encNat key.monomials).length ≤ m :=
    length_encList_le_framedListBound _ (h.monomials_length.trans_le hJ) fun a ha =>
      length_encNat_of_lt (h.monomials_lt a ha) le_rfl
  change (encTransitionData key).length ≤ 16 * (b + b + A + y + m + 1)
  enc_len [encTransitionData_apply]

private theorem length_encEvaluationKey_key_le (key : EvalKey) :
    (encEvaluationKey (.key key)).length ≤ 16 *
      ((encList encNat key.boundary).length + (encList (encList encNat) key.inner).length +
        (encList (encList encNat) key.keyBits).length + (encList (encList encTransitionData) key.transitions).length + 1) := by
  enc_len [encEvaluationKey_apply, encEvaluationKey_toSum, encEvalKey_apply]

private theorem length_encEvaluationKey_le {P : SchemeParams} {D L J : ℕ} {key : EvalKey}
    (h : EvaluationKeyBounds P D L key) (hJ : numMonomials P.toTransitionParams ≤ J) :
    (encEvaluationKey (.key key)).length ≤ (L + 1) * evaluationKeyLengthBound P.t P.Gamma P.Rlist.length D J := by
  let b := 4 * P.t + 1
  let I := framedListBound P.Gamma b
  let B := framedListBound (4 * P.t) b
  let T := framedListBound P.Gamma (transitionLengthBound P.t P.Rlist.length D J)
  have hb : (encList encNat key.boundary).length ≤ framedListBound (L + 1) b :=
    length_encList_le_framedListBound _ h.boundary_length.le fun N hN =>
      length_encNat_of_lt (h.boundary_lt N hN) (by omega)
  have hi : (encList (encList encNat) key.inner).length ≤ framedListBound (L + 1) I := by
    apply length_encList_le_framedListBound _ (h.inner_length.trans_le (Nat.le_succ L))
    intro row hr
    obtain ⟨hlen, hvals⟩ := h.inner_rows row hr
    exact length_encList_le_framedListBound _ hlen.le fun N hN => length_encNat_of_lt (hvals N hN) (by omega)
  have hk : (encList (encList encNat) key.keyBits).length ≤ framedListBound (L + 1) B := by
    apply length_encList_le_framedListBound _ (h.bits_length.trans_le (Nat.le_succ L))
    intro row hr
    obtain ⟨hlen, hvals⟩ := h.bits_rows row hr
    exact length_encList_le_framedListBound _ hlen.le fun c hc => length_encNat_of_lt (hvals c hc) le_rfl
  have ht : (encList (encList encTransitionData) key.transitions).length ≤ framedListBound (L + 1) T := by
    apply length_encList_le_framedListBound _ (h.transitions_length.trans_le (Nat.le_succ L))
    intro row hr
    obtain ⟨hlen, hvals⟩ := h.transitions_rows row hr
    exact length_encList_le_framedListBound _ hlen.le fun key hk => length_encTransitionData_le (hvals key hk) hJ
  refine (length_encEvaluationKey_key_le key).trans ?_
  change _ ≤ (L + 1) * (16 * ((2 * b + 1) + (2 * I + 1) + (2 * B + 1) + (2 * T + 1) + 1))
  calc
    _ ≤ 16 * (framedListBound (L + 1) b + framedListBound (L + 1) I +
        framedListBound (L + 1) B + framedListBound (L + 1) T + (L + 1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hi) hk) ht) (by omega))
    _ = _ := by simp only [framedListBound]; ring

private theorem polynomiallyBounded_framedListBound {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun lam => framedListBound (f lam) (g lam)) :=
  hf.mul (((PolynomiallyBounded.const 2).mul hg).add (PolynomiallyBounded.const 1))

private theorem paramGamma_le (t : ℕ) : paramΓ t ≤ 10 * (64 * (t + 1)) ^ 3 := by
  change 9 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 1 ≤ _
  have hc : Nat.clog 2 (64 * (t + 1)) ^ 3 ≤ (64 * (t + 1)) ^ 3 :=
    Nat.pow_le_pow_left (clog_two_le_self _) _
  have hp : 1 ≤ (64 * (t + 1)) ^ 3 := Nat.succ_le_of_lt (by positivity)
  omega

theorem polynomiallyBounded_Gamma (S : LevelledSetup) :
    PolynomiallyBounded (fun lam => (S.prm lam).Gamma) := by
  let c := PolynomiallyBounded.const
  have ht := polynomiallyBounded_t S
  exact ((c 10).mul (((c 64).mul (ht.add (c 1))).pow 3)).mono_of_le
    (fun lam => paramGamma_le ((S.prm lam).t))

private theorem polynomiallyBounded_evaluationKeyLengthBound {t Γ R D J : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hΓ : PolynomiallyBounded Γ) (hR : PolynomiallyBounded R)
    (hD : PolynomiallyBounded D) (hJ : PolynomiallyBounded J) :
    PolynomiallyBounded (fun lam => evaluationKeyLengthBound (t lam) (Γ lam) (R lam) (D lam) (J lam)) := by
  let c := PolynomiallyBounded.const
  have ht₄ := (c 4).mul ht
  have hb := ht₄.add (c 1)
  have hA := polynomiallyBounded_framedListBound hR
    (polynomiallyBounded_framedListBound ht₄ (polynomiallyBounded_framedListBound hD hb))
  have hy := polynomiallyBounded_framedListBound hR (polynomiallyBounded_framedListBound ht₄ hb)
  have hm := polynomiallyBounded_framedListBound hJ hb
  have htkey := (c 16).mul (((((hb.add hb).add hA).add hy).add hm).add (c 1))
  have hi := polynomiallyBounded_framedListBound hΓ hb
  have hk := polynomiallyBounded_framedListBound ht₄ hb
  have htr := polynomiallyBounded_framedListBound hΓ htkey
  have framing {f : ℕ → ℕ} (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun lam => 2 * f lam + 1) :=
    ((c 2).mul hf).add (c 1)
  exact (c 16).mul (((((framing hb).add (framing hi)).add (framing hk)).add (framing htr)).add (c 1))

/-- The length of the encoded evaluation key has a polynomial bound per layer on the whole
support of capped `keyGen`. -/
theorem exists_polynomial_encEvaluationKey_length_le (ha : Statements.lem_admissible) (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ lam L : ℕ, ∀ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support,
      (encEvaluationKey keys.evk).length ≤ (L + 1) * p.eval lam := by
  let c := PolynomiallyBounded.const
  let D := fun lam => 4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1
  let J := fun lam : ℕ => 2 * (lam + 2)
  let bound := fun lam => evaluationKeyLengthBound (S.prm lam).t (S.prm lam).Gamma
    (S.prm lam).Rlist.length (D lam) (J lam)
  have hD : PolynomiallyBounded D := ((c 4).mul ((LevelledHE.Lib.Efficiency.polynomiallyBounded_nstar S).add
    (LevelledHE.Lib.Efficiency.polynomiallyBounded_Rlist_length S))).add (c 1)
  have hJ : PolynomiallyBounded J := (c 2).mul (PolynomiallyBounded.id.add (c 2))
  have hbound : PolynomiallyBounded bound :=
    polynomiallyBounded_evaluationKeyLengthBound (LevelledHE.Lib.Efficiency.polynomiallyBounded_t S)
      (polynomiallyBounded_Gamma S) (LevelledHE.Lib.Efficiency.polynomiallyBounded_Rlist_length S) hD hJ
  obtain ⟨B, e, heval⟩ := polynomiallyBounded_iff_le.mp (hbound.add (c 2))
  let p : Polynomial ℕ := Polynomial.C B * (Polynomial.X + 1) ^ e
  have hp (lam : ℕ) : bound lam + 2 ≤ p.eval lam := by
    simpa only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using heval lam
  refine ⟨p, ?_⟩
  intro lam L keys hk
  cases he : keys.evk with
  | empty =>
    have hlen : (encEvaluationKey .empty).length ≤ 2 := by decide
    exact hlen.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_left 2 (bound lam)).trans (hp lam))))
  | zero =>
    have hlen : (encEvaluationKey .zero).length ≤ 2 := by decide
    exact hlen.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_left 2 (bound lam)).trans (hp lam))))
  | key ek =>
    have hT : S.Tests lam := by
      by_contra hn
      rw [Sanity.Samplers.support_run] at hk
      simp only [LevelledSetup.keyGen, ite_eq_right hn, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hk
      subst keys
      cases he
    have hac := (ha S.alpha S.theta S.delta' lam).2 hT
    have hadm : (S.tp lam).Admissible := hac.1
    have hJ' : numMonomials (S.tp lam) ≤ J lam := hac.2.2.1.trans hac.2.2.2.le
    have hshape := evaluation_key_bounds_of_mem_keyGen hT hadm
      (fun r _ => LevelledHE.Lib.Efficiency.d_le (S.prm lam) r) hk he
    exact (length_encEvaluationKey_le hshape hJ').trans (Nat.mul_le_mul_left _
      ((Nat.le_add_right (bound lam) 2).trans (hp lam)))

private theorem modulus_lt_of_isModulus {t N : ℕ} (h : IsModulus t N) :
    N < 2 ^ (2 * t) := by
  obtain ⟨p, q, _, _, _, _, hp, _, hq, rfl⟩ := h
  rw [Nat.mul_comm 2 t, pow_mul, pow_two]
  exact Nat.mul_lt_mul_of_lt_of_lt hp hq

private theorem wellFormed_transitionBounds (S : LevelledSetup) {lam : ℕ} {d : TransitionData}
    (ht : S.Tests lam) (h : d.WellFormed (S.tp lam)) :
    TransitionBounds (S.prm lam) (4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1) d := by
  obtain ⟨hN, hN', hA, hy, hm, hmc⟩ := h
  have hrlen : (rList (S.tp lam)).length ≤ (S.prm lam).Rlist.length := by
    rw [rList, Finset.length_sort]
    change (S.prm lam).Rlist.toFinset.card ≤ (S.prm lam).Rlist.length
    exact List.toFinset_card_le _
  have hrlt {r : ℕ} (hr : r ∈ rList (S.tp lam)) : r < 2 ^ (S.prm lam).t := by
    apply Sanity.Params.Rlist_lt_two_pow_t _ _ _ _ ht.t_ge
    change r ∈ (S.prm lam).Rlist
    simpa only [rList, Finset.mem_sort, LevelledSetup.tp, SchemeParams.toTransitionParams,
      List.mem_toFinset] using hr
  have hN'val := modulus_lt_of_isModulus hN'
  refine ⟨modulus_lt_of_isModulus hN, hN'val, hA.length_eq.trans_le hrlen, ?_,
    hy.length_eq.trans_le hrlen, ?_, hm.trans (LevelledHE.Lib.Efficiency.length_monomialSets _), ?_⟩
  · intro A hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < (rList (S.tp lam)).length := by rwa [← hA.length_eq]
    have hr := hrlt (List.getElem_mem hi')
    obtain ⟨hlen, hrows⟩ := Sanity.Chain.forall₂_getElem hA i hi hi'
    refine ⟨hlen, fun row hrow => ?_⟩
    obtain ⟨hlen, hentries⟩ := hrows row hrow
    exact ⟨hlen.trans_le (LevelledHE.Lib.Efficiency.d_le (S.prm lam) _),
      fun a ha => (hentries a ha).trans hr⟩
  · intro y hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < (rList (S.tp lam)).length := by rwa [← hy.length_eq]
    have hr := hrlt (List.getElem_mem hi')
    obtain ⟨hlen, hentries⟩ := Sanity.Chain.forall₂_getElem hy i hi hi'
    exact ⟨hlen, fun a ha => (hentries a ha).trans hr⟩
  · intro c hc
    refine (hmc c hc).trans ?_
    rw [show 4 * (S.prm lam).t = (2 * (S.prm lam).t) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hN'val (by decide)

/-- Public transition data satisfying the shape and range conditions has polynomial encoded
length at any security parameter where the tests pass. -/
theorem exists_polynomial_encTransitionData_wellFormed_length_le
    (ha : Statements.lem_admissible) (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ lam d, S.Tests lam → d.WellFormed (S.tp lam) →
      (encTransitionData d).length ≤ p.eval lam := by
  let c := PolynomiallyBounded.const
  let D := fun lam => 4 * ((S.prm lam).nstar + (S.prm lam).Rlist.length) + 1
  let J := fun lam : ℕ => 2 * (lam + 2)
  let bound := fun lam => transitionLengthBound (S.prm lam).t (S.prm lam).Rlist.length (D lam) (J lam)
  have hR := LevelledHE.Lib.Efficiency.polynomiallyBounded_Rlist_length S
  have hD : PolynomiallyBounded D :=
    ((c 4).mul ((LevelledHE.Lib.Efficiency.polynomiallyBounded_nstar S).add hR)).add (c 1)
  have hJ : PolynomiallyBounded J := (c 2).mul (PolynomiallyBounded.id.add (c 2))
  have ht₄ := (c 4).mul (LevelledHE.Lib.Efficiency.polynomiallyBounded_t S)
  have hb := ht₄.add (c 1)
  have hA := polynomiallyBounded_framedListBound hR
    (polynomiallyBounded_framedListBound ht₄ (polynomiallyBounded_framedListBound hD hb))
  have hy := polynomiallyBounded_framedListBound hR (polynomiallyBounded_framedListBound ht₄ hb)
  have hm := polynomiallyBounded_framedListBound hJ hb
  have hbound : PolynomiallyBounded bound :=
    (c 16).mul (((((hb.add hb).add hA).add hy).add hm).add (c 1))
  obtain ⟨B, e, heval⟩ := polynomiallyBounded_iff_le.mp hbound
  refine ⟨Polynomial.C B * (Polynomial.X + 1) ^ e, fun lam d hT hform => ?_⟩
  have hac := (ha S.alpha S.theta S.delta' lam).2 hT
  have hJ' : numMonomials (S.tp lam) ≤ J lam := hac.2.2.1.trans hac.2.2.2.le
  exact (length_encTransitionData_le (wellFormed_transitionBounds S hT hform) hJ').trans
    (by simpa using heval lam)

end LevelledHE.Lib.Efficiency

end
