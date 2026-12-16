module

public import LevelledHE.Lib.Main.ConstantCorrect
public import LevelledHE.Lib.Correct.Branches
public import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import LevelledHE.Sanity.Chain
public import LevelledHE.Sanity.Levelled
import Mathlib.Data.List.FinRange

/-! The wrapper's correctness error is bounded by a raw NAND experiment at the doubled depth
used by key generation, independently of the input arity. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

private theorem run_bind {α β : Type} (p : DrawComp α) (f : α → DrawComp β) :
    (p >>= f).run = (p.run >>= fun a => (f a).run) := by
  simp only [DrawComp.run, cappedRun, OracleComp.interpret_bind]

private theorem run_pure {α : Type} (a : α) : (pure a : DrawComp α).run = pure a := by
  simp only [DrawComp.run, cappedRun, OracleComp.interpret_pure]

private theorem run_mapM {α β : Type} (xs : List α) (f : α → DrawComp β) :
    (xs.mapM f).run = xs.mapM (fun a => (f a).run) := by
  induction xs with
  | nil => simp only [List.mapM_nil, run_pure]
  | cons a xs ih => simp only [List.mapM_cons, run_bind, run_pure, ih]

private theorem mapM_map_pmf {α β γ : Type} (xs : List α) (f : α → PMF β) (g : β → γ) :
    xs.mapM (fun a => (f a).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil =>
    rw [List.mapM_nil, List.mapM_nil]
    change PMF.pure ([] : List γ) = (PMF.pure ([] : List β)).map (List.map g)
    rw [PMF.pure_map, List.map_nil]
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    change ((f x).map g).bind (fun b => ((xs.mapM f).map (List.map g)).bind
      (fun bs => PMF.pure (b :: bs))) =
      ((f x).bind (fun b => (xs.mapM f).bind (fun bs => PMF.pure (b :: bs)))).map (List.map g)
    simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, List.map_cons]

/-- A padded encryption batch has exactly the raw fresh batch law followed by pointwise padding. -/
theorem encrypt_batch_eq (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support)
    (bits : List Bool) :
    ProbComp.eval (bits.mapM ((wrappedScheme S clocks).encrypt n (encPublicPart (keys.pk, keys.evk)))) =
      (ProbComp.eval (bits.mapM fun b => (S.enc n keys.pk b).run)).map
        (List.map (padWord (ciphertextWidth S n))) := by
  simp only [ProbComp.eval_mapM, wrappedScheme, Function.comp_def, ProbComp.eval_map,
    Sanity.Levelled.pkOfWord_encPublicPart, hclock.encrypt L n keys.pk _ ⟨keys, hk, rfl⟩]
  exact mapM_map_pmf _ _ _

private theorem fresh_batch_support (S : LevelledSetup) (n : ℕ) (pk : PublicKey)
    (bits : List Bool) (cs : List (List Bool))
    (hc : cs ∈ (ProbComp.eval (bits.mapM fun b => (S.enc n pk b).run)).support) :
    cs.length = bits.length ∧ ∀ c ∈ cs, c.length = freshWidth S n := by
  have h := (ProbComp.mem_support_mapM_iff _ _ _).mp hc
  refine ⟨h.length_eq.symm, ?_⟩
  intro c hc'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  have hi' : i < bits.length := by rwa [h.length_eq]
  exact length_raw_enc S n pk _ _ (Sanity.Chain.forall₂_getElem h i hi' hi)

private theorem truncate_padded_batch (S : LevelledSetup) (n : ℕ) (cs : List (List Bool))
    (hc : ∀ c ∈ cs, c.length = freshWidth S n) :
    (cs.map (padWord (ciphertextWidth S n))).map (List.take (freshWidth S n)) = cs := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun c hmem => ?_).trans (List.map_id _)
  have hℓ := hc c hmem
  change (padWord (ciphertextWidth S n) c).take (freshWidth S n) = c
  rw [← hℓ, take_padWord _ _ (hℓ ▸ freshWidth_le_ciphertextWidth S n)]

private theorem clear_supported_key (S : LevelledSetup) (n L : ℕ) (keys : Keys) (h : ¬ S.Tests n)
    (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) : keys = Keys.clear := by
  simpa only [LevelledSetup.keyGen, ite_eq_right h, run_pure, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff] using hk

private theorem secret_key_roundTrip (S : LevelledSetup) (n L : ℕ) (keys : Keys)
    (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) :
    secretOfWord S n (secretWord S n keys.sk) = keys.sk := by
  classical
  by_cases h : S.Tests n
  · rcases LevelledHE.Lib.Correct.keyGen_shape_of_tests S n L h keys hk with hkey | ⟨_, _, p, q, hs, hp, hq⟩
    · rw [hkey]
      exact secretOfWord_factors S n 0 0 h (by positivity) (by positivity)
    · rw [hs]
      exact secretOfWord_factors S n p q h hp hq
  · rw [clear_supported_key S n L keys h hk]
    simp [secretOfWord, h, Keys.clear]

private theorem wrapped_decrypt_eq (S : LevelledSetup) (clocks : RawClocks)
    (hclock : clocks.Preserves S) (n L : ℕ) (keys : Keys)
    (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (c : List Bool) :
    (wrappedScheme S clocks).decrypt n (secretWord S n keys.sk) c = S.dec n keys.sk c := by
  change clocks.decrypt n (secretOfWord S n (secretWord S n keys.sk)) c = _
  rw [secret_key_roundTrip S n L keys hk]
  exact hclock.decrypt L n keys.sk c ⟨keys, hk, rfl⟩

/-- The comparison uses the compiled circuit where one survived and a true projection for a
folded constant, so a raw failure on the dummy key pays for the latter case. -/
noncomputable def correctnessComparison (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) :
    Σ D : (Σ m, Circuit nandSignature m 1), Fin D.1 → Bool :=
  match translate C.2 with
  | .inr D => ⟨⟨C.1, D⟩, BitString.ofList C.1 bits⟩
  | .inl _ => ⟨⟨1, Sanity.Levelled.idCircuit⟩, fun _ => true⟩

private theorem comparison_inl (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool)
    (b : Bool) (hT : translate C.2 = .inl b) :
    correctnessComparison C bits = ⟨⟨1, Sanity.Levelled.idCircuit⟩, fun _ => true⟩ := by
  unfold correctnessComparison
  rw [hT]

private theorem comparison_inr (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool)
    (D : Circuit nandSignature C.1 1) (hT : translate C.2 = .inr D) :
    correctnessComparison C bits = ⟨⟨C.1, D⟩, BitString.ofList C.1 bits⟩ := by
  unfold correctnessComparison
  rw [hT]

/-- The comparison circuit fits the doubled depth budget. -/
theorem comparison_depth (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (L : ℕ)
    (h : C.2.depth ≤ L) : (correctnessComparison C bits).1.2.depth ≤ 2 * L := by
  unfold correctnessComparison
  cases hT : translate C.2 with
  | inl b => exact Nat.zero_le _
  | inr D => exact (translate_depth C.2 D hT).trans (Nat.mul_le_mul_left 2 h)

private noncomputable def rawTail (S : LevelledSetup) (n : ℕ) (keys : Keys)
    (C : Σ m, Circuit nandSignature m 1) (μ : Fin C.1 → Bool) : ProbComp Bool := do
  let cs ← (List.finRange C.1).mapM (fun i => (S.enc n keys.pk (μ i)).run)
  let c ← (S.eval n keys.evk C cs).run
  pure (S.dec n keys.sk c != C.2.eval nandInterpretation μ 0)

private theorem raw_error_law (S : LevelledSetup) (n L : ℕ)
    (C : Σ m, Circuit nandSignature m 1) (μ : Fin C.1 → Bool) :
    (ProbComp.eval (S.correctnessError n L C μ)) =
      (ProbComp.eval (S.keyGen n L).run).bind (fun keys => ProbComp.eval (rawTail S n keys C μ)) := by
  simp only [LevelledSetup.correctnessError, run_bind, run_mapM, run_pure, rawTail, ProbComp.eval_bind]

private noncomputable def finalWrapped (S : LevelledSetup) (clocks : RawClocks) (n : ℕ) (keys : Keys)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (cs : List (List Bool)) : ProbComp Bool := do
  let c ← (wrappedScheme S clocks).evaluate n (encPublicPart (keys.pk, keys.evk)) C cs
  pure ((wrappedScheme S clocks).decrypt n (secretWord S n keys.sk) c !=
    C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0)

private noncomputable def wrappedTail (S : LevelledSetup) (clocks : RawClocks) (n : ℕ) (keys : Keys)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) : ProbComp Bool := do
  let cs ← (wrappedScheme S clocks).atDepth (fun _ => 0) |>.encryptBits n (encPublicPart (keys.pk, keys.evk)) bits
  finalWrapped S clocks n keys C bits cs

private theorem wrapped_error_law (S : LevelledSetup) (clocks : RawClocks) (n : ℕ) (L : ℕ → ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) :
    ProbComp.eval (LevelledHE.correctnessError ((wrappedScheme S clocks).atDepth L) n C bits) =
      (ProbComp.eval (S.keyGen n (2 * L n)).run).bind (fun keys =>
        ProbComp.eval (wrappedTail S clocks n keys C bits)) := by
  simp only [LevelledHE.correctnessError, LevelledScheme.atDepth, Homomorphic.Scheme.encryptBits,
    wrappedScheme, wrappedTail, finalWrapped, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def, keyWords]

private theorem tail_after_fresh (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) :
    ProbComp.eval (wrappedTail S clocks n keys C bits) =
      (ProbComp.eval (bits.mapM fun b => (S.enc n keys.pk b).run)).bind
        (fun cs => ProbComp.eval (finalWrapped S clocks n keys C bits
          (cs.map (padWord (ciphertextWidth S n))))) := by
  simp only [wrappedTail, Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, ProbComp.eval_bind,
    encrypt_batch_eq S clocks hclock n L keys hk bits, PMF.bind_map, Function.comp_def]

private theorem finalWrapped_map (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (cs : List (List Bool)) :
    ProbComp.eval (finalWrapped S clocks n keys C bits cs) =
      (ProbComp.eval (evalBeforeNormalize S clocks n (encPublicPart (keys.pk, keys.evk)) C cs)).map
        (fun c => S.dec n keys.sk (normalizeWord (ciphertextWidth S n) c) !=
          C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0) := by
  simp only [finalWrapped, ProbComp.eval_bind, ProbComp.eval_pure,
    wrapped_decrypt_eq S clocks hclock n L keys hk]
  change ((ProbComp.eval (normalizeWord (ciphertextWidth S n) <$>
    evalBeforeNormalize S clocks n (encPublicPart (keys.pk, keys.evk)) C cs)).bind _) = _
  rw [ProbComp.eval_map, PMF.bind_map]
  rfl

private theorem finalWrapped_clear (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (hn : ¬ S.Tests n)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) :
    ProbComp.eval (wrappedTail S clocks n keys C bits) = PMF.pure false := by
  classical
  rw [tail_after_fresh S clocks hclock n L keys hk C bits]
  have hraw : (bits.mapM fun b => (S.enc n keys.pk b).run) = pure (bits.map fun b => [b]) := by
    simp only [LevelledSetup.enc, ite_eq_right hn, run_pure, List.mapM_pure]
  rw [hraw, ProbComp.eval_pure, PMF.pure_bind, finalWrapped_map S clocks hclock n L keys hk]
  simp only [evalBeforeNormalize, ite_eq_right hn, ProbComp.eval_pure, PMF.pure_map,
    ciphertextWidth, LevelledSetup.dec, normalizeWord, List.length_cons, List.length_nil,
    Nat.zero_add, ite_true, List.headD_cons]
  have hmap : (bits.map fun b => [b]).map (padWord 1) = bits.map fun b => [b] := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    rfl
  rw [hmap]
  have hbits : (fun i : Fin C.1 => ((bits.map fun b => [b]).getD i []).headD false) =
      BitString.ofList C.1 bits := by
    funext i
    unfold BitString.ofList
    by_cases hi : i.val < bits.length
    · have hi' : i.val < (bits.map fun b => [b]).length := by simpa
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', List.getElem_map]
      rfl
    · have hi' : (bits.map fun b => [b]).length ≤ i.val := by simpa using Nat.le_of_not_gt hi
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), List.getD_eq_default _ _ hi']
      rfl
  rw [hbits, bne_self_eq_false]

private theorem rawTail_dummy (S : LevelledSetup) (n : ℕ) (h : S.Tests n)
    (D : Σ m, Circuit nandSignature m 1) (μ : Fin D.1 → Bool) :
    ProbComp.eval (rawTail S n Keys.dummy D μ) = PMF.pure (D.2.eval nandInterpretation μ 0) := by
  simp only [rawTail, ProbComp.eval_bind, ProbComp.eval_pure, Keys.dummy,
    Sanity.Levelled.dec_dummy S n h, Bool.false_bne, PMF.bind_const]

private theorem wrappedTail_dummy (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (hk : Keys.dummy ∈ (ProbComp.eval (S.keyGen n L).run).support) (h : S.Tests n)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) :
    ProbComp.eval (wrappedTail S clocks n Keys.dummy C bits) =
      PMF.pure (C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0) := by
  classical
  rw [tail_after_fresh S clocks hclock n L Keys.dummy hk C bits]
  have hfinal (cs : List (List Bool)) :
      ProbComp.eval (finalWrapped S clocks n Keys.dummy C bits cs) =
        PMF.pure (C.2.eval Boolean.interpretation (BitString.ofList C.1 bits) 0) := by
    rw [finalWrapped_map S clocks hclock n L Keys.dummy hk]
    simp only [evalBeforeNormalize, ite_eq_left h, evkOfWord_encode, Keys.dummy,
      ProbComp.eval_pure, PMF.pure_map, Sanity.Levelled.dec_dummy S n h, Bool.false_bne]
  simp only [hfinal, PMF.bind_const]

private theorem wrappedTail_constant (hPaillier : Statements.lem_paillier)
    (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (ht : S.Tests n)
    (ek : EvalKey) (he : keys.evk = .key ek) (p q : ℕ) (hs : keys.sk = .factors p q)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (b : Bool) (hT : translate C.2 = .inl b) :
    ProbComp.eval (wrappedTail S clocks n keys C bits) = PMF.pure false := by
  classical
  rw [tail_after_fresh S clocks hclock n L keys hk C bits]
  simp only [finalWrapped_map S clocks hclock n L keys hk, evalBeforeNormalize, ite_eq_left ht,
    evkOfWord_encode, he, hT, ProbComp.eval_pure, PMF.pure_map]
  obtain ⟨hp, hq, hpq, hN⟩ := secret_factors_prime S L n keys ht hk ek p q he hs
  rw [last_boundary_eq S n L keys ht hk ek p q he hs, hs]
  have hlen : (constantBundle S n (p * q) b).length = ciphertextWidth S n := by
    rw [constantBundle_length, ciphertextWidth, ite_eq_left ht]
  simp only [normalizeWord, ite_eq_left hlen, dec_constantBundle hPaillier S n p q ht hp hq hpq hN]
  have hev := translate_eval C.2 (BitString.ofList C.1 bits)
  rw [hT] at hev
  change b = _ at hev
  rw [← hev, bne_self_eq_false, PMF.bind_const]

private theorem bits_map_finRange (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool)
    (hlen : bits.length = C.1) : (List.finRange C.1).map (BitString.ofList C.1 bits) = bits := by
  rw [← List.ofFn_eq_map, BitString.ofFn_ofList_eq_take, ← hlen, List.take_left]

private theorem wrappedTail_compiled (S : LevelledSetup) (clocks : RawClocks) (hclock : clocks.Preserves S)
    (n L : ℕ) (keys : Keys) (hk : keys ∈ (ProbComp.eval (S.keyGen n L).run).support) (ht : S.Tests n)
    (ek : EvalKey) (he : keys.evk = .key ek) (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool)
    (D : Circuit nandSignature C.1 1) (hT : translate C.2 = .inr D) (hD : D.depth ≤ L)
    (hb : bits.length = C.1) :
    ProbComp.eval (wrappedTail S clocks n keys C bits) =
      ProbComp.eval (rawTail S n keys ⟨C.1, D⟩ (BitString.ofList C.1 bits)) := by
  classical
  rw [tail_after_fresh S clocks hclock n L keys hk C bits]
  simp only [rawTail, ProbComp.eval_bind, ProbComp.eval_pure]
  have hbatch :
      (List.finRange C.1).mapM (fun i => (S.enc n keys.pk (BitString.ofList C.1 bits i)).run) =
        bits.mapM (fun b => (S.enc n keys.pk b).run) := by
    conv_rhs => rw [← bits_map_finRange C bits hb, List.mapM_map]
    rfl
  rw [hbatch]
  apply PMF.bind_congr_on_support
  intro cs hcs
  have ⟨hlen, hfresh⟩ := fresh_batch_support S n keys.pk bits cs hcs
  rw [finalWrapped_map S clocks hclock n L keys hk]
  simp only [evalBeforeNormalize, ite_eq_left ht, evkOfWord_encode, he, hT,
    truncate_padded_batch S n cs hfresh]
  have hsup : (n, .key ek, ⟨C.1, D⟩, cs) ∈ S.EvalSupported L := by
    refine ⟨keys, hk, he, hD, hlen.trans hb, fun c hc => ?_⟩
    simp only [hfresh c hc, freshWidth, ite_eq_left ht, le_refl]
  rw [hclock.evaluate L n ek ⟨C.1, D⟩ cs hsup]
  rw [PMF.map]
  apply PMF.bind_congr_on_support
  intro c hc
  have hw := (LevelledHE.Lib.Correct.eval_length S n (.key ek) ⟨C.1, D⟩ cs c hc).1 ht
  have hev := translate_eval C.2 (BitString.ofList C.1 bits)
  rw [hT] at hev
  change D.eval nandInterpretation (BitString.ofList C.1 bits) 0 = _ at hev
  simp only [Function.comp_apply, normalizeWord, ciphertextWidth, ite_eq_left ht,
    ite_eq_left hw, ← hev]

/-- The wrapper's correctness error is bounded by its raw projection or compiled circuit
experiment at doubled depth. -/
theorem wrapped_error_le (hPaillier : Statements.lem_paillier) (S : LevelledSetup)
    (clocks : RawClocks) (hclock : clocks.Preserves S) (n : ℕ) (L : ℕ → ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool) (hd : C.2.depth ≤ L n)
    (hb : bits.length = C.1) :
    (LevelledHE.correctnessError ((wrappedScheme S clocks).atDepth L) n C bits).succProbability ≤
      (S.correctnessError n (2 * L n) (correctnessComparison C bits).1
        (correctnessComparison C bits).2).succProbability := by
  classical
  change (ProbComp.eval _ true).toNNReal ≤ (ProbComp.eval _ true).toNNReal
  rw [wrapped_error_law, raw_error_law]
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  apply PMF.bind_apply_mono_on_support
  intro keys hk
  by_cases ht : S.Tests n
  · rcases LevelledHE.Lib.Correct.keyGen_shape_of_tests S n (2 * L n) ht keys hk with hdummy |
      ⟨ek, he, p, q, hs, _, _⟩
    · subst keys
      rw [wrappedTail_dummy S clocks hclock n (2 * L n) hk ht, rawTail_dummy S n ht]
      have hev := translate_eval C.2 (BitString.ofList C.1 bits)
      cases hT : translate C.2 with
      | inl b =>
        rw [comparison_inl C bits b hT]
        change PMF.pure _ true ≤ PMF.pure true true
        simp only [PMF.pure_apply_self]
        exact PMF.coe_le_one _ _
      | inr D =>
        rw [comparison_inr C bits D hT]
        rw [hT] at hev
        exact le_of_eq (congrArg (fun b => PMF.pure b true) hev.symm)
    · cases hT : translate C.2 with
      | inl b =>
        rw [wrappedTail_constant hPaillier S clocks hclock n (2 * L n) keys hk ht ek he p q hs C bits b hT]
        simp
      | inr D =>
        rw [comparison_inr C bits D hT]
        rw [wrappedTail_compiled S clocks hclock n (2 * L n) keys hk ht ek he C bits D hT
          ((translate_depth C.2 D hT).trans (Nat.mul_le_mul_left 2 hd)) hb]
  · rw [finalWrapped_clear S clocks hclock n (2 * L n) keys hk ht C bits]
    simp

/-- Transfer arbitrary-arity correctness of the raw scheme through the D6 wrapper. -/
theorem wrapped_anyArityCorrect (hPaillier : Statements.lem_paillier) (S : LevelledSetup)
    (clocks : RawClocks) (hc : clocks.Preserves S)
    (hraw : ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      ∀ (C : ℕ → Σ m, Circuit nandSignature m 1) (μ : ∀ n, Fin (C n).1 → Bool),
        (∀ n, (C n).2.depth ≤ L n) →
        Negligible fun n => (S.correctnessError n (L n) (C n) (μ n)).succProbability) :
    (wrappedScheme S clocks).AnyArityCorrect := by
  intro L hL C bits hd hb
  have h := hraw (fun n => 2 * L n) (doubled_depth_polyBounded hL)
    (fun n => (correctnessComparison (C n) (bits n)).1)
    (fun n => (correctnessComparison (C n) (bits n)).2)
    (fun n => comparison_depth (C n) (bits n) (L n) (hd n))
  exact negligible_of_le h (fun n =>
    wrapped_error_le hPaillier S clocks hc n L (C n) (bits n) (hd n) (hb n))

end LevelledHE.Lib.Main

end
