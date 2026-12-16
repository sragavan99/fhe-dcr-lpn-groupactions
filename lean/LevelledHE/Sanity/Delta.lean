module

public import LevelledHE.Sanity.LevelledMachines
public import LevelledHE.Sanity.HE

/-!
# Sanity checks for decisions L15 and L17 (`thm_p1_levelled` and `EvalSupported`)

`thm:p1-levelled` and `lem:efficiency`, paper-v2 intro.tex and p1_levelled.tex at f8b6d4a6.

- **The widened Eval domain (L17) contains the old one.** Every output of Enc has at most `4t` bits
  (`enc_length_le`), so every input of Eval made of fresh ciphertexts is still supported
  (`enc_outputs_evalSupported`, `old_sub_new`), and the new Eval clause of `EfficiencyBounds`
  implies the old one (`eval_clause_new_to_old`). Positive control at the boundary: a `4t`-bit word
  is supported (`evalSupported_boundary`); negative control, a `4t + 1`-bit word is not
  (`evalSupported_oneGate`, third part, in `Sanity/LevelledMachines.lean`). Controls on two words
  (the later words, the number of words, `.zero` against `.empty`) are `evalSupported_projTwo` in
  `Sanity/LevelledMachines.lean`; the Eval clause extracted from `EfficiencyBounds` itself, and the
  other obligations extracted from `thm_p1_levelled`, `lem_samplers` and `lem_slot_cost`, are in
  `Sanity/Projections.lean` (gate 1 delta external audit, group 1, findings 2 and 3).
- **The second correctness clause of `thm_p1_levelled` (L15), `AnyArityCorrect`, is satisfiable and not
  implied by `NegligiblyCorrect`**; it implies `def:lhe`(i) (`anyArityCorrect_imp_correct`), and the
  clear scheme satisfies it (`clear_anyArityCorrect`). The
  clear scheme with an Eval that flips its answer on circuits with more than `2^n` inputs
  (`bigScheme`) satisfies `NegligiblyCorrect` at every depth family (`negligiblyCorrect_big`:
  polynomially many inputs stay below `2^n`) and fails the clause at `L = 0`
  (`not_anyArity_big`: the projection on the first of `2^n + 1` inputs errs with probability `1`).
-/

@[expose] public section

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits LevelledHE Filter Turing.MultiTapeTM
open LevelledHE.Sanity.LevelledMachines LevelledHE.Sanity.HE

namespace LevelledHE.Sanity.Delta

/-! ### The Eval domain (L17) -/

variable (S : LevelledSetup)

/-- The Eval domain before decision L17 (at the externally audited commit `d868cf29`): inputs whose
ciphertexts are outputs of Enc. -/
def EvalSupportedOld (L : ℕ) :
    Set (ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool)) :=
  {a | match a with
    | (lam, evk, C, cs) => ∃ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support,
      keys.evk = evk ∧ C.2.depth ≤ L ∧ cs.length = C.1 ∧
        ∀ c ∈ cs, ∃ b : Bool, c ∈ (ProbComp.eval (S.enc lam keys.pk b).run).support}

/-- Every output of Enc has at most `4t` bits. -/
theorem enc_length_le (lam : ℕ) (pk : PublicKey) (b : Bool) (c : List Bool)
    (h : c ∈ (ProbComp.eval (S.enc lam pk b).run).support) : c.length ≤ 4 * (S.prm lam).t := by
  have ht := one_le_t S lam
  unfold LevelledSetup.enc at h
  split_ifs at h with hT
  · cases pk with
    | empty => simp [DrawComp.run, cappedRun] at h; subst h; simp
    | modulus M =>
      simp only at h
      split_ifs at h with hM
      · simp [DrawComp.run, cappedRun] at h; subst h; simp
      · simp [DrawComp.run, cappedRun] at h
        obtain ⟨x, -, rfl⟩ := h
        simp [writeBits]
  · simp [DrawComp.run, cappedRun] at h; subst h; simp; omega

/-- The old domain is contained in the new one. -/
theorem old_sub_new (L : ℕ) : EvalSupportedOld S L ⊆ S.EvalSupported L := by
  rintro ⟨lam, evk, C, cs⟩ ⟨keys, hk, he, hd, hl, hc⟩
  refine ⟨keys, hk, he, hd, hl, fun c hc' => ?_⟩
  obtain ⟨b, hb⟩ := hc c hc'
  exact enc_length_le S lam keys.pk b c hb

/-- Fresh ciphertexts under KeyGen's keys, for a circuit of depth at most `L`, are a supported input
of Eval. -/
theorem enc_outputs_evalSupported (L lam : ℕ) (keys : Keys)
    (hk : keys ∈ (ProbComp.eval (S.keyGen lam L).run).support)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (hd : C.2.depth ≤ L) (cs : List (List Bool))
    (hl : cs.length = C.1)
    (hc : ∀ c ∈ cs, ∃ b : Bool, c ∈ (ProbComp.eval (S.enc lam keys.pk b).run).support) :
    (lam, keys.evk, C, cs) ∈ S.EvalSupported L :=
  old_sub_new S L ⟨keys, hk, rfl, hd, hl, hc⟩

/-- `TimedOn` is antitone in the supported set. -/
theorem timedOn_mono {ι α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {program : α → ProbComp β} {Sb S' : ι → Set α} {bound : ι → α → ℕ}
    (h : TimedOn encIn encOut program Sb bound) (hs : ∀ i, S' i ⊆ Sb i) :
    TimedOn encIn encOut program S' bound := by
  obtain ⟨T, hT, hb⟩ := h
  exact ⟨T, hT, fun i a ha => hb i a (hs i ha)⟩

/-- Hence the new Eval clause of `EfficiencyBounds` implies the old one. -/
theorem eval_clause_new_to_old (p : Polynomial ℕ)
    (h : TimedOn encEvalInput encBits
      (fun a : ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) =>
        (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      S.EvalSupported
      (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1)))) :
    TimedOn encEvalInput encBits
      (fun a : ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) =>
        (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      (EvalSupportedOld S)
      (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) :=
  timedOn_mono h (old_sub_new S)

/-- Positive control at the boundary: a word of exactly `4t` bits, which Enc does not output on the
clear branch, is a supported ciphertext of Eval. -/
theorem evalSupported_boundary (b : Bool) :
    ((0 : ℕ), EvaluationKey.empty, (⟨1, deadChain 0⟩ : Σ ℓ, Circuit nandSignature ℓ 1),
      [List.replicate (4 * (S.prm 0).t) b]) ∈ S.EvalSupported 0 := by
  refine ⟨Keys.clear, by rw [keyGen_support_zero]; rfl, rfl, by simp [deadChain_depth], rfl, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp

/-! ### The second correctness clause of `thm_p1_levelled` (L15) -/

/-- The clear scheme, except that Eval flips its answer when the circuit has more than `2^n`
inputs. -/
def bigScheme : LevelledScheme :=
  { clearScheme with
    evaluate := fun n _ C cs =>
      pure [xor (decide (2 ^ n < C.1))
        (C.2.eval Boolean.interpretation (BitString.ofList C.1 (cs.map fun c => c.headD false)) 0)] }

theorem err_big (L : ℕ → ℕ) (n : ℕ) (C : Σ m, Circuit Boolean.signature m 1) (bits : List Bool)
    (_hl : bits.length = C.1) :
    (correctnessError (bigScheme.atDepth L) n C bits).succProbability =
      if 2 ^ n < C.1 then 1 else 0 := by
  have hb (pk : List Bool) : (bigScheme.atDepth L).encryptBits n pk bits =
      pure (bits.map fun b => [b]) := by
    simp only [Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, bigScheme, clearScheme]
    exact List.mapM_pure
  simp only [correctnessError, hb]
  by_cases h : 2 ^ n < C.1 <;>
  simp [h, LevelledScheme.atDepth, bigScheme, clearScheme, List.map_map, Function.comp_def,
      Experiment.succProbability, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply]

/-- `def:lhe`(i) holds at every depth family. -/
theorem negligiblyCorrect_big (L : ℕ → ℕ) : NegligiblyCorrect (bigScheme.atDepth L) := by
  intro C bits ⟨d, hd⟩ _ hl
  have hev : ∀ᶠ n in atTop, (C n).1 < 2 ^ n := by
    have h2 : ∀ᶠ n : ℕ in atTop, n ^ d < 2 ^ n := by
      have ho := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (by norm_num : (1 : ℝ) < 2)
      filter_upwards [ho.def (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos.le] at hn
      have : ((n ^ d : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    filter_upwards [hd, h2] with n h1 h2 using lt_of_le_of_lt h1 h2
  refine negligible_zero.congr' ?_
  filter_upwards [hev] with n hn
  rw [err_big L n (C n) (bits n) (hl n), ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hn.le))]

/-- The scheme `bigScheme` fails `AnyArityCorrect` of `thm_p1_levelled` at `L = 0`. The
projection on the first of `2^n + 1` inputs, all bits true, errs with probability `1`. -/
theorem not_anyArity_big : ¬ bigScheme.AnyArityCorrect := by
  intro h'
  have h := h' (fun _ => 0) ⟨0, Filter.Eventually.of_forall fun n => by simp⟩
  have := h (fun n => projC (2 ^ n)) (fun n => List.replicate (2 ^ n + 1) true)
    (fun n => (projC_depth _).le) (fun n => by simp [projC])
  have hval : ∀ n, (correctnessError (bigScheme.atDepth fun _ => 0) n (projC (2 ^ n))
      (List.replicate (2 ^ n + 1) true)).succProbability = 1 := by
    intro n
    rw [err_big _ n _ _ (by simp [projC]), ite_eq_left_iff.mpr (fun h => absurd (by simp [projC]) h)]
  simp only [hval] at this
  exact not_negligible_const one_ne_zero this

/-- Positive control: the clear scheme satisfies `AnyArityCorrect`, with error `0` (gate 1 delta,
internal group 1, finding 2). -/
theorem clear_anyArityCorrect : clearScheme.AnyArityCorrect := by
  intro L _ C bits _ hl
  have h0 : ∀ n, (correctnessError (clearScheme.atDepth L) n (C n) (bits n)).succProbability = 0 := by
    intro n
    have hb (pk : List Bool) : (clearScheme.atDepth L).encryptBits n pk (bits n) =
        pure ((bits n).map fun b => [b]) := by
      simp only [Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, clearScheme]
      exact List.mapM_pure
    simp only [correctnessError, hb]
    simp [LevelledScheme.atDepth, clearScheme, List.map_map, Function.comp_def,
      Experiment.succProbability, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply]
  simp only [h0]
  exact negligible_zero

/-- `AnyArityCorrect` implies `def:lhe`(i) at every polynomially bounded depth family (the arity
premise is dropped), so inside `thm_p1_levelled` the first correctness clause follows from the second. -/
theorem anyArityCorrect_imp_correct (E : LevelledScheme) (h : E.AnyArityCorrect) :
    ∀ L : ℕ → ℕ, PolynomiallyBounded L → NegligiblyCorrect (E.atDepth L) := by
  intro L hL C bits _ hperm hlen
  exact h L hL C bits hperm hlen

end LevelledHE.Sanity.Delta

end
