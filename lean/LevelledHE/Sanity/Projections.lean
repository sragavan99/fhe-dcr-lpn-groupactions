module

public import LevelledHE.Statements.thm_p1_levelled
public import LevelledHE.Statements.lem_efficiency
public import LevelledHE.Statements.lem_samplers
public import LevelledHE.Statements.lem_slot_cost
public import LevelledHE.Sanity.Delta
public import LevelledHE.Statements.lem_rep
public import LevelledHE.Statements.lem_poly
public import LevelledHE.Statements.lem_dictionary_count
public import LevelledHE.Statements.lem_decode_dq
public import LevelledHE.Statements.lem_multihop
public import LevelledHE.Statements.thm_p1_fhe

/-!
# Projection checks: the obligations a statement exports, extracted from the statement itself

Gate 1 delta, external audit, group 1, finding 2: the earlier checks exercise the new predicates and
the prime bound separately (`eval_clause_new_to_old` takes the `TimedOn` clause as a hypothesis,
`clear_anyArityCorrect` tests a scheme, `Rlist_lt_two_pow_t` proves the formula independently), so
dropping a conjunct from its parent statement, or moving a quantifier, would leave them intact.
Here each obligation is **extracted from the parent**: the target is written out independently of
the parent's definition, and the proof only destructures the hypothesis. Dropping or weakening a
conjunct of the parent, reordering its quantifiers (such as moving `∃ B` of `thm_p1_levelled` inside the
parameters, or `∃ p` of `lem_slot_cost` inside a clause), or adding a hypothesis to it breaks the
check.

- `thm_p1_levelled` (with decision L20): **one absolute constant `B`**, chosen before the parameters, and
  for every admissible parameter tuple **one scheme** with its widths that satisfies at once
  `IsLevelledHE`, `AnyArityCorrect` and the eventual width bound with that `B`
  (`thm_p1_levelled_proj`). One `B` serves any two parameter tuples (`thm_p1_levelled_common_B`).
- `EfficiencyBounds p`: its Eval clause, on `EvalSupported` (decision L17), with the bound
  `p((L+1)²(|C|+1)(λ+1))` (`efficiencyBounds_eval`); composed with `eval_clause_new_to_old`
  (`Sanity/Delta.lean`), the Eval clause on the old domain of Enc outputs follows from
  `EfficiencyBounds` itself (`efficiencyBounds_eval_old`).
- `lem_samplers`: the clause added at `252fd8d2`, every `r ∈ ℛ` is below `2^t` when `t ≥ 64`
  (`lem_samplers_Rlist_lt`).
- `lem_slot_cost`: its six clauses, with given and with drawn coins, **under one polynomial** `p`
  chosen after the template (`lem_slot_cost_proj`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Projections

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits LevelledHE LevelledHE.LevelledScheme
open Turing.MultiTapeTM

/-! ### `thm_p1_levelled` -/

/-- **From `thm_p1_levelled`: one absolute `B`, then one scheme for both correctness clauses and the
widths.** Written out independently of `Statements.thm_p1_levelled`: `∃ B` before every parameter; for
each parameter tuple a single witness `(E, secretWidth, ciphertextWidth)` carrying `IsLevelledHE`,
`AnyArityCorrect` and `ciphertextWidth n ≤ B log^{θ+2} n` eventually. -/
theorem thm_p1_levelled_proj (h : Statements.thm_p1_levelled) :
    ∃ B : ℝ, ∀ εD εL δ : ℝ, 0 < εD → 0 < εL → 0 < δ → δ < 1 → (1 - δ) / 2 < min εD εL →
      ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
      DCRAssumption εD → LPNAssumption εL δ →
      ∃ (E : LevelledScheme) (sw cw : ℕ → ℕ),
        E.IsLevelledHE sw cw ∧ E.AnyArityCorrect ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, (cw n : ℝ) ≤ B * Real.logb 2 n ^ ((θ : ℝ) + 2) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun εD εL δ h1 h2 h3 h4 h5 θ h6 h7 h8 hD hL => ?_⟩
  obtain ⟨E, sw, cw, hHE, hAny, n₀, hn₀⟩ := hB εD εL δ h1 h2 h3 h4 h5 θ h6 h7 h8 hD hL
  exact ⟨E, sw, cw, hHE, hAny, n₀, hn₀⟩

/-- **The constant is common to all parameters** (decision L20): from `thm_p1_levelled`, one `B` serves
any two parameter tuples at once, each with its own scheme. With `∃ B` inside the parameters (the
reading before L20) this would not follow. -/
theorem thm_p1_levelled_common_B (h : Statements.thm_p1_levelled) :
    ∃ B : ℝ, ∀ (εD εL δ : ℝ) (θ : ℚ) (εD' εL' δ' : ℝ) (θ' : ℚ),
      (0 < εD ∧ 0 < εL ∧ 0 < δ ∧ δ < 1 ∧ (1 - δ) / 2 < min εD εL ∧
        1 ≤ θ ∧ 1 / εD < θ ∧ (θ : ℝ) < 2 / (1 - δ) ∧ DCRAssumption εD ∧ LPNAssumption εL δ) →
      (0 < εD' ∧ 0 < εL' ∧ 0 < δ' ∧ δ' < 1 ∧ (1 - δ') / 2 < min εD' εL' ∧
        1 ≤ θ' ∧ 1 / εD' < θ' ∧ (θ' : ℝ) < 2 / (1 - δ') ∧ DCRAssumption εD' ∧
        LPNAssumption εL' δ') →
      (∃ (E : LevelledScheme) (sw cw : ℕ → ℕ), E.IsLevelledHE sw cw ∧ E.AnyArityCorrect ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, (cw n : ℝ) ≤ B * Real.logb 2 n ^ ((θ : ℝ) + 2)) ∧
      (∃ (E : LevelledScheme) (sw cw : ℕ → ℕ), E.IsLevelledHE sw cw ∧ E.AnyArityCorrect ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, (cw n : ℝ) ≤ B * Real.logb 2 n ^ ((θ' : ℝ) + 2)) := by
  obtain ⟨B, hB⟩ := thm_p1_levelled_proj h
  refine ⟨B, fun εD εL δ θ εD' εL' δ' θ' p p' => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hD, hL⟩ := p
    exact hB εD εL δ h1 h2 h3 h4 h5 θ h6 h7 h8 hD hL
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hD, hL⟩ := p'
    exact hB εD' εL' δ' h1 h2 h3 h4 h5 θ' h6 h7 h8 hD hL

/-! ### `EfficiencyBounds`: the Eval clause -/

/-- **From `EfficiencyBounds p`: its Eval clause**, written out: one fair-coin machine for Eval on
the encoded inputs, whose schedule is within `p((L+1)²(|C|+1)(λ+1))` on `EvalSupported L` (an
evaluation key of `KeyGen(1^λ, 1^L)`, depth at most `L`, one word of at most `4t` bits per input). -/
theorem efficiencyBounds_eval (S : LevelledSetup) (p : Polynomial ℕ) (h : S.EfficiencyBounds p) :
    TimedOn encEvalInput encBits
      (fun a : ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) =>
        (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      S.EvalSupported
      (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) := by
  obtain ⟨-, -, -, -, -, hEval, -⟩ := h
  exact hEval

open Classical in
/-- Every ciphertext list can be shortened to the prefixes read by the evaluator. -/
theorem efficiencyBounds_prefix (S : LevelledSetup) (p : Polynomial ℕ) (h : S.EfficiencyBounds p)
    (lam : ℕ) (evk : EvaluationKey) (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    S.eval lam evk C cs =
      S.eval lam evk C (cs.map fun c => c.take (if S.Tests lam then 4 * (S.prm lam).t else 1)) := by
  obtain ⟨-, -, -, -, -, -, hPrefix⟩ := h
  with_reducible exact hPrefix lam evk C cs

/-- ... and so, by `eval_clause_new_to_old`, the Eval clause on the domain before decision L17
(outputs of Enc) follows from `EfficiencyBounds` itself. -/
theorem efficiencyBounds_eval_old (S : LevelledSetup) (p : Polynomial ℕ)
    (h : S.EfficiencyBounds p) :
    TimedOn encEvalInput encBits
      (fun a : ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) =>
        (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      (Sanity.Delta.EvalSupportedOld S)
      (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) :=
  Sanity.Delta.eval_clause_new_to_old S p (efficiencyBounds_eval S p h)

/-! ### `lem_samplers`: every `r ∈ ℛ` is below `2^t` -/

/-- **From `lem_samplers`: the clause of (c) added at `252fd8d2`**, written out: at every rational
`(α, θ, δ')` and `λ` with `t ≥ 64`, every `r ∈ ℛ` is below `2^t`. -/
theorem lem_samplers_Rlist_lt (h : Statements.lem_samplers) :
    ∀ (α θ δ' : ℚ) (lam : ℕ), 64 ≤ (params α θ δ' lam).t →
      ∀ r ∈ (params α θ δ' lam).Rlist, r < 2 ^ (params α θ δ' lam).t := by
  obtain ⟨-, -, -, hR, -⟩ := h
  exact hR

/-! ### `lem_slot_cost`: the six clauses under one polynomial -/

/-- **From `lem_slot_cost`: the six clauses, under one polynomial chosen after the template**,
written out: with given coins (deterministic machines, `DetTimedOn`) the lifted read, the decryption
polynomial and the slot; with the coins drawn by the capped field sampler (fair-coin machines,
`TimedOn`) the same three; each within `p(λ)` on its supported inputs. -/
theorem lem_slot_cost_proj (h : Statements.lem_slot_cost) :
    ∀ α θ δ' : ℚ, (∃ εD δ εL : ℝ, IsTemplate εD δ εL α θ δ') →
    ∃ p : Polynomial ℕ, ∀ nandGen identGen,
      let S : LevelledSetup := ⟨α, θ, δ', nandGen, identGen⟩
      DetTimedOn encReadInput encIntLists S.readComputation S.ReadSupported
        (fun _ a => p.eval a.1) ∧
      DetTimedOn encDecPolyInput (encList encIntBin) S.decPolyComputation S.DecPolySupported
        (fun _ a => p.eval a.1) ∧
      DetTimedOn encSlotInput encSlotOutput S.slotComputationWithCoefficients S.SlotSupported
        (fun _ a => p.eval a.1) ∧
      TimedOn encReadDrawnInput encIntLists S.readDrawn S.ReadDrawnSupported
        (fun _ a => p.eval a.1) ∧
      TimedOn encDecPolyDrawnInput (encList encIntBin) S.decPolyDrawn S.DecPolyDrawnSupported
        (fun _ a => p.eval a.1) ∧
      TimedOn encSlotDrawnInput encSlotOutput S.slotDrawnWithCoefficients S.SlotDrawnSupported
        (fun _ a => p.eval a.1) := by
  intro α θ δ' hT
  obtain ⟨p, hp⟩ := h α θ δ' hT
  refine ⟨p, fun nandGen identGen => ?_⟩
  obtain ⟨hRead, hDec, hSlot, hReadD, hDecD, hSlotD⟩ := hp nandGen identGen
  exact ⟨hRead, hDec, hSlot, hReadD, hDecD, hSlotD⟩

/-! ### Dictionary reduction and closed correctness -/

/-- Both the cap on each field and the multiplicity of choices at each coordinate enter the count. -/
theorem dictionary_count_projection (h : Statements.lem_dictionary_count) (π : TransitionParams) :
    (dictionary π).card = ∏ r ∈ π.R, ∑ j ∈ Finset.range (π.g r + 1),
      (π.d r).choose j * (r - 1) ^ j :=
  h π

theorem polynomial_projection (h : Statements.lem_poly) (π : TransitionParams)
    (F : (Var π → Bool) → ℚ) (hF : ∀ r ∈ π.R, fieldDegree (multilinearOf F) r ≤ 4 * π.W r)
    (f : Mask π) (hf : f.Admissible) :
    F (truePoint f) = boolEval (truePoint f) (dictionaryPoly π F) :=
  (h π).2.1.2 F hF f hf

/-- The decoder's public constants form a list even on a nonunit operand. -/
theorem decode_list_projection (h : Statements.lem_decode_dq)
    (α θ δ' : ℚ) (lam : ℕ) (hSetup : SetupTests α θ δ' lam)
    (k : TransitionKey (params α θ δ' lam).toTransitionParams) (hk : k.IsClosed) (c : ℕ) :
    IsDecList (params α θ δ' lam).t k.pub.N
      (closedDecodePowers (params α θ δ' lam).t k.pub.N (params α θ δ' lam).toTransitionParams.Q c) :=
  (h α θ δ' lam hSetup k hk c).1

/-- Two permitted evaluation requests give a bound of three per-evaluation errors. -/
theorem multihop_two (h : Statements.lem_multihop) (S : LevelledSetup)
    (hgen : IsLaneCircuitGenerator S.nandGen S.identGen) (lam : ℕ) (hSetup : S.Tests lam)
    (s : MultiHopStrategy (fun ℓ => NandCircuit ℓ 1) ClosedKeys)
    (hstop : MultiHopTrace.Stops (S.closedMultiHopRun lam s))
    (hbound : MultiHopTrace.BoundedEvaluations (S.closedMultiHopRun lam s) 2) :
    (MultiHopTrace.errorProbability (S.closedMultiHopRun lam s)
      (fun k => S.closedDec lam k.sk) : ℝ) ≤ 3 * closedError lam :=
  (h S hgen lam 2 hSetup s hstop hbound).2

/-- The width constant is uniform in the template and the evaluation key is part of public IND-CPA. -/
theorem thm_p1_fhe_projection (h : Statements.thm_p1_fhe) :
    ∃ B : ℝ,
    ∀ εD εL δ : ℝ, 0 < εD → 0 < εL → 0 < δ → δ < 1 → (1 - δ) / 2 < min εD εL →
      ∀ θ : ℚ, 1 ≤ θ → 1 / εD < θ → (θ : ℝ) < 2 / (1 - δ) →
        ∀ α δ' : ℚ, IsTemplate εD δ εL α θ δ' → KeyCycleAssumption α θ δ' →
          ∃ (E : Homomorphic.Scheme) (width : ℕ → ℕ),
            IsFHE E width ∧ MultiHopCorrect E ∧
              Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool E.keyGen E.encrypt ∧
              ∃ n₀ : ℕ, ∀ n ≥ n₀, (width n : ℝ) ≤ B * Real.logb 2 n ^ ((θ : ℝ) + 2) := h

end LevelledHE.Sanity.Projections

end
