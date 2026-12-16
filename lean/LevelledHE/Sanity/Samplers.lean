module

public import LevelledHE.Defs.Samplers
public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.Assumptions
public import CslibFrontier.Languages.Probabilistic.Semantics
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.NatLog

/-!
# Sanity checks for `Defs/Samplers.lean`

- `natOfBits`: least significant bit first (`[true, true, false]` is `3`, not `6`); `k` fair bits
  read as a number are uniform on `[0, 2^k)` (`eval_fairNumber`, in general).
- `CappedSampler.run`, `exhaustion`: the fair-bits request (`bits k`, one draw that always succeeds)
  is never exhausted; a capped sampler with cap `0` (the prime sampler at `v = 0`) is always
  exhausted, so the bound `e^{-8v²}` of `lem:samplers`(a) is tight at `v = 0` and a strict bound
  would be false there; a unit request for the modulus `0` is always exhausted, so a program making
  it satisfies `DrawsAtMost` for no `ε < 1` (Enc's guard on a dummy key avoids it,
  `Sanity.Levelled.enc_dummy`).
- `SamplerRequest.sampler`: the caps are the paper's (`32 t v²`, `128 t²`, `t²`; by `rfl`); the
  success tests on instances (prime and different from the first prime; below `N²` and coprime to
  `N`, including `16 ∈ [N, N²)` at `N = 15`; below `r`), with negative controls (the second prime
  rejects the first; `N` itself is not a unit; `226`, coprime to `15`, is not below `15²`; `r` is not
  a field element; the mutant unit test `c < N` rejects `16`).
- (a) One draw of the prime sampler is uniform on `[2^(t-1), 2^t)` for every `t ≥ 1` (a draw without
  the offset `2^(t-1)` is told apart at `t = 3`); `drawModulus` never returns `p = q` (a
  `drawModulus` that does not pass `avoid` can return `(5, 5)` at `t = 3`).
- (b) The unit sampler draws `4t` bits; at `t = 3`, `N = 35` they reach the unit `35² - 1`, which
  `2t` bits do not.
- (c) `exact` is one draw conditioned on success: the exact field sampler is uniform on `[0, r)` and
  never fails (for every `r > 0`); an unconditioned `exact` is told apart at `r = 3`.
- (d) With exact draws, `drawNoise` outputs a nonzero `x` with probability `2^{-k} Pr[field draw x]`
  (it replaces exactly when the `k` bits are all `0`); a `drawNoise` replacing on `≠ 0` is told
  apart at `k = 2`, `r = 3`. With fixed answers (bits `0`, then `3`; field `1`) `drawNoise` outputs
  `1`, then `0`, which pins the trigger to the all-zero word (nonzero marginals alone would not:
  replacing on the all-ones word has the same ones; gate 1b external audit, group 2, finding 9).
- NAND slots draw the coins of two decryption polynomials (`Defs/Levelled.lean`, `drawSlotCoins`): at
  a toy with one lift coin all four pairs of coins `(0, 0), (0, 1), (1, 0), (1, 1)` of the two
  operands are reachable, so the second coins are neither a copy nor a function (such as the
  complement) of the first; a slot drawing one polynomial's coins is told apart. (The probabilities,
  `1/4` each, are not computed.)
- **The exact clauses of `lem_samplers`** (gate 1b, round 2, group 2, finding 2), from a general
  lemma (`exact_of_uniform`: the exact sampler of a uniform draw is uniform on its successes):
  (a) at `t = 3`, with exact draws, `drawModulus` has exactly the law `dcrModulusLaw 3`, uniform on
  `{(5, 7), (7, 5)}`; negative controls: at `t = 2` the exact draw gives `(2, 3)` probability `1/2`
  while `dcrModulusLaw 2` is the fixed point `(5, 7)` (the clause needs its hypothesis on `t`), and
  the mutant without `avoid` gives `(5, 5)` probability `1/4`;
  (b) at `t = 3`, `N = 35` the exact unit sampler is uniform on the `φ(35²) = 840` units below `35²`;
  negative controls: at `t = 1`, `N = 5` (not a modulus) it gives `some 1` probability `1/12`, not
  `1/φ(25) = 1/20` (the clause needs `IsModulus`), and the mutant test `c < N` gives `1/24`.
- `DrawsAtMost`: one draw whose sampler is exhausted with probability at most `ε` satisfies it with
  `m = 1`, and does not with `m = 0`; a draw whose sampler is exhausted with probability `1` does
  not satisfy it for any `ε < 1`. Continuations (gate 1b external audit, group 2, finding 9 and
  instance A4): a request for the modulus `0` (always exhausted) behind an answer the fair-bits
  request never gives (`none`) does not count, so the program satisfies `DrawsAtMost` with `ε = 0`;
  behind the answer `some 1`, which it gives with probability `1/2`, no `ε < 1` works.
- Fallbacks: the unit sampler's (`1`) and the field sampler's (`0`), by `rfl` (`drawModulus`
  returns `none` when exhausted, by its definition; `drawBits` never falls back, its request is never
  exhausted).

The clause added to (c) at `252fd8d2` ("every `r ∈ ℛ` is less than `2^t`") is proved, with its
negative control, in `Sanity/Params.lean` (`Rlist_lt_two_pow_t`, `not_Rlist_lt_two_pow_t0`).

Not checked here: the bounds on the success probabilities and on exhaustion in (a)–(c), (e) and the
coupling (f), which are the statement `lem:samplers` itself; the exact clauses (a), (b) beyond the
small instances above (they assume `t ≥ 64`, resp. `IsModulus t N`, for every `t`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Samplers

open Cslib Cslib.Probability LevelledHE
open scoped ENNReal

/-! ### Numbers from bits -/

/-- `natOfBits` reads least significant bit first: `[true, false, true]` is `5`. -/
example : natOfBits [true, false, true] = 5 := by decide

/-- Negative control: `[true, true, false]` is `3`, not `6` (the most-significant-first reading). -/
example : natOfBits [true, true, false] = 3 ∧ natOfBits [true, true, false] ≠ 6 := by decide

/-! ### Capped samplers -/

/-- The fair-bits request draws once and always succeeds. -/
example (k : ℕ) : (SamplerRequest.bits k).sampler.cap = 1 ∧
    ∀ x, (SamplerRequest.bits k).sampler.good x := ⟨rfl, fun _ => trivial⟩

/-- The fair-bits request is never exhausted. -/
theorem bits_exhaustion (k : ℕ) : (SamplerRequest.bits k).sampler.exhaustion = 0 := by
  unfold CappedSampler.exhaustion CappedSampler.run
  rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_none]
  simp [SamplerRequest.sampler]

/-- With cap `0` (the prime sampler at `v = 0`) the sampler is always exhausted: the bound
`e^{-8v²} = 1` of `lem:samplers`(a) is attained at `v = 0`. -/
theorem prime_exhaustion_v0 (t : ℕ) (avoid : Option ℕ) :
    (SamplerRequest.prime t 0 avoid).sampler.exhaustion = 1 := by
  simp [CappedSampler.exhaustion, CappedSampler.run, SamplerRequest.sampler]

/-- The caps of the scheme's samplers are the paper's. -/
example (t v N r : ℕ) (avoid : Option ℕ) :
    (SamplerRequest.prime t v avoid).sampler.cap = 32 * t * v ^ 2 ∧
    (SamplerRequest.unit t N).sampler.cap = 128 * t ^ 2 ∧
    (SamplerRequest.field t r).sampler.cap = t ^ 2 := ⟨rfl, rfl, rfl⟩

/-- The success tests: `7` is a good second prime after `5`; `5` is not (it is the first prime);
`9` is not prime. (This checks the predicate only: at `t = 4` the draws lie in `[8, 16)`, so `5`
and `7` are never drawn there.) -/
example : (SamplerRequest.prime 4 1 (some 5)).sampler.good 7 ∧
    ¬ (SamplerRequest.prime 4 1 (some 5)).sampler.good 5 ∧
    ¬ (SamplerRequest.prime 4 1 none).sampler.good 9 := by
  refine ⟨⟨(by norm_num : Nat.Prime 7), by simp⟩, fun h => h.2 rfl,
    fun h => absurd h.1 (by norm_num : ¬ Nat.Prime 9)⟩

/-- The unit test for `N = 15`: `2` succeeds; `15` (not coprime) and `225 = N²` (not below `N²`)
fail. -/
example : (SamplerRequest.unit 3 15).sampler.good 2 ∧
    ¬ (SamplerRequest.unit 3 15).sampler.good 15 ∧
    ¬ (SamplerRequest.unit 3 15).sampler.good 225 := by
  refine ⟨⟨by norm_num, by decide⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd h.2 (by decide)
  · exact absurd h.1 (by norm_num)

/-- The bound `c < N²` alone: `226 = 2 · 113` is coprime to `15` but not below `225` (`225` itself
also fails coprimality, so it does not isolate the bound; gate 1b external audit, group 2, sanity
table). -/
example : ¬ (SamplerRequest.unit 3 15).sampler.good 226 ∧ Nat.Coprime 226 15 :=
  ⟨fun h => absurd h.1 (by norm_num), by decide⟩

/-- Mutant: the unit test with the bound `c < N` in place of `c < N²` (successes only below `N`). -/
def unitGoodBelowN (N c : ℕ) : Prop := c < N ∧ Nat.Coprime c N

/-- **A unit test success in `[N, N²)`** (gate 1b, round 2, group 2, finding 2(i)): for `N = 15`,
`16` is below `N² = 225` and coprime to `15`, so the unit sampler accepts it; the mutant test
`unitGoodBelowN` (`c < N` instead of `c < N²`) rejects it. With the mutant both unit-law clauses of
`lem_samplers`(b) would be false (its successes are the `φ(N)` units below `N`, not the `φ(N²)`
units below `N²`; `mutant_unitSamplerBelowN_exact` below). -/
theorem unit_good_16 : (SamplerRequest.unit 3 15).sampler.good 16 ∧ ¬ unitGoodBelowN 15 16 :=
  ⟨⟨by norm_num, by decide⟩, fun h => absurd h.1 (by norm_num)⟩

/-- The field test for `r = 5`: `4` succeeds, `5` fails. -/
example : (SamplerRequest.field 3 5).sampler.good 4 ∧ ¬ (SamplerRequest.field 3 5).sampler.good 5 :=
  ⟨show 4 < 5 by decide, fun h => absurd (show 5 < 5 from h) (by decide)⟩

/-! ### The hypothesis of `lem:samplers`(f) -/

/-- One draw, whose sampler is exhausted with probability at most `ε`, makes at most one draw. -/
example {ι β : Type} (sampler : ι → CappedSampler β) (q : ι) (ε : ℝ≥0∞)
    (hq : (sampler q).exhaustion ≤ ε) :
    DrawsAtMost sampler ε (OracleComp.query (spec := fun _ : ι => Option β) q >>= pure) 1 :=
  .queryBind q pure 0 hq fun o _ => .pure o 0

/-- Negative control: one draw does not make at most `0` draws. -/
example {ι β : Type} (sampler : ι → CappedSampler β) (q : ι) (ε : ℝ≥0∞) :
    ¬ DrawsAtMost sampler ε (OracleComp.query (spec := fun _ : ι => Option β) q >>= pure) 0 := by
  intro h
  generalize hP : (OracleComp.query (spec := fun _ : ι => Option β) q >>= pure) = P at h
  generalize hm : (0 : ℕ) = m at h
  cases h with
  | pure a m => cases hP
  | queryBind q' cont m _ _ => omega

/-- Negative control: a draw from a sampler with cap `0` (always exhausted) is not within any
`ε < 1`. -/
example (t : ℕ) (avoid : Option ℕ) (ε : ℝ≥0∞) (hε : ε < 1) (m : ℕ) :
    ¬ DrawsAtMost SamplerRequest.sampler ε (drawPrime t 0 avoid >>= pure) m := by
  intro h
  generalize hP : (drawPrime t 0 avoid >>= pure) = P at h
  cases h with
  | pure a m => cases hP
  | queryBind q' cont m hq _ =>
    injection hP with hq'
    subst hq'
    rw [prime_exhaustion_v0] at hq
    exact absurd (hε.trans_le hq) (lt_irrefl ε)

/-! ### Fallbacks -/

/-- The unit sampler's fallback is `1`, the field sampler's `0`. -/
example (t N r : ℕ) :
    drawUnit t N = (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ)
      (.unit t N) >>= fun o => pure (o.getD 1)) ∧
    drawField t r = (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ)
      (.field t r) >>= fun o => pure (o.getD 0)) := ⟨rfl, rfl⟩

/-! ### Fair bits and one draw -/

/-- `natOfBits` of a word given as a function is Batteries' `Nat.ofBits` of the function. -/
theorem natOfBits_ofFn {k : ℕ} (f : Fin k → Bool) : natOfBits (List.ofFn f) = Nat.ofBits f := by
  unfold natOfBits
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_ofBits, Nat.testBit_ofBits]
  simp [List.length_ofFn]

/-- A number below `2^k` is `Nat.ofBits` of its own low `k` bits. -/
theorem ofBits_testBit {k x : ℕ} (hx : x < 2 ^ k) : Nat.ofBits (fun i : Fin k => x.testBit i) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_ofBits]
  split_ifs with h
  · rfl
  · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Distinct words of `k` bits are distinct numbers. -/
theorem ofBits_injective (k : ℕ) : Function.Injective (Nat.ofBits : (Fin k → Bool) → ℕ) := by
  intro f g h
  funext i
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_ofBits, i.2, dite_true] at this
  exact this

/-- **`k` fair bits read as a number are uniform on `[0, 2^k)`** (`fairNumber`, the draw of
`lem:samplers`(b)–(d)). A reading that lost or repeated values (for instance bits read with a wrong
length) would fail it. A tool for the checks below. -/
theorem eval_fairNumber (k x : ℕ) :
    ProbComp.eval (fairNumber k) x = if x < 2 ^ k then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  rw [fairNumber, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp]
  have hg : (natOfBits ∘ List.ofFn : (Fin k → Bool) → ℕ) = Nat.ofBits := by
    funext f; exact natOfBits_ofFn f
  rw [hg, PMF.map_apply]
  have hcard : (Fintype.card (Fin k → Bool) : ℝ≥0∞) = 2 ^ k := by simp
  split_ifs with hx
  · rw [tsum_eq_single (fun i : Fin k => x.testBit i)]
    · split_ifs with h
      · rw [PMF.uniformOfFintype_apply, hcard]
      · exact absurd (ofBits_testBit hx).symm h
    · intro f hf
      have hne : ¬ x = Nat.ofBits f := by
        intro h
        apply hf
        apply ofBits_injective k
        rw [ofBits_testBit hx, h]
      simp only [hne, ite_false]
  · refine tsum_eq_zero_iff.mpr fun f => ?_
    have hne : ¬ x = Nat.ofBits f := by
      rintro rfl
      exact hx (Nat.ofBits_lt_two_pow f)
    simp only [hne, ite_false]

/-! ### The prime sampler (a) -/

/-- **One draw of the prime sampler is uniform on `[2^(t-1), 2^t)`** (`lem:samplers`(a), for every
`t ≥ 1`): `2^(t-1)` plus `t - 1` fair bits. It would catch a draw without the offset
(`primeAttemptNoOffset`) or with `t` bits. -/
theorem eval_primeAttempt (t : ℕ) (ht : 1 ≤ t) (x : ℕ) :
    ProbComp.eval (primeAttempt t) x =
      if 2 ^ (t - 1) ≤ x ∧ x < 2 ^ t then ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ else 0 := by
  have h2 : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [primeAttempt, ProbComp.eval_map, PMF.map_apply]
  by_cases hx : 2 ^ (t - 1) ≤ x
  · rw [tsum_eq_single (x - 2 ^ (t - 1))]
    · rw [ite_eq_left (by omega), eval_fairNumber]
      congr 1
      apply propext
      constructor
      · intro h; exact ⟨hx, by omega⟩
      · intro h; omega
    · intro y hy
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    refine tsum_eq_zero_iff.mpr fun y => ?_
    rw [ite_eq_right (by omega)]

/-- Mutant: the prime sampler's draw without the offset `2^(t-1)`. -/
noncomputable def primeAttemptNoOffset (t : ℕ) : ProbComp ℕ := fairNumber (t - 1)

/-- **The mutant without the offset is told apart**: at `t = 3` it never draws `5` (it is uniform on
`[0, 4)`), while one draw of the prime sampler is `5` with probability `1/4`. -/
theorem mutant_primeAttemptNoOffset : ProbComp.eval (primeAttemptNoOffset 3) 5 = 0 ∧
    ProbComp.eval (primeAttempt 3) 5 = 4⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [primeAttemptNoOffset, eval_fairNumber]; norm_num
  · rw [eval_primeAttempt 3 (by norm_num)]; norm_num

/-- The results of a program of the scheme as run are those reached along answers of its capped samplers. -/
theorem support_run {α : Type} (P : DrawComp α) :
    (ProbComp.eval (DrawComp.run P)).support =
      OracleComp.supportWith (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) P := by
  rw [DrawComp.run, cappedRun, ProbComp.eval_eq_evalWith, OracleComp.evalWith_interpret,
    OracleComp.support_evalWith]
  rfl

/-- A result of the capped prime sampler passes its test (prime, and not the avoided prime). -/
theorem good_of_mem_support_prime {t v : ℕ} {avoid : Option ℕ} {p : ℕ}
    (h : some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support) :
    p.Prime ∧ some p ≠ avoid := by
  rw [ProbComp.support_eval] at h
  unfold CappedSampler.run at h
  let _ := (SamplerRequest.prime t v avoid).sampler.decGood
  exact (OracleComp.mem_supportWith_retry h).1

/-- **The two primes of a modulus are distinct**: every pair `(p, q)` that `drawModulus` can return
has `p ≠ q`, because the second draw rejects the first prime (`avoid`). A `drawModulus` that did not
pass `avoid` fails this (`mutant_drawModulusNoAvoid`). -/
theorem drawModulus_ne (t v p q : ℕ)
    (h : some (p, q) ∈ (ProbComp.eval (DrawComp.run (drawModulus t v))).support) : p ≠ q := by
  rw [support_run] at h
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some p' =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨o', ho', h⟩ := h
    cases o' with
    | none => simp at h
    | some q' =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := (good_of_mem_support_prime ho').2
      intro hpq; exact this (by rw [hpq])

/-- A prime that one draw can return and that passes the test is a possible result of the capped prime sampler (cap `≥ 1`). -/
theorem mem_support_prime_run (t v : ℕ) (avoid : Option ℕ) (p : ℕ) (hcap : 0 < 32 * t * v ^ 2)
    (hp : ProbComp.eval (primeAttempt t) p ≠ 0) (hgood : p.Prime ∧ some p ≠ avoid) :
    some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support := by
  have hp' : p ∈ (ProbComp.eval (primeAttempt t)).support := hp
  rw [ProbComp.support_eval] at hp' ⊢
  obtain ⟨c, hc⟩ : ∃ c, 32 * t * v ^ 2 = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hcap).symm⟩
  unfold CappedSampler.run
  simp only [SamplerRequest.sampler, hc, OracleComp.retry_succ, OracleComp.mem_supportWith_bind_iff]
  refine ⟨p, hp', ?_⟩
  simp [hgood]

/-- Mutant: `drawModulus` whose second draw does not reject the first prime. -/
def drawModulusNoAvoid (t v : ℕ) : DrawComp (Option (ℕ × ℕ)) := do
  match ← drawPrime t v none with
  | none => pure none
  | some p =>
    match ← drawPrime t v none with
    | none => pure none
    | some q => pure (some (p, q))

/-- **The mutant without `avoid` is told apart**: at `t = 3`, `v = 1` it can return `(5, 5)` (not a
modulus), which `drawModulus` cannot. -/
theorem mutant_drawModulusNoAvoid :
    some (5, 5) ∈ (ProbComp.eval (DrawComp.run (drawModulusNoAvoid 3 1))).support ∧
    some (5, 5) ∉ (ProbComp.eval (DrawComp.run (drawModulus 3 1))).support := by
  refine ⟨?_, fun h => drawModulus_ne 3 1 5 5 h rfl⟩
  have h5 : some 5 ∈ (ProbComp.eval (SamplerRequest.prime 3 1 none).sampler.run).support :=
    mem_support_prime_run 3 1 none 5 (by norm_num)
      (by rw [eval_primeAttempt 3 (by norm_num)]; norm_num) ⟨by norm_num, by simp⟩
  rw [support_run]
  simp only [drawModulusNoAvoid, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query]
  exact ⟨some 5, h5, by
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query]
    exact ⟨some 5, h5, by simp⟩⟩

/-! ### The unit sampler (b) -/

/-- The unit sampler draws `4t` fair bits (`lem:samplers`(b)). -/
theorem unit_attempt (t N : ℕ) : (SamplerRequest.unit t N).sampler.attempt = fairNumber (4 * t) := rfl

/-- **The unit sampler's `4t` bits reach every unit below `N²`**: at `t = 3`, `N = 35`, the unit
`1224 = 35² - 1` is drawn with probability `2^{-12}`; a draw of `2t = 6` bits (a mutant) never
reaches it (`1224 ≥ 2^6`), so its successful draws would not be uniform on the units. -/
theorem unit_attempt_1224 : ProbComp.eval (SamplerRequest.unit 3 35).sampler.attempt 1224 =
    ((2 : ℝ≥0∞) ^ 12)⁻¹ ∧ ProbComp.eval (fairNumber (2 * 3)) 1224 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [unit_attempt, eval_fairNumber]; norm_num
  · rw [eval_fairNumber]; norm_num

/-- A unit request for the modulus `0` (what Enc would make on a dummy key without its guard,
`Sanity.Levelled.enc_dummy`) is always exhausted: no draw is below `0² = 0`. -/
theorem unit_zero_exhaustion (t : ℕ) : (SamplerRequest.unit t 0).sampler.exhaustion = 1 := by
  unfold CappedSampler.exhaustion CappedSampler.run
  rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_none]
  simp only [SamplerRequest.sampler]
  simp [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]

/-- Hence a program that makes such a request satisfies the hypothesis `DrawsAtMost` of
`lem:samplers`(f) for no `ε < 1` (gate 1b pre-pass, note N2): Enc's guard is needed. -/
theorem not_drawsAtMost_unit_zero (t m : ℕ) (ε : ℝ≥0∞) (hε : ε < 1) :
    ¬ DrawsAtMost SamplerRequest.sampler ε (drawUnit t 0) m := by
  intro h
  unfold drawUnit at h
  generalize hP : (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ)
    (SamplerRequest.unit t 0) >>= fun o => pure (o.getD 1)) = P at h
  cases h with
  | pure a m => cases hP
  | queryBind q' cont m hq _ =>
    injection hP with hq'
    subst hq'
    rw [unit_zero_exhaustion] at hq
    exact absurd (hε.trans_le hq) (lt_irrefl ε)

/-! ### `DrawsAtMost` along the supported answers only (gate 1b external audit, group 2, A4) -/

/-- The capped fair-bits request returns `some x` for every `x < 2^k`. -/
theorem mem_support_bits_run (k x : ℕ) (hx : x < 2 ^ k) :
    some x ∈ (ProbComp.eval (SamplerRequest.bits k).sampler.run).support := by
  have hp : x ∈ (ProbComp.eval (fairNumber k)).support := by
    rw [PMF.mem_support_iff, eval_fairNumber, ite_eq_left hx]
    simp
  rw [ProbComp.support_eval] at hp ⊢
  unfold CappedSampler.run
  rw [show (SamplerRequest.bits k).sampler.cap = 0 + 1 from rfl, OracleComp.retry_succ,
    OracleComp.mem_supportWith_bind_iff]
  refine ⟨x, hp, ?_⟩
  simp [SamplerRequest.sampler]

/-- The capped fair-bits request never returns `none`. -/
theorem none_not_mem_support_bits_run (k : ℕ) :
    none ∉ (ProbComp.eval (SamplerRequest.bits k).sampler.run).support := by
  rw [PMF.mem_support_iff, not_not]
  exact bits_exhaustion k

/-- A program that asks one fair bit and, only if that request is exhausted (`none`, which never
happens), asks a unit for the modulus `0` (always exhausted). -/
def bitsThenUnitIfNone (t : ℕ) : DrawComp ℕ :=
  OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.bits 1) >>= fun o =>
    match o with
    | none => drawUnit t 0
    | some _ => pure 0

/-- The same program with the guard `o = some 1`: the unit request is reached with probability
`1/2`. -/
def bitsThenUnitIfOne (t : ℕ) : DrawComp ℕ :=
  OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.bits 1) >>= fun o =>
    if o = some 1 then drawUnit t 0 else pure 0

/-- **`DrawsAtMost` charges only the continuations of supported answers**: behind the answer `none`,
which the fair-bits request never gives, the always-exhausted unit request does not count, and the
program makes at most one draw, each exhausted with probability at most `0`. -/
theorem drawsAtMost_bitsThenUnitIfNone (t : ℕ) :
    DrawsAtMost SamplerRequest.sampler 0 (bitsThenUnitIfNone t) 1 := by
  refine .queryBind (SamplerRequest.bits 1) _ 0 (by rw [bits_exhaustion]) fun o ho => ?_
  cases o with
  | none => exact absurd ho (none_not_mem_support_bits_run 1)
  | some x => exact .pure 0 0

/-- **Negative control: behind a supported answer the continuation counts.** With the guard
`some 1` (an answer of probability `1/2`), the program reaches the unit request for the modulus `0`
(exhausted with probability `1`), and satisfies `DrawsAtMost` for no `ε < 1` and no budget. This is
why Enc must skip the request on a dummy key even though dummy keys are rare. -/
theorem not_drawsAtMost_bitsThenUnitIfOne (t m : ℕ) (ε : ℝ≥0∞) (hε : ε < 1) :
    ¬ DrawsAtMost SamplerRequest.sampler ε (bitsThenUnitIfOne t) m := by
  intro h
  generalize hP : bitsThenUnitIfOne t = P at h
  cases h with
  | pure a m => cases hP
  | queryBind q cont m hq hcont =>
    unfold bitsThenUnitIfOne at hP
    injection hP with hq' hcont'
    subst hq'
    have hc := congrFun hcont' (some 1)
    simp only [PFunctor.FreeM.pure_bind, ite_true] at hc
    have := hcont (some 1) (mem_support_bits_run 1 1 (by norm_num))
    rw [← hc] at this
    exact not_drawsAtMost_unit_zero t m ε hε this

/-! ### The exact field sampler (c) -/

/-- One draw of the field sampler for `r`, as `some` of the draw when it is below `r`: each
`a < r` with probability `2^{-⌈log r⌉}`. -/
theorem eval_field_attemptOption_some (t r a : ℕ) :
    ProbComp.eval (SamplerRequest.field t r).sampler.attemptOption (some a) =
      if a < r then ((2 : ℝ≥0∞) ^ Nat.clog 2 r)⁻¹ else 0 := by
  have hr : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by norm_num) r
  unfold CappedSampler.attemptOption
  rw [ProbComp.eval_map, PMF.map_apply]
  simp only [SamplerRequest.sampler]
  by_cases ha : a < r
  · rw [tsum_eq_single a]
    · simp [ha, eval_fairNumber, show a < 2 ^ Nat.clog 2 r by omega]
    · intro b hb
      by_cases hb' : b < r
      · simp [hb', Ne.symm hb]
      · simp [hb']
  · simp only [ha, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun b => ?_
    by_cases hb' : b < r
    · have hab : a ≠ b := fun h => ha (h ▸ hb')
      simp [hb', hab]
    · simp [hb']

/-- **The exact field sampler is uniform on `[0, r)`** (`exact`, one draw conditioned on success;
the new last clause of `lem_samplers`, here for every `r > 0` and every `t`). An unconditioned
`exact` (`mutant_exactNoCond`) would fail it. -/
theorem exact_field (t r : ℕ) (hr0 : 0 < r) (a : ℕ) :
    (SamplerRequest.field t r).sampler.exact (some a) = if a < r then (r : ℝ≥0∞)⁻¹ else 0 := by
  have hsome := eval_field_attemptOption_some t r
  have hc0 : ((2 : ℝ≥0∞) ^ Nat.clog 2 r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have hgood : ∃ o ∈ ({o : Option ℕ | o.isSome = true} : Set (Option ℕ)),
      o ∈ (ProbComp.eval (SamplerRequest.field t r).sampler.attemptOption).support := by
    refine ⟨some 0, rfl, ?_⟩
    rw [PMF.mem_support_iff, hsome, ite_eq_left hr0]
    exact hc0
  have hmass : (ProbComp.eval (SamplerRequest.field t r).sampler.attemptOption).toOuterMeasure
      {o : Option ℕ | o.isSome = true} = r * ((2 : ℝ≥0∞) ^ Nat.clog 2 r)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_eq_of_inter_support_eq
      (t := ((Finset.range r).image some : Finset (Option ℕ))),
      PMF.toOuterMeasure_apply_finset, Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
    · rw [Finset.sum_congr rfl fun x hx => by rw [hsome, ite_eq_left (Finset.mem_range.mp hx)]]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · ext o
      cases o with
      | none => simp
      | some b =>
        simp only [Set.mem_inter_iff, PMF.mem_support_iff, hsome]
        by_cases hb : b < r
        · simp [hb, hc0]
        · simp [hb]
  unfold CappedSampler.exact
  rw [OracleComp.totalConditionedSome_of_exists _ hgood, OracleComp.conditionedSome,
    PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmass,
    Set.indicator_of_mem (show some a ∈ {o : Option ℕ | o.isSome = true} from rfl), hsome]
  by_cases ha : a < r
  · rw [ite_eq_left ha, ite_eq_left ha, ENNReal.mul_inv (by simp) (by simp), inv_inv,
      ← mul_assoc, mul_comm _ (r : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
      mul_one]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul]

/-- The exact field sampler never fails (`r > 0`). -/
theorem exact_field_none (t r : ℕ) (hr0 : 0 < r) :
    (SamplerRequest.field t r).sampler.exact none = 0 := by
  have hsome := eval_field_attemptOption_some t r
  have hgood : ∃ o ∈ ({o : Option ℕ | o.isSome = true} : Set (Option ℕ)),
      o ∈ (ProbComp.eval (SamplerRequest.field t r).sampler.attemptOption).support := by
    refine ⟨some 0, rfl, ?_⟩
    rw [PMF.mem_support_iff, hsome, ite_eq_left hr0]
    exact ENNReal.inv_ne_zero.mpr (by simp)
  unfold CappedSampler.exact
  rw [OracleComp.totalConditionedSome_of_exists _ hgood, OracleComp.conditionedSome,
    PMF.filter_apply, Set.indicator_of_notMem (by simp), zero_mul]

/-- **`exact` is conditioned on success**: at `r = 3` (two fair bits per draw) the exact field
sampler gives `0` probability `1/3` and never fails; an unconditioned `exact`, the law of one draw
(`attemptOption`), would give `0` probability `1/4` (and fail with probability `1/4`). -/
theorem mutant_exactNoCond (t : ℕ) :
    ProbComp.eval (SamplerRequest.field t 3).sampler.attemptOption (some 0) = 4⁻¹ ∧
    (SamplerRequest.field t 3).sampler.exact (some 0) = 3⁻¹ ∧
    (SamplerRequest.field t 3).sampler.exact none = 0 := by
  refine ⟨?_, ?_, exact_field_none t 3 (by norm_num)⟩
  · rw [eval_field_attemptOption_some]; norm_num
  · rw [exact_field t 3 (by norm_num)]; norm_num

/-! ### Replacement noise (d) -/

/-- The exact sampler of `k` fair bits is the law of the bits, as `some` (it never fails). -/
theorem exact_bits (k : ℕ) (o : Option ℕ) :
    (SamplerRequest.bits k).sampler.exact o = (ProbComp.eval (fairNumber k)).map some o := by
  have hmap : ProbComp.eval (SamplerRequest.bits k).sampler.attemptOption =
      (ProbComp.eval (fairNumber k)).map some := by
    unfold CappedSampler.attemptOption
    rw [ProbComp.eval_map]
    simp [SamplerRequest.sampler]
  have hgood : ∃ o ∈ ({o : Option ℕ | o.isSome = true} : Set (Option ℕ)),
      o ∈ (ProbComp.eval (SamplerRequest.bits k).sampler.attemptOption).support := by
    obtain ⟨b, hb⟩ := (ProbComp.eval (fairNumber k)).support_nonempty
    exact ⟨some b, rfl, by rw [hmap, PMF.support_map]; exact ⟨b, hb, rfl⟩⟩
  have hone : (ProbComp.eval (SamplerRequest.bits k).sampler.attemptOption).toOuterMeasure
      {o : Option ℕ | o.isSome = true} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff, hmap, PMF.support_map]
    rintro _ ⟨b, -, rfl⟩
    rfl
  unfold CappedSampler.exact
  rw [OracleComp.totalConditionedSome_of_exists _ hgood, OracleComp.conditionedSome,
    PMF.filter_apply, ← PMF.toOuterMeasure_apply, hone, inv_one, mul_one, hmap]
  cases o with
  | none => simp [PMF.map_apply]
  | some b => rw [Set.indicator_of_mem (show some b ∈ {o : Option ℕ | o.isSome = true} from rfl)]

/-- With exact draws, a nonzero field element `x` is drawn with the exact sampler's probability of `some x`. -/
theorem exactEval_drawField (t r x : ℕ) (hx : x ≠ 0) :
    DrawComp.exactEval (drawField t r) x = (SamplerRequest.field t r).sampler.exact (some x) := by
  unfold DrawComp.exactEval exactRun drawField
  rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.bind_apply,
    tsum_eq_single (some x)]
  · simp
  · intro o ho
    cases o with
    | none => simp [hx]
    | some y =>
      have : x ≠ y := fun h => ho (h ▸ rfl)
      simp [this]

/-- With exact draws, `drawBits k` has the law of `k` fair bits read as a number. -/
theorem exactEval_drawBits (k : ℕ) : DrawComp.exactEval (drawBits k) = ProbComp.eval (fairNumber k) := by
  have h : (SamplerRequest.bits k).sampler.exact = (ProbComp.eval (fairNumber k)).map some :=
    PMF.ext (exact_bits k)
  unfold DrawComp.exactEval exactRun drawBits
  rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, h, PMF.bind_map]
  simp only [Function.comp_def, OracleComp.evalWith_pure, Option.getD_some]
  exact PMF.bind_pure _

/-- With exact draws, a program that starts with `drawBits k` continues on a uniform number below `2^k`. -/
theorem exactEval_drawBits_bind {α : Type} (k : ℕ) (f : ℕ → DrawComp α) :
    DrawComp.exactEval (drawBits k >>= f) =
      (ProbComp.eval (fairNumber k)).bind fun b => DrawComp.exactEval (f b) := by
  rw [← exactEval_drawBits]
  exact OracleComp.evalWith_bind _ _ _

/-- **`drawNoise` replaces exactly when all `k` bits are `0`**: with exact draws, a nonzero value
`x` has probability `Pr[k fair bits read 0] · Pr[the field sampler draws x] = 2^{-k} Pr[x]`
(`lem:samplers`(d)). -/
theorem exactEval_drawNoise (t r k x : ℕ) (hx : x ≠ 0) :
    DrawComp.exactEval (drawNoise t r k) x =
      ProbComp.eval (fairNumber k) 0 * (SamplerRequest.field t r).sampler.exact (some x) := by
  rw [drawNoise, exactEval_drawBits_bind, PMF.bind_apply, tsum_eq_single 0]
  · rw [ite_eq_left rfl, exactEval_drawField t r x hx]
  · intro b hb
    rw [ite_eq_right hb]
    simp [DrawComp.exactEval, exactRun, OracleComp.evalWith_pure, PMF.pure_apply, hx]

/-- Mutant: `drawNoise` replacing when the `k` bits are not all `0`. -/
def drawNoiseNe (t r k : ℕ) : DrawComp ℕ := do
  let branch ← drawBits k
  if branch = 0 then pure 0 else drawField t r

/-- **The mutant replacing on `≠ 0` is told apart**: at `k = 2`, `r = 3` (`τ = 1/4`), with exact
draws, `drawNoise` outputs `1` with probability `(1/4)(1/3)`, the mutant with probability
`(3/4)(1/3) = 1/4`. -/
theorem mutant_drawNoiseNe (t : ℕ) :
    DrawComp.exactEval (drawNoise t 3 2) 1 = 4⁻¹ * 3⁻¹ ∧
    DrawComp.exactEval (drawNoiseNe t 3 2) 1 = 4⁻¹ ∧ (4⁻¹ * 3⁻¹ : ℝ≥0∞) ≠ 4⁻¹ := by
  have hf : (SamplerRequest.field t 3).sampler.exact (some 1) = 3⁻¹ := by
    rw [exact_field t 3 (by norm_num)]; norm_num
  have h0 : DrawComp.exactEval (pure 0 : DrawComp ℕ) 1 = 0 := by
    simp [DrawComp.exactEval, exactRun, PMF.pure_apply]
  have hd : DrawComp.exactEval (drawField t 3) 1 = 3⁻¹ := by
    rw [exactEval_drawField t 3 1 one_ne_zero, hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [exactEval_drawNoise t 3 2 1 one_ne_zero, eval_fairNumber, hf]; norm_num
  · rw [drawNoiseNe, exactEval_drawBits_bind, PMF.bind_apply, tsum_eq_sum (s := Finset.range 4)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_fairNumber]
      norm_num [h0, hd]
      rw [show (4 : ℝ≥0∞)⁻¹ * 3⁻¹ + 4⁻¹ * 3⁻¹ + 4⁻¹ * 3⁻¹ = 4⁻¹ * (3 * 3⁻¹) by ring,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    · intro b hb
      rw [eval_fairNumber, ite_eq_right (by simp at hb; omega), zero_mul]
  · intro h
    have h' : (4 : ℝ≥0∞)⁻¹ * 3⁻¹ = 4⁻¹ * 1 := by rw [mul_one]; exact h
    rw [ENNReal.mul_right_inj (by norm_num) (by norm_num), ENNReal.inv_eq_one] at h'
    norm_num at h'

/-- Fixed answers for `drawNoise`: the fair-bits request answers `branch`, the field request `1`. -/
def noiseAnswer (branch : ℕ) : SamplerRequest → Option ℕ
  | .bits _ => some branch
  | .field _ _ => some 1
  | _ => none

/-- **The trigger of `drawNoise` is the all-zero word** (gate 1b external audit, group 2,
finding 9): run with fixed answers, `drawNoise` outputs the field draw `1` when the bits read `0`
and `0` when they read `3` (the all-ones word of two bits); the mutant `drawNoiseNe` does the
opposite. (A mutant replacing on the all-ones word would have the same nonzero marginals as
`drawNoise` at every `k`, so `exactEval_drawNoise` alone does not pin the trigger.) -/
theorem interpret_drawNoise (t : ℕ) :
    OracleComp.interpret (m := Id) (noiseAnswer 0) (drawNoise t 3 2) = 1 ∧
      OracleComp.interpret (m := Id) (noiseAnswer 3) (drawNoise t 3 2) = 0 ∧
      OracleComp.interpret (m := Id) (noiseAnswer 0) (drawNoiseNe t 3 2) = 0 ∧
      OracleComp.interpret (m := Id) (noiseAnswer 3) (drawNoiseNe t 3 2) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### NAND slots draw two decryption polynomials -/

/-- A toy parameter set with one lift coin per decryption polynomial (`𝒫 = {5}`, `ℛ = {2}`, `d_2 = 1`, `t = 1`). -/
def coinπ : TransitionParams :=
  { t := 1, Kstar := 0, T := 0, w := fun _ => 0, P := {5}, R := {2}, d := fun _ => 1,
    W := fun _ => 0 }

/-- Its one coin key: `(P, r, z_{r,j,a}) = (5, 2, z_{2,0,1})`. -/
theorem decCoinKeys_coinπ : decCoinKeys coinπ = [(5, 2, (2, 0, 1))] := by
  simp [decCoinKeys, pList, rList, coinπ, varTriplesOf]

/-- The capped field sampler for `r = 2` at `t = 1` can return `0` and `1`. -/
theorem mem_support_field_run (a : ℕ) (ha : a < 2) :
    some a ∈ (ProbComp.eval (SamplerRequest.field 1 2).sampler.run).support := by
  have hp : a ∈ (ProbComp.eval (fairNumber (Nat.clog 2 2))).support := by
    rw [PMF.mem_support_iff, eval_fairNumber, ite_eq_left (by norm_num; omega)]
    simp
  rw [ProbComp.support_eval] at hp ⊢
  unfold CappedSampler.run
  simp only [SamplerRequest.sampler, show (1 : ℕ) ^ 2 = 0 + 1 from rfl, OracleComp.retry_succ,
    OracleComp.mem_supportWith_bind_iff]
  refine ⟨a, hp, ?_⟩
  simp [ha]

/-- The coins of one decryption polynomial at `coinπ` can be the coin `0` or the coin `1`. -/
theorem mem_support_drawDecCoins (a : ℕ) (ha : a < 2) :
    decCoinsOf coinπ [a] ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawDecCoins coinπ) := by
  unfold drawDecCoins
  rw [decCoinKeys_coinπ]
  simp only [List.mapM_cons, List.mapM_nil, OracleComp.mem_supportWith_bind_iff, drawField,
    OracleComp.supportWith_query]
  refine ⟨[a], ⟨a, ⟨some a, mem_support_field_run a ha, by simp⟩, [], by simp, by simp⟩, by simp⟩

/-- The coins `0` and `1` give different coins of the decryption polynomial. -/
theorem decCoinsOf_coinπ_ne : decCoinsOf coinπ [0] ≠ decCoinsOf coinπ [1] := by
  intro h
  have := congrArg (fun c : DecCoins coinπ => (c ⟨5, by decide⟩ ⟨2, by decide⟩
    ⟨(2, 0, 1), by decide⟩ : ℕ)) h
  simp [decCoinsOf, decCoinKeys_coinπ] at this

/-- **A NAND slot draws two decryption polynomials' coins**: at `coinπ` its coin bundle can have
different coins for the two operands (`0` and `1`). A NAND slot drawing one polynomial's coins
(`drawSlotCoinsOne`) cannot. -/
theorem nandCoins_two :
    ![decCoinsOf coinπ [0], decCoinsOf coinπ [1]] ∈
      (ProbComp.eval (DrawComp.run (drawSlotCoins coinπ (.nand 0 0)))).support := by
  rw [support_run]
  simp only [drawSlotCoins, OracleComp.mem_supportWith_bind_iff]
  exact ⟨_, mem_support_drawDecCoins 0 (by norm_num), _, mem_support_drawDecCoins 1 (by norm_num),
    by simp⟩

/-- **All four pairs of coins are reachable** for the two operands of a NAND slot at `coinπ`: the
second polynomial's coins are not a function of the first's (unequal coins alone, as in
`nandCoins_two`, would also be produced by a slot drawing the second coin as the complement of the
first; such a slot cannot reach `(0, 0)`). The probabilities, `1/4` each, are not computed. -/
theorem nandCoins_all (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    ![decCoinsOf coinπ [a], decCoinsOf coinπ [b]] ∈
      (ProbComp.eval (DrawComp.run (drawSlotCoins coinπ (.nand 0 0)))).support := by
  rw [support_run]
  simp only [drawSlotCoins, OracleComp.mem_supportWith_bind_iff]
  exact ⟨_, mem_support_drawDecCoins a ha, _, mem_support_drawDecCoins b hb, by simp⟩

/-- Mutant: a NAND slot that draws the coins of one decryption polynomial and uses them for both operands. -/
noncomputable def drawSlotCoinsOne (π : TransitionParams) : LevelGate → DrawComp (SlotCoins π)
  | .nand _ _ => do
    let c₀ ← drawDecCoins π
    pure ![c₀, c₀]
  | g => drawSlotCoins π g

/-- **The one-polynomial mutant is told apart**: every coin bundle it can return has equal coins for
the two operands, unlike `nandCoins_two`. -/
theorem mutant_drawSlotCoinsOne (c : SlotCoins coinπ)
    (hc : c ∈ (ProbComp.eval (DrawComp.run (drawSlotCoinsOne coinπ (.nand 0 0)))).support) :
    c 0 = c 1 := by
  rw [support_run] at hc
  simp only [drawSlotCoinsOne, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
  obtain ⟨c₀, -, rfl⟩ := hc
  rfl

/-! ### The exact clauses of `lem_samplers` at small instances -/

/-- One draw of a capped sampler as `some` of the draw when it succeeds: `some a` has the probability
that the draw is `a`, if `a` succeeds, and `0` otherwise. A tool for the checks below. -/
theorem eval_attemptOption_some {β : Type} (s : CappedSampler β) (a : β) :
    ProbComp.eval s.attemptOption (some a) =
      (letI := s.decGood; if s.good a then ProbComp.eval s.attempt a else 0) := by
  let _ := s.decGood
  unfold CappedSampler.attemptOption
  rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single a]
  · by_cases h : s.good a <;> simp [h]
  · intro b hb
    by_cases h : s.good b
    · simp [h, Ne.symm hb]
    · simp [h]

/-- The mass of the successful outcomes of one draw is the success probability. A tool. -/
theorem mass_attemptOption {β : Type} (s : CappedSampler β) :
    (ProbComp.eval s.attemptOption).toOuterMeasure {o : Option β | o.isSome = true} =
      s.successProb := by
  let _ := s.decGood
  unfold CappedSampler.attemptOption CappedSampler.successProb
  rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  congr 1
  ext b
  by_cases h : s.good b <;> simp [h]

/-- A successful draw of positive probability is a supported successful outcome. A tool. -/
theorem exists_some_mem_support {β : Type} (s : CappedSampler β) (b₀ : β) (hb₀ : s.good b₀)
    (hb₀' : ProbComp.eval s.attempt b₀ ≠ 0) :
    ∃ o ∈ ({o : Option β | o.isSome = true} : Set (Option β)),
      o ∈ (ProbComp.eval s.attemptOption).support := by
  refine ⟨some b₀, rfl, ?_⟩
  rw [PMF.mem_support_iff, eval_attemptOption_some]
  let _ := s.decGood
  simpa [hb₀] using hb₀'

/-- **The exact sampler of a uniform draw**: if one draw is uniform on a finite set `A` (each element
with probability `w`), and `G` is the set of successful elements of `A` (nonempty), the exact sampler
is uniform on `G`, as `some`, and never fails. A tool for the checks below; the clauses of
`lem_samplers` for the exact samplers are instances of it. -/
theorem exact_of_uniform {β : Type} [DecidableEq β] (s : CappedSampler β) (A G : Finset β)
    (w : ℝ≥0∞) (hw0 : w ≠ 0) (hwt : w ≠ ⊤)
    (hatt : ∀ x, ProbComp.eval s.attempt x = if x ∈ A then w else 0)
    (hG : ∀ x, x ∈ G ↔ x ∈ A ∧ s.good x) (hne : G.Nonempty) :
    s.exact none = 0 ∧ ∀ a, s.exact (some a) = if a ∈ G then (G.card : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀A := (hG b₀).1 hb₀
  have hgood := exists_some_mem_support s b₀ hb₀A.2 (by rw [hatt, ite_eq_left hb₀A.1]; exact hw0)
  have hmass : s.successProb = G.card * w := by
    unfold CappedSampler.successProb
    rw [PMF.toOuterMeasure_apply_eq_of_inter_support_eq (t := G), PMF.toOuterMeasure_apply_finset,
      Finset.sum_congr rfl fun x hx => by rw [hatt, ite_eq_left ((hG x).1 hx).1],
      Finset.sum_const, nsmul_eq_mul]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, PMF.mem_support_iff, hatt, Finset.mem_coe, hG]
    by_cases hx : x ∈ A
    · simp [hx, hw0]
    · simp [hx]
  refine ⟨?_, fun a => ?_⟩
  · unfold CappedSampler.exact
    rw [OracleComp.totalConditionedSome_of_exists _ hgood, OracleComp.conditionedSome,
      PMF.filter_apply, Set.indicator_of_notMem (by simp), zero_mul]
  · unfold CappedSampler.exact
    rw [OracleComp.totalConditionedSome_of_exists _ hgood, OracleComp.conditionedSome,
      PMF.filter_apply, ← PMF.toOuterMeasure_apply, mass_attemptOption,
      Set.indicator_of_mem (show some a ∈ {o : Option β | o.isSome = true} from rfl),
      eval_attemptOption_some, hmass]
    let _ := s.decGood
    by_cases ha : a ∈ G
    · have := (hG a).1 ha
      rw [ite_eq_left this.2, hatt, ite_eq_left this.1, ite_eq_left ha,
        ENNReal.mul_inv (Or.inr hwt) (Or.inl (by simp)), mul_comm, mul_assoc,
        ENNReal.inv_mul_cancel hw0 hwt, mul_one]
    · rw [ite_eq_right ha]
      by_cases hg : s.good a
      · rw [ite_eq_left hg, hatt, ite_eq_right (fun hA => ha ((hG a).2 ⟨hA, hg⟩)), zero_mul]
      · rw [ite_eq_right hg, zero_mul]

/-- The exact prime sampler at length `t` when exactly one value `a` of `[2^(t-1), 2^t)` passes its
test: the point mass at `some a`. A tool. -/
theorem exact_prime_single (t v : ℕ) (ht : 1 ≤ t) (avoid : Option ℕ) (a : ℕ)
    (hG : ∀ x, x ∈ ({a} : Finset ℕ) ↔
      x ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ (x.Prime ∧ some x ≠ avoid)) :
    (SamplerRequest.prime t v avoid).sampler.exact = PMF.pure (some a) := by
  obtain ⟨hn, hs⟩ := exact_of_uniform (SamplerRequest.prime t v avoid).sampler
    (Finset.Ico (2 ^ (t - 1)) (2 ^ t)) {a} ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ (by simp) (by simp)
    (fun x => by
      show ProbComp.eval (primeAttempt t) x = _
      rw [eval_primeAttempt t ht]; simp only [Finset.mem_Ico]) hG ⟨a, by simp⟩
  ext o
  cases o with
  | none => simp [hn]
  | some b =>
    rw [hs, PMF.pure_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h]

/-- **The modulus with exact draws when the interval has exactly two primes** `a ≠ b`: `(a, b)` and
`(b, a)`, each with probability `1/2`, and nothing else (the first draw is uniform on `{a, b}`, the
second, which rejects the first prime, is the other one). A tool for the checks below. -/
theorem exactEval_drawModulus_of_two (t v a b : ℕ) (ht : 1 ≤ t) (hab : a ≠ b)
    (h0 : ∀ x, x ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t) ∧ x.Prime ↔ x = a ∨ x = b)
    (x : Option (ℕ × ℕ)) :
    DrawComp.exactEval (drawModulus t v) x =
      (if x = some (a, b) then 2⁻¹ else 0) + (if x = some (b, a) then 2⁻¹ else 0) := by
  obtain ⟨hn, hs⟩ := exact_of_uniform (SamplerRequest.prime t v none).sampler
    (Finset.Ico (2 ^ (t - 1)) (2 ^ t)) {a, b} ((2 : ℝ≥0∞) ^ (t - 1))⁻¹ (by simp) (by simp)
    (fun x => by
      show ProbComp.eval (primeAttempt t) x = _
      rw [eval_primeAttempt t ht]; simp only [Finset.mem_Ico])
    (fun x => by
      show x ∈ _ ↔ x ∈ _ ∧ (x.Prime ∧ some x ≠ none)
      have := h0 x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto) ⟨a, by simp⟩
  have hsingle : ∀ p q, p ≠ q → (p = a ∧ q = b ∨ p = b ∧ q = a) →
      (SamplerRequest.prime t v (some p)).sampler.exact = PMF.pure (some q) := by
    intro p q hpq hpq'
    refine exact_prime_single t v ht (some p) q fun y => ?_
    simp only [Finset.mem_singleton, ne_eq, Option.some.injEq]
    rw [← and_assoc, h0 y]
    rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> intro h <;> omega
  have hpa := hsingle a b hab (Or.inl ⟨rfl, rfl⟩)
  have hpb := hsingle b a (Ne.symm hab) (Or.inr ⟨rfl, rfl⟩)
  unfold DrawComp.exactEval exactRun drawModulus drawPrime
  rw [OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.bind_apply,
    tsum_eq_sum (s := {some a, some b}), Finset.sum_pair (by simpa using hab)]
  · simp only [OracleComp.evalWith_bind, OracleComp.evalWith_query, hpa, hpb, PMF.pure_bind,
      OracleComp.evalWith_pure, hs, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      ite_true, Finset.card_pair hab, PMF.pure_apply]
    norm_num
  · intro o ho
    cases o with
    | none => simp [hn]
    | some c =>
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Option.some.injEq] at ho
      simp [ho.1, ho.2]

/-- The primes of `[4, 8)` are `5` and `7`. -/
theorem primes_three (x : ℕ) :
    x ∈ Finset.Ico (2 ^ (3 - 1)) (2 ^ 3) ∧ x.Prime ↔ x = 5 ∨ x = 7 := by
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    norm_num at h1 h2
    interval_cases x <;> first | decide | (exfalso; revert hp; norm_num)
  · rintro (rfl | rfl) <;> norm_num

/-- The primes of `[2, 4)` are `2` and `3`. -/
theorem primes_two (x : ℕ) :
    x ∈ Finset.Ico (2 ^ (2 - 1)) (2 ^ 2) ∧ x.Prime ↔ x = 2 ∨ x = 3 := by
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    norm_num at h1 h2
    interval_cases x <;> decide
  · rintro (rfl | rfl) <;> norm_num

/-- The description `(7, 5)` (`defaultDesc` is `(5, 7)`). -/
def desc75 : Cslib.Crypto.BalancedModulus.Desc :=
  ⟨(7, 5), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- At `t = 3` the DCR pairs are `(5, 7)` and `(7, 5)`. -/
theorem dcrPairs_three : dcrPairs 3 = {defaultDesc, desc75} := by decide +kernel

/-- **The exact modulus clause of `lem_samplers` at `t = 3`** (gate 1b, round 2, group 2,
finding 2(ii)): with exact draws, `drawModulus 3 v` has exactly the law `dcrModulusLaw 3` of
`asm:dcr` (as `some`), both uniform on `{(5, 7), (7, 5)}`, for every cap `v`. It would catch a
`drawModulus` whose second draw does not reject the first prime (`mutant_drawModulusNoAvoid_exact`),
a prime draw without the offset `2^(t-1)` (its exact law is on `{2, 3}`), and an `exact` that is not
conditioned on success (it would give `none` positive mass). -/
theorem exactEval_drawModulus_three (v : ℕ) :
    DrawComp.exactEval (drawModulus 3 v) = (dcrModulusLaw 3).map fun d => some d.val := by
  have hne : defaultDesc ≠ desc75 := by decide
  ext x
  rw [exactEval_drawModulus_of_two 3 v 5 7 (by norm_num) (by norm_num) primes_three]
  unfold dcrModulusLaw
  rw [dcrPairs_three, dite_eq_left (Finset.insert_nonempty _ _), PMF.map_apply,
    tsum_eq_sum (s := {defaultDesc, desc75}), Finset.sum_pair hne]
  · simp only [Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, ite_true, Finset.card_pair hne,
      show (defaultDesc : ℕ × ℕ) = (5, 7) from rfl, show (desc75 : ℕ × ℕ) = (7, 5) from rfl]
    norm_num
  · intro d hd
    simp [hd]

/-- **Negative control: the exact modulus clause needs `t ≥ 3`** (its hypothesis is `64 ≤ t`). At
`t = 2` the interval `[2, 4)` has the primes `2, 3`, so the exact draw gives `(2, 3)` with probability
`1/2`; but `dcrPairs 2 = ∅` (`BalancedModulus.Valid` asks `2 < p`), so `dcrModulusLaw 2` is the fixed
point `(5, 7)` and gives `(2, 3)` probability `0`. A statement of the clause without its hypothesis on
`t` would be false. -/
theorem exactEval_drawModulus_two_control (v : ℕ) :
    DrawComp.exactEval (drawModulus 2 v) (some (2, 3)) = 2⁻¹ ∧
      ((dcrModulusLaw 2).map fun d => some d.val) (some (2, 3)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [exactEval_drawModulus_of_two 2 v 2 3 (by norm_num) (by norm_num) primes_two]
    simp
  · have h : dcrPairs 2 = ∅ := by decide +kernel
    unfold dcrModulusLaw
    rw [h, dite_eq_right (by simp), PMF.pure_map, PMF.pure_apply]
    simp [show (defaultDesc : ℕ × ℕ) = (5, 7) from rfl]

/-- **Negative control: the mutant without `avoid` fails the exact modulus clause** at `t = 3`: with
exact draws `drawModulusNoAvoid 3 v` returns `(5, 5)` with probability `1/4`, which `drawModulus`
(and `dcrModulusLaw 3`) never does. -/
theorem mutant_drawModulusNoAvoid_exact (v : ℕ) :
    DrawComp.exactEval (drawModulusNoAvoid 3 v) (some (5, 5)) = 4⁻¹ ∧
      DrawComp.exactEval (drawModulus 3 v) (some (5, 5)) = 0 := by
  obtain ⟨hn, hs⟩ := exact_of_uniform (SamplerRequest.prime 3 v none).sampler
    (Finset.Ico (2 ^ (3 - 1)) (2 ^ 3)) {5, 7} ((2 : ℝ≥0∞) ^ (3 - 1))⁻¹ (by simp) (by simp)
    (fun x => by
      show ProbComp.eval (primeAttempt 3) x = _
      rw [eval_primeAttempt 3 (by norm_num)]; simp only [Finset.mem_Ico])
    (fun x => by
      show x ∈ _ ↔ x ∈ _ ∧ (x.Prime ∧ some x ≠ none)
      have := primes_three x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto) ⟨5, by simp⟩
  have hsum : ∀ f : Option ℕ → ℝ≥0∞,
      ∑' o, (SamplerRequest.prime 3 v none).sampler.exact o * f o =
        2⁻¹ * f (some 5) + 2⁻¹ * f (some 7) := by
    intro f
    rw [tsum_eq_sum (s := {some 5, some 7}), Finset.sum_pair (by simp), hs, hs]
    · simp [Finset.card_pair (show (5 : ℕ) ≠ 7 by decide)]
    · intro o ho
      cases o with
      | none => simp [hn]
      | some c =>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Option.some.injEq] at ho
        simp [hs, ho.1, ho.2]
  refine ⟨?_, ?_⟩
  · unfold DrawComp.exactEval exactRun drawModulusNoAvoid drawPrime
    simp only [OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.bind_apply, hsum,
      OracleComp.evalWith_pure, PMF.pure_apply]
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq]
    norm_num
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  · rw [exactEval_drawModulus_of_two 3 v 5 7 (by norm_num) (by norm_num) primes_three]
    simp

/-- `35 = 5 · 7` is a modulus for `t = 3`. -/
theorem isModulus_three_35 : IsModulus 3 35 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- `5` is not a modulus for `t = 1` (no prime lies in `[1, 2)`). -/
theorem not_isModulus_one_5 : ¬ IsModulus 1 5 := by
  rintro ⟨p, q, hp, -, -, h1, h2, -, -, -⟩
  have : p = 1 := by norm_num at h1 h2; omega
  exact Nat.not_prime_one (this ▸ hp)

/-- **The exact unit clause of `lem_samplers` at `t = 3`, `N = 35`** (gate 1b, round 2, group 2,
finding 2(ii); `IsModulus 3 35` is `isModulus_three_35`): the exact unit sampler never fails and is
uniform on the `φ(35²) = 840` integers below `35²` coprime to `35` (so `some 1` has probability
`1/840`); the `2^{12}` draws of `4t = 12` bits reach all of them. It would catch a unit draw of `2t`
bits (which reaches only the `43` units below `2^6 = 64`), the test `c < N` in place of `c < N²`
(`mutant_unitSamplerBelowN_exact`: `1/24`), and an `exact` that is not conditioned on success. -/
theorem exact_unit_three_35 :
    (SamplerRequest.unit 3 35).sampler.exact none = 0 ∧
    ∀ c : ℕ, (SamplerRequest.unit 3 35).sampler.exact (some c) =
      if c < 35 ^ 2 ∧ Nat.Coprime c 35 then ((35 ^ 2).totient : ℝ≥0∞)⁻¹ else 0 := by
  have hiff : ∀ x, x ∈ (Finset.range 1225).filter (fun c => Nat.Coprime c 35) ↔
      x < 35 ^ 2 ∧ Nat.Coprime x 35 := fun x => by
    rw [Finset.mem_filter, Finset.mem_range, show (35 : ℕ) ^ 2 = 1225 from rfl]
  obtain ⟨hn, hs⟩ := exact_of_uniform (SamplerRequest.unit 3 35).sampler (Finset.range (2 ^ 12))
    ((Finset.range 1225).filter fun c => Nat.Coprime c 35) ((2 : ℝ≥0∞) ^ 12)⁻¹ (by simp) (by simp)
    (fun x => by
      show ProbComp.eval (fairNumber (4 * 3)) x = _
      rw [eval_fairNumber]; simp only [Finset.mem_range])
    (fun x => by
      show _ ↔ _ ∧ (x < 35 ^ 2 ∧ Nat.Coprime x 35)
      rw [hiff, Finset.mem_range]
      constructor
      · intro h; exact ⟨by norm_num at h ⊢; omega, h⟩
      · exact fun h => h.2) ⟨1, (hiff 1).2 ⟨by norm_num, by decide⟩⟩
  have hcard : ((Finset.range 1225).filter fun c => Nat.Coprime c 35).card = (35 ^ 2).totient := by
    decide +kernel
  refine ⟨hn, fun c => ?_⟩
  rw [hs, hcard]
  by_cases h : c < 35 ^ 2 ∧ Nat.Coprime c 35
  · rw [ite_eq_left ((hiff c).2 h), ite_eq_left h]
  · rw [ite_eq_right (mt (hiff c).1 h), ite_eq_right h]

/-- **Negative control: the exact unit clause needs `IsModulus`** (`not_isModulus_one_5`). At `t = 1`,
`N = 5` the `4` fair bits reach only `[0, 16)`, where `12` integers are coprime to `5`: the exact unit
sampler gives `some 1` probability `1/12`, while the clause's uniform law gives `1/φ(25) = 1/20`. A
statement of the clause without `IsModulus t N` (which gives `N² < 2^{4t}`) would be false. -/
theorem exact_unit_one_5_control :
    (SamplerRequest.unit 1 5).sampler.exact (some 1) = 12⁻¹ ∧
      ((5 ^ 2).totient : ℝ≥0∞)⁻¹ = 20⁻¹ ∧ (12⁻¹ : ℝ≥0∞) ≠ 20⁻¹ := by
  obtain ⟨-, hs⟩ := exact_of_uniform (SamplerRequest.unit 1 5).sampler (Finset.range (2 ^ 4))
    ((Finset.range 16).filter fun c => c < 25 ∧ Nat.Coprime c 5) ((2 : ℝ≥0∞) ^ 4)⁻¹ (by simp)
    (by simp)
    (fun x => by
      show ProbComp.eval (fairNumber (4 * 1)) x = _
      rw [eval_fairNumber]; simp only [Finset.mem_range])
    (fun x => by
      show _ ↔ _ ∧ (x < 5 ^ 2 ∧ Nat.Coprime x 5)
      simp only [Finset.mem_filter, Finset.mem_range]
      norm_num) ⟨1, by decide⟩
  have hcard : ((Finset.range 16).filter fun c => c < 25 ∧ Nat.Coprime c 5).card = 12 := by
    decide +kernel
  have ht : (5 ^ 2).totient = 20 := by decide +kernel
  refine ⟨?_, by rw [ht]; norm_num, ?_⟩
  · rw [hs, hcard, ite_eq_left (by decide)]; norm_num
  · intro h
    have := congrArg (·⁻¹) h
    simp only [inv_inv] at this
    norm_num at this

/-- Mutant: the unit sampler with the test `c < N ∧ c` coprime to `N` (`unitGoodBelowN`). -/
noncomputable def unitSamplerBelowN (t N : ℕ) : CappedSampler ℕ :=
  { (SamplerRequest.unit t N).sampler with
    good := unitGoodBelowN N
    decGood := Classical.decPred _ }

/-- **The mutant test `c < N` fails the exact unit clause** at `t = 3`, `N = 35`: its exact sampler
is uniform on the `φ(35) = 24` units below `35` (`some 1` with probability `1/24`), not on the
`φ(35²) = 840` units below `35²` (`1/840`, `exact_unit_three_35`). -/
theorem mutant_unitSamplerBelowN_exact :
    (unitSamplerBelowN 3 35).exact (some 1) = 24⁻¹ ∧ ((35 ^ 2).totient : ℝ≥0∞)⁻¹ = 840⁻¹ := by
  obtain ⟨-, hs⟩ := exact_of_uniform (unitSamplerBelowN 3 35) (Finset.range (2 ^ 12))
    ((Finset.range 35).filter fun c => Nat.Coprime c 35) ((2 : ℝ≥0∞) ^ 12)⁻¹ (by simp) (by simp)
    (fun x => by
      show ProbComp.eval (fairNumber (4 * 3)) x = _
      rw [eval_fairNumber]; simp only [Finset.mem_range])
    (fun x => by
      show _ ↔ _ ∧ (x < 35 ∧ Nat.Coprime x 35)
      simp only [Finset.mem_filter, Finset.mem_range]
      omega) ⟨1, by decide⟩
  have hcard : ((Finset.range 35).filter fun c => Nat.Coprime c 35).card = 24 := by decide +kernel
  have ht : (35 ^ 2).totient = 840 := by decide +kernel
  refine ⟨?_, by rw [ht]; norm_num⟩
  rw [hs, hcard, ite_eq_left (by decide)]; norm_num

end LevelledHE.Sanity.Samplers

end
