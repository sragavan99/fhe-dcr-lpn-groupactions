module

public import LevelledHE.Defs.Hybrids
public import LevelledHE.Sanity.Prefix
public import LevelledHE.Sanity.Assumptions
public import LevelledHE.Sanity.Params
public import LevelledHE.Statements.lem_prefix
public import LevelledHE.Statements.lem_mask_hybrid
public import LevelledHE.Statements.lem_paillier_hybrid
public import LevelledHE.Statements.thm_levelled_secure
public import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealizePPT

/-!
# Sanity checks for `Defs/Hybrids.lean`

Each definition of `Defs/Hybrids.lean` is checked on a small instance, with a negative control
that a plausible wrong variant fails:

- `cappedMask`: no cap when `w ≥ d` (the law `𝒟_τ^d`); the cap `w = 0` gives the point mass
  at `0`; replacing words of weight `≥ w` (instead of `> w`) changes the law at `r = 3`, `τ = 1`,
  `d = w = 1` (mass `1` at `0` instead of `1/3`).
- `vecOfList`: entries modulo `r`; padding with `0`.
- `maskRealWord`, `maskRandomWord`, `encMaskInput`: with `τ = 0` the real label is `𝐱` itself; a
  label different from `𝐱` is in the support of the uniform law but not of the real law.
- `paillierRealWord`, `paillierRandomWord`, `encPaillierInput`: with `μ = 0` the real challenge is
  the residue `[ρ^N]_{N²}` of `asm:dcr` (`dcrReal`) and the uniform challenge its uniform unit
  (`dcrRandom`); the uniform law does not depend on `μ`; the variant that encrypts without the
  `N`-th power, `(1+N)^μ ρ`, makes the real law the uniform one at `μ = 0`, so the hybrid step would
  be vacuous.
- A non-zero plaintext (gate 1b pre-pass, group 4, G4-4): at `t = 3` (every modulus is `35`), with
  the simulator's output `([], μ)` and `[μ]_{35} = 1` (`μ = 1` or `36`), the word with challenge
  `36 = (1 + 35)^{[μ]_N}` is in the support of the real law; the variant that drops the plaintext
  (`dropRealWord`, which passes the `μ = 0` check) does not have it, as `36` is not a `35`-th power
  modulo `35²` (`36^24 = 841 ≠ 1 = ρ^{φ(35²)}`).
- A capped mask (G4-4): at `r = 3`, `k = d = 1`, `τ = 1` and the cap `w = 0`, the real label is `𝐱`,
  while the uncapped variant (`uncappedMaskRealWord`) also gives the label `1` for `A = (1)`.
- Nonzero `A f` and nonempty auxiliary data (gate 1b external audit, group 4, finding 8 and
  instantiation 3): at `r = 3`, `k = d = w = 1`, `τ = 1/16` (an interior rate, under the cap) and the
  simulator's output `([true], [1])`, the word `([true], A = (1), 2)` has positive mass in the real
  law (`A f = 1` for `f = 1`) and in the uniform law, but not in the variant that always outputs `𝐱`
  as the label, and the real law never drops the auxiliary bit. (The masses, `1/144` and `1/9`,
  are not computed.)
- Correlated auxiliary data in the Paillier hybrid (instantiation 4): at `t = 3`, with a simulator
  that outputs `([b], 36 b)` for a fair bit `b`, the real law has the word `(35, [true], 36)` and not
  `(35, [false], 36)` (a ciphertext of `0` is a `35`-th power, `36` is not), while the uniform law
  has the latter; a variant that drops the auxiliary bits has neither. (The masses `1/48` and
  `1/1680` are not computed.)
- Encoded words written out independently of the encoders: `(35, [true], 36)` is the `22` bits
  `delimit (35 in binary) ++ delimit [1] ++ (36 in binary)`; the mask word `([true], (1), (2))` has
  `33` bits.

The last sections check that the hypothesis `r_λ ∈ ℛ` of `lem:prefix` and `lem:mask-hybrid`
(at every `λ`, or, since `ab9760e4`, at every `λ` where the setup tests pass) is satisfiable
(`3 ∈ ℛ` at every `λ` and every template), and that the hypotheses `0 < δ < 1`, `0 < ε_D`,
`0 < ε_L` of `thm:levelled-secure` follow from `IsTemplate`.

The changes at `ab9760e4`:
- `lem:mask-hybrid`, "defined as `0` at every `λ` at which a setup test fails": between the guarded
  first law (real where the guard holds, uniform where it fails) and the uniform law, every test's
  advantage is its advantage between the unguarded laws where the guard holds and `0` where it fails
  (`advantage_guardedMaskWords`); the guard fails at `λ = 0` for the exhibit template
  `(9/2, 4, 3/5)` (`not_setupTests_exhibit_zero`), and the unguarded laws differ
  (`mask_support_separates`), so the guard changes what is asked there.
- `lem:mask-hybrid` bounds the strict raw tail `Pr[wt(f) > w_r]` by `(e/4)^{(1−1/r)d_rτ_r}`,
  with `w_r = ⌈2d_rτ_r(1−1/r)⌉` from `def:params`. At `τ = 0` the strict event at cap `0` has
  probability `0` and the event `wt(f) ≥ 0` has probability `1` (`weightCap_zero_rate`).
  With `w ≥ d` the tail is empty (`weightCap_of_le`). At `r = 3`, `τ = 1`, `d = 2` and cap `0`,
  the tail probability `8/9` exceeds `(e/4)^{4/3}` (`weightCap_needs_w`). The swapped base
  `4/e` would give a bound at least `1` for every nonnegative exponent (`weightCap_base`).
- `lem:paillier-hybrid`, "for each `λ` at which the parameter `t` is at least `3`": `θ > 0` follows
  from the lemma's hypotheses (`theta_pos`), and then `t ≥ 3` for all large `λ`
  (`eventually_three_le_t`), so the Lean's conclusion "for all `λ ≥ λ₀`" never reads the laws at
  `t < 3`. The specification pins the two view laws and the DCR bound
  (`lem_paillier_hybrid_iff_spec`).

The checks of the guard and the weight cap above spell them out locally; the actual proposition
`Statements.lem_mask_hybrid` is compared, by `Iff.rfl`, with a specification written out here
(`lem_mask_hybrid_iff_spec`; gate 1 delta external audit, group 2, F1): the first law is a shared
definition whose two branches are exercised (`maskFirstLaw_of_pass`, `maskFirstLaw_of_fail`,
`maskFirstLaw_exhibit_zero`), and the strict raw tail bound and the negligibility of the bound
extended by `0` are projected from `h : Statements.lem_mask_hybrid` (`lem_mask_hybrid_tail`,
`lem_mask_hybrid_negligible`). An inverted guard, a dropped negligibility clause, a non-strict tail
or a tail of the capped mask in the statement alone break this file. The tail of the capped mask is
`0` (`cappedMask_tail_zero`), and it differs from the raw tail (`maskTail_raw_ne_capped`).

The specification of `thm:levelled-secure` spells out the public word encoding `(pk, evk)`,
the polynomial depth family, and the unrestricted Boolean challenge pair
(`thm_levelled_secure_iff_spec`). Selecting `(false, true)` and returning the first ciphertext bit
breaks this security predicate for encryption that returns `[b]` (`bitINDCPA_rejects_plaintext`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Hybrids

open Cslib Cslib.Crypto Cslib.Probability LevelledHE LevelledHE.Sanity.Prefix
open scoped Matrix

/-! ### `cappedMask` -/

section CappedMask

variable {r : ℕ} [NeZero r]

/-- With `w ≥ d` no word is capped: the law is `𝒟_τ^d`. -/
theorem cappedMask_of_le {τ : ℝ} {d w : ℕ} (h : d ≤ w) :
    cappedMask r τ d w = replacementNoiseVec r τ d := by
  rw [cappedMask]
  conv_rhs => rw [← PMF.map_id (replacementNoiseVec r τ d)]
  congr 1
  funext f
  have : hammingNorm f ≤ w := (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin d)).trans h
  simp [this]

/-- With the cap `w = 0` every word becomes `0`. -/
theorem cappedMask_cap_zero (τ : ℝ) (d : ℕ) : cappedMask r τ d 0 = PMF.pure 0 := by
  rw [cappedMask]
  have : (fun f : Fin d → ZMod r => if hammingNorm f ≤ 0 then f else 0) = Function.const _ 0 := by
    funext f
    by_cases hf : hammingNorm f ≤ 0
    · simp only [hf, ↓reduceIte]
      exact hammingNorm_eq_zero.mp (Nat.le_zero.mp hf)
    · simp only [hf, ↓reduceIte]
      rfl
  rw [this, PMF.map_const]

end CappedMask

/-- A plausible wrong cap: replace words of weight at least `w` (instead of more than `w`). -/
noncomputable def cappedMaskGe (r : ℕ) [NeZero r] (τ : ℝ) (d w : ℕ) : PMF (Fin d → ZMod r) :=
  (replacementNoiseVec r τ d).map fun f => if hammingNorm f < w then f else 0

/-- Negative control: at `r = 3`, `τ = 1`, `d = w = 1`, `cappedMask` gives the zero word mass `1/3`
(no word is capped), the variant mass `1` (every non-zero word is capped). -/
theorem cappedMask_ne_ge :
    (cappedMask 3 1 1 1 0).toReal = 1 / 3 ∧ (cappedMaskGe 3 1 1 1 0).toReal = 1 := by
  constructor
  · rw [cappedMask_of_le le_rfl, replacementNoiseVec, PMF.pi_apply, Fin.prod_univ_one]
    rw [show (0 : Fin 1 → ZMod 3) 0 = 0 from rfl,
      replacementNoise_apply_zero 3 (by norm_num) le_rfl]
    norm_num
  · have : (fun f : Fin 1 → ZMod 3 => if hammingNorm f < 1 then f else 0) =
        Function.const _ 0 := by
      funext f
      by_cases hf : hammingNorm f < 1
      · simp only [hf, ↓reduceIte]
        exact hammingNorm_lt_one.mp hf
      · simp only [hf, ↓reduceIte]
        rfl
    rw [cappedMaskGe, this, PMF.map_const, PMF.pure_apply]
    simp

/-! ### `vecOfList` -/

/-- Entries are read modulo `r`: `[4, 5]` is `(1, 2)` in `𝔽_3^2`. -/
example : vecOfList 3 2 [4, 5] = ![1, 2] := by decide

/-- The list is padded with `0`. -/
example : vecOfList 3 3 [1] = ![1, 0, 0] := by decide

/-- Negative control: the entries are not read from the end of the list. -/
example : vecOfList 3 2 [1, 2] ≠ ![2, 1] := by decide

/-! ### `maskRealWord`, `maskRandomWord` -/

section Mask

variable {r : ℕ} [NeZero r]

/-- With `τ = 0` the mask is `0`, and the real label is `𝐱` itself. -/
theorem maskRealWord_zero_rate (k d w : ℕ) (sim : PMF (List Bool × List ℕ)) :
    maskRealWord r k d 0 w sim =
      sim.bind fun out => (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).map fun A =>
        encMaskInput r k d (out.1, A, vecOfList r k out.2) := by
  have hmask : cappedMask r 0 d w = PMF.pure 0 := by
    rw [cappedMask, replacementNoiseVec_zero 0 rfl, PMF.pure_map]
    simp
  rw [maskRealWord, hmask]
  congr 1
  funext out
  simp only [PMF.pure_map, Matrix.mulVec_zero, zero_add]
  rfl

/-- Negative control: at `r = 3`, `k = d = 1`, with the simulator's output `([], [])` (so `𝐱 = 0`),
the word with label `1` is in the support of the uniform law and not of the real law at `τ = 0`. -/
theorem mask_support_separates :
    encMaskInput 3 1 1 ([], 0, ![1]) ∈
        (maskRandomWord 3 1 1 (PMF.pure ([], []))).support ∧
      encMaskInput 3 1 1 ([], 0, ![1]) ∉
        (maskRealWord 3 1 1 0 1 (PMF.pure ([], []))).support := by
  constructor
  · rw [maskRandomWord, PMF.pure_bind, PMF.mem_support_bind_iff]
    refine ⟨0, by simp, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨![1], by simp, rfl⟩
  · rw [maskRealWord_zero_rate, PMF.pure_bind, PMF.mem_support_map_iff]
    rintro ⟨A, -, hA⟩
    have h := congrArg (fun p => p.2.2) ((encMaskInput 3 1 1).injective hA)
    have h0 := congrFun h 0
    simp [vecOfList] at h0

end Mask

/-! ### `paillierRealWord`, `paillierRandomWord` -/

/-- With the simulator's output `([], 0)`, the real challenge is `[ρ^N]_{N²}`, the residue of the
real input of `asm:dcr` (`dcrReal`). -/
theorem paillierRealWord_zero (t : ℕ) :
    paillierRealWord t (fun _ => PMF.pure ([], 0)) =
      (dcrModulusLaw t).bind fun D =>
        (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun ρ : (ZMod (D.modulus ^ 2))ˣ =>
          encPaillierInput (D.modulus, [], ZMod.val ((ρ ^ D.modulus : (ZMod (D.modulus ^ 2))ˣ) :
            ZMod (D.modulus ^ 2))) := by
  rw [paillierRealWord]
  congr 1
  funext D
  rw [PMF.pure_bind]
  congr 1
  funext ρ
  simp [encrypt, res]

/-- With the simulator's output `([], 0)`, the uniform challenge is the uniform unit of the random
input of `asm:dcr` (`dcrRandom`). -/
theorem paillierRandomWord_zero (t : ℕ) :
    paillierRandomWord t (fun _ => PMF.pure ([], 0)) =
      (dcrModulusLaw t).bind fun D =>
        (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun υ : (ZMod (D.modulus ^ 2))ˣ =>
          encPaillierInput (D.modulus, [], ZMod.val (υ : ZMod (D.modulus ^ 2))) := by
  rw [paillierRandomWord]
  congr 1
  funext D
  rw [PMF.pure_bind]

/-- The uniform law of the Paillier hybrid does not depend on the plaintext `μ`. -/
theorem paillierRandomWord_indep (t : ℕ) (sim : ℕ → PMF (List Bool × ℕ)) :
    paillierRandomWord t sim = paillierRandomWord t fun N => (sim N).map fun out => (out.1, 0) := by
  rw [paillierRandomWord, paillierRandomWord]
  congr 1
  funext D
  rw [PMF.bind_map]
  rfl

/-- A plausible wrong real law: encrypt as `(1+N)^{[μ]_N} ρ`, without the `N`-th power. -/
noncomputable def noPowerRealWord (t : ℕ) (sim : ℕ → PMF (List Bool × ℕ)) : PMF (List Bool) :=
  (dcrModulusLaw t).bind fun D =>
    (sim D.modulus).bind fun out =>
      (PMF.uniformOfFintype (ZMod (D.modulus ^ 2))ˣ).map fun ρ : (ZMod (D.modulus ^ 2))ˣ =>
        encPaillierInput (D.modulus, out.1,
          ((1 + (D.modulus : ZMod (D.modulus ^ 2))) ^ res (out.2 : ℤ) D.modulus *
            (ρ : ZMod (D.modulus ^ 2))).val)

/-- Negative control: without the `N`-th power, the real law at `μ = 0` is the uniform law, so the
hybrid step would compare a law with itself; `paillierRealWord_zero` shows that the real law of
`Defs/Hybrids.lean` has the residue `[ρ^N]_{N²}` of `asm:dcr` instead. -/
theorem noPowerRealWord_zero (t : ℕ) :
    noPowerRealWord t (fun _ => PMF.pure ([], 0)) =
      paillierRandomWord t (fun _ => PMF.pure ([], 0)) := by
  rw [noPowerRealWord, paillierRandomWord]
  congr 1
  funext D
  rw [PMF.pure_bind, PMF.pure_bind]
  congr 1
  funext ρ
  simp [res]

/-! ### A real word with a non-zero plaintext (`t = 3`, `N = 35`) -/

/-- `φ(35²) = 840`. -/
theorem totient_1225 : Nat.totient (35 ^ 2) = 840 := by
  rw [show 35 ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num,
    Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 2) (7 ^ 2)),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num)]
  norm_num

/-- `36 = 1 + 35` is not a `35`-th power of a unit modulo `35²`: otherwise
`36^24 = ρ^{35·24} = ρ^{φ(35²)} = 1`, but `36^24 = 841`. So the challenge `36 = Enc_35(1)` (with the
randomizer `1`) is not a fresh encryption of `0`. -/
theorem not_pow35_eq_36 (ρ : (ZMod (35 ^ 2))ˣ) : ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) ≠ 36 := by
  intro h
  have h840 : ρ ^ 840 = 1 := by
    rw [← totient_1225]
    exact ZMod.pow_totient ρ
  have h1 : ((ρ ^ 35 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2)) ^ 24 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, h840, Units.val_one]
  rw [h] at h1
  revert h1
  decide

/-- The real word at `t = 3` (where every modulus is `35`) with the simulator's output `([], μ)` for
`μ = 1` or `μ = 36`: the word with challenge `36 = (1 + 35)^{[μ]_{35}}` (randomizer `1`) is in its
support, for both, as the plaintext is `[μ]_N`. -/
theorem paillierRealWord_three_mem (μ : ℕ) (hμ : μ % 35 = 1) :
    encPaillierInput (35, [], 36) ∈ (paillierRealWord 3 fun _ => PMF.pure ([], μ)).support := by
  rw [paillierRealWord, PMF.mem_support_bind_iff]
  refine ⟨Sanity.Assumptions.d57, Sanity.Assumptions.dcrModulusLaw_3.2, ?_⟩
  rw [PMF.pure_bind, PMF.mem_support_map_iff]
  refine ⟨1, PMF.mem_support_uniformOfFintype _, ?_⟩
  have hres : res (μ : ℤ) 35 = 1 := by
    rw [res]
    omega
  show encPaillierInput (35, [], (encrypt 35 (μ : ℤ) ((1 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2))).val) =
    encPaillierInput (35, [], 36)
  rw [encrypt, hres]
  rfl

/-- **A plausible wrong real law: drop the plaintext** (encrypt `0` whatever the simulator outputs). -/
noncomputable def dropRealWord (t : ℕ) (sim : ℕ → PMF (List Bool × ℕ)) : PMF (List Bool) :=
  paillierRealWord t fun N => (sim N).map fun out => (out.1, 0)

/-- Negative control: at `t = 3` with the plaintext `μ = 1`, the word with challenge `36` is in the
support of the real law but not of the law that drops the plaintext, whose challenges are the
`35`-th powers `[ρ^{35}]_{35²}` (and `36` is not one). The check at `μ = 0`
(`paillierRealWord_zero`) does not separate the two. -/
theorem dropRealWord_separates :
    encPaillierInput (35, [], 36) ∈ (paillierRealWord 3 fun _ => PMF.pure ([], 1)).support ∧
      encPaillierInput (35, [], 36) ∉ (dropRealWord 3 fun _ => PMF.pure ([], 1)).support := by
  refine ⟨paillierRealWord_three_mem 1 rfl, ?_⟩
  have hdrop : dropRealWord 3 (fun _ => PMF.pure ([], 1)) =
      paillierRealWord 3 (fun _ => PMF.pure ([], 0)) := by
    simp [dropRealWord, PMF.pure_map]
  rw [hdrop, paillierRealWord_zero, PMF.mem_support_bind_iff]
  rintro ⟨D, hD, hmem⟩
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨ρ, -, hρ⟩ := hmem
  have h := (encPaillierInput).injective hρ
  simp only [Prod.mk.injEq] at h
  obtain ⟨hN, -, hv⟩ := h
  clear hρ
  revert ρ
  rw [hN]
  intro ρ hv
  apply not_pow35_eq_36 ρ
  apply ZMod.val_injective
  rw [hv]
  rfl

/-! ### A capped mask that differs from the uncapped one (`τ = 1`, `w = 0`) -/

/-- A plausible wrong real law of the mask hybrid: the mask `f` of law `𝒟_τ^d`, **not capped**. -/
noncomputable def uncappedMaskRealWord (r k d : ℕ) [NeZero r] (τ : ℝ)
    (sim : PMF (List Bool × List ℕ)) : PMF (List Bool) :=
  sim.bind fun out =>
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A =>
      (replacementNoiseVec r τ d).map fun f =>
        encMaskInput r k d (out.1, A, A *ᵥ f + vecOfList r k out.2)

/-- Negative control: at `r = 3`, `k = d = 1`, `τ = 1` (a uniform mask), the cap `w = 0` and
`𝐱 = 0`, the word with `A = (1)` and label `1` is in the support of the uncapped law (mask `1`), but
not of `maskRealWord`, whose capped mask is always `0` (`cappedMask_cap_zero`), so its label is
`𝐱 = 0`. -/
theorem uncappedMask_separates :
    encMaskInput 3 1 1 ([], 1, ![1]) ∈ (uncappedMaskRealWord 3 1 1 1 (PMF.pure ([], []))).support ∧
      encMaskInput 3 1 1 ([], 1, ![1]) ∉ (maskRealWord 3 1 1 1 0 (PMF.pure ([], []))).support := by
  constructor
  · rw [uncappedMaskRealWord, PMF.pure_bind, PMF.mem_support_bind_iff]
    refine ⟨1, PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨![1], ?_, ?_⟩
    · rw [PMF.mem_support_iff, replacementNoiseVec, PMF.pi_apply, Fin.prod_univ_one,
        Sanity.Assumptions.replacementNoise_one]
      simp
    · congr 1
      decide
  · rw [maskRealWord, cappedMask_cap_zero, PMF.pure_bind, PMF.mem_support_bind_iff]
    rintro ⟨A, -, hA⟩
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at hA
    have h := congrArg (fun p => p.2.2) ((encMaskInput 3 1 1).injective hA)
    have h0 := congrFun h 0
    simp [vecOfList] at h0

/-! ### Nonzero `A f`, nonempty and correlated auxiliary data (gate 1b external audit, group 4,
finding 8) -/

/-- **A real mask word with `A f ≠ 0` and auxiliary data**: at `r = 3`, `k = d = w = 1`, `τ = 1/16`,
with the simulator's output `([true], [1])` (`𝐱 = 1`), the word `([true], A = (1), 2)` is in the support
of the real law, through the mask `f = 1` (mass `τ/3 = 1/48 > 0`; the cap `w = 1 = d` removes
nothing). -/
theorem mask_interior :
    encMaskInput 3 1 1 ([true], 1, ![2]) ∈
      (maskRealWord 3 1 1 (1 / 16) 1 (PMF.pure ([true], [1]))).support := by
  rw [maskRealWord, PMF.pure_bind, PMF.mem_support_bind_iff]
  refine ⟨1, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [PMF.mem_support_map_iff, cappedMask_of_le le_rfl]
  refine ⟨![1], ?_, ?_⟩
  · rw [PMF.mem_support_iff, replacementNoiseVec, PMF.pi_apply, Fin.prod_univ_one]
    intro h0
    have h := Sanity.Assumptions.replacementNoise_apply_toReal 3 (τ := 1 / 16) (by norm_num)
      (by norm_num) ((![1] : Fin 1 → ZMod 3) 0)
    rw [h0] at h
    have h1 : ((![1] : Fin 1 → ZMod 3) 0) ≠ 0 := by decide
    simp only [h1, ↓reduceIte] at h
    norm_num at h
  · congr 1
    decide

/-- A plausible wrong real law of the mask hybrid: the label is always `𝐱` (the term `A f` dropped). -/
noncomputable def noShiftMaskRealWord (r k d : ℕ) [NeZero r] (sim : PMF (List Bool × List ℕ)) :
    PMF (List Bool) :=
  sim.bind fun out =>
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).map fun A =>
      encMaskInput r k d (out.1, A, vecOfList r k out.2)

/-- **Negative controls**: the word of `mask_interior` is not in the support of the variant whose label
is always `𝐱 = 1` (the checks at `τ = 0` and `w = 0`, where `A f = 0`, cannot tell it apart); it is in
the support of the uniform law; and the real law never drops the auxiliary bit `[true]`. -/
theorem mask_interior_separates :
    encMaskInput 3 1 1 ([true], 1, ![2]) ∉
        (noShiftMaskRealWord 3 1 1 (PMF.pure ([true], [1]))).support ∧
      encMaskInput 3 1 1 ([true], 1, ![2]) ∈
        (maskRandomWord 3 1 1 (PMF.pure ([true], [1]))).support ∧
      encMaskInput 3 1 1 ([], 1, ![2]) ∉
        (maskRealWord 3 1 1 (1 / 16) 1 (PMF.pure ([true], [1]))).support := by
  refine ⟨?_, ?_, ?_⟩
  · rw [noShiftMaskRealWord, PMF.pure_bind, PMF.mem_support_map_iff]
    rintro ⟨A, -, hA⟩
    have h := congrArg (fun p => p.2.2) ((encMaskInput 3 1 1).injective hA)
    have h0 := congrFun h 0
    simp [vecOfList] at h0
    revert h0
    decide
  · rw [maskRandomWord, PMF.pure_bind, PMF.mem_support_bind_iff]
    refine ⟨1, PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨![2], PMF.mem_support_uniformOfFintype _, rfl⟩
  · rw [maskRealWord, PMF.pure_bind, PMF.mem_support_bind_iff]
    rintro ⟨A, -, hA⟩
    rw [PMF.mem_support_map_iff] at hA
    obtain ⟨f, -, hf⟩ := hA
    have h := congrArg (fun p => p.1) ((encMaskInput 3 1 1).injective hf)
    simp at h

/-- A simulator for the Paillier hybrid whose auxiliary bit is correlated with its plaintext: a fair
bit `b`, output `([b], 36 b)`. -/
noncomputable def corrSim : ℕ → PMF (List Bool × ℕ) := fun _ =>
  (PMF.uniformOfFintype Bool).map fun b => ([b], if b then 36 else 0)

/-- **Correlated auxiliary data** (gate 1b external audit, group 4, finding 8 and instantiation 4):
at `t = 3` (`N = 35`) with `corrSim`, the real word `(35, [true], 36)` occurs (`36 = Enc_35(36)` with
randomizer `1`) and `(35, [false], 36)` does not (with `b = 0` the challenge is a `35`-th power,
`not_pow35_eq_36`), while the uniform law has `(35, [false], 36)`; a variant that drops the auxiliary
bits does not have `(35, [true], 36)`. -/
theorem paillier_corr :
    encPaillierInput (35, [true], 36) ∈ (paillierRealWord 3 corrSim).support ∧
    encPaillierInput (35, [false], 36) ∉ (paillierRealWord 3 corrSim).support ∧
    encPaillierInput (35, [false], 36) ∈ (paillierRandomWord 3 corrSim).support ∧
    encPaillierInput (35, [true], 36) ∉
      (paillierRealWord 3 fun N => (corrSim N).map fun out => ([], out.2)).support := by
  have hsim : ∀ b : Bool, ([b], if b then 36 else 0) ∈ (corrSim 35).support := fun b => by
    rw [corrSim, PMF.mem_support_map_iff]
    exact ⟨b, PMF.mem_support_uniformOfFintype _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paillierRealWord, PMF.mem_support_bind_iff]
    refine ⟨Sanity.Assumptions.d57, Sanity.Assumptions.dcrModulusLaw_3.2, ?_⟩
    rw [PMF.mem_support_bind_iff]
    refine ⟨([true], 36), hsim true, ?_⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨1, PMF.mem_support_uniformOfFintype _, ?_⟩
    show encPaillierInput (35, [true], (encrypt 35 ((36 : ℕ) : ℤ)
      ((1 : (ZMod (35 ^ 2))ˣ) : ZMod (35 ^ 2))).val) = encPaillierInput (35, [true], 36)
    rw [encrypt, show res ((36 : ℕ) : ℤ) 35 = 1 by decide]
    rfl
  · rw [paillierRealWord, PMF.mem_support_bind_iff]
    rintro ⟨D, hD, hmem⟩
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨out, hout, hmem⟩ := hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨ρ, -, hρ⟩ := hmem
    have hN := Sanity.Assumptions.dcrModulusLaw_3.1 D hD
    rw [corrSim, PMF.mem_support_map_iff] at hout
    obtain ⟨b, -, rfl⟩ := hout
    have h := (encPaillierInput).injective hρ
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨-, rfl, hv⟩ := h
    clear hρ
    revert ρ
    rw [hN]
    intro ρ hv
    apply not_pow35_eq_36 ρ
    apply ZMod.val_injective
    rw [show ZMod.val (36 : ZMod (35 ^ 2)) = 36 from rfl, ← hv]
    simp [encrypt, res]
  · rw [paillierRandomWord, PMF.mem_support_bind_iff]
    refine ⟨Sanity.Assumptions.d57, Sanity.Assumptions.dcrModulusLaw_3.2, ?_⟩
    rw [PMF.mem_support_bind_iff]
    refine ⟨([false], 0), hsim false, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨ZMod.unitOfCoprime 36 (by decide), PMF.mem_support_uniformOfFintype _, rfl⟩
  · rw [paillierRealWord, PMF.mem_support_bind_iff]
    rintro ⟨D, -, hmem⟩
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨out, hout, hmem⟩ := hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨ρ, -, hρ⟩ := hmem
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨o, -, rfl⟩ := hout
    have h := congrArg (fun p => p.2.1) ((encPaillierInput).injective hρ)
    simp at h

/-- **The Paillier word written out** (independently of the encoder): `35 = 100011₂` least
significant bit first, each bit doubled with a marker `true`, and the terminator `false` (13 bits);
the auxiliary word `[true]` framed the same way (3 bits); then `36 = 100100₂` least significant bit
first, unframed (6 bits). -/
example : encPaillierInput (35, [true], 36) =
    [true, true, true, true, true, false, true, false, true, false, true, true, false,
      true, true, false,
      false, false, true, false, false, true] := by
  decide

/-- The mask word `([true], (1), (2))` at `r = 3`, `k = d = 1` has `3 + 23 + 7 = 33` bits: the framed
auxiliary bit, the framed matrix (one framed row of one signed residue `[false, true]`), and the
label (one framed signed residue `[false, false, true]`). -/
example : (encMaskInput 3 1 1 ([true], 1, ![2])).length = 33 := by decide

/-! ### `lem:mask-hybrid` at `ab9760e4`: the guard where a setup test fails -/

/-- **The advantage between the guarded laws of `lem:mask-hybrid` is the unguarded advantage where
the guard holds and `0` elsewhere**: with `P` the setup tests at `λ`, the first law is
`(𝖺𝗎𝗑, A, A f + 𝐱)` if `P` and `(𝖺𝗎𝗑, A, u)` if not, the second is `(𝖺𝗎𝗑, A, u)`; every test has the
unguarded advantage if `P` and `0` if not ("the difference ..., defined as `0` at every `λ` at which
a setup test fails"). -/
theorem advantage_guardedMaskWords {r : ℕ} [NeZero r] (k d w : ℕ) (τ : ℝ)
    (sim : PMF (List Bool × List ℕ)) (test : List Bool → ProbComp Bool) (P : Prop) [Decidable P] :
    (Game.advantage
        (distinguishingGame (if P then maskRealWord r k d τ w sim else maskRandomWord r k d sim)
          test)
        (distinguishingGame (maskRandomWord r k d sim) test) : ℝ) =
      if P then (Game.advantage (distinguishingGame (maskRealWord r k d τ w sim) test)
        (distinguishingGame (maskRandomWord r k d sim) test) : ℝ) else 0 := by
  split_ifs
  · rfl
  · simp

/-- **The guard is not vacuous**: at the exhibit template `(9/2, 4, 3/5)` the setup tests fail at
`λ = 0` (`t = 1 < 64`), so there the first law of `lem:mask-hybrid` is the uniform one. -/
theorem not_setupTests_exhibit_zero : ¬ SetupTests (9 / 2) 4 (3 / 5) 0 := fun h => by
  have := h.t_ge
  have ht : (params (9 / 2) 4 (3 / 5) 0).t = 1 := by
    show ⌈((logLam 0 : ℕ) : ℝ) ^ (((4 : ℚ)) : ℝ)⌉₊ = 1
    rw [show logLam 0 = 1 by decide]; simp
  omega

/-! ### `lem:mask-hybrid` at `ab9760e4`: the weight-cap bound -/

/-- **The event of the weight cap is strict** (`wt(f) > w`, the event on which `cappedMask` and
`capMask` replace the mask): at `τ = 0` the mask is `0`, so `Pr[w < wt(f)] = 0` for every `w`, while
the non-strict event `wt(f) ≥ 0` has probability `1`. -/
theorem weightCap_zero_rate {r : ℕ} [NeZero r] (d w : ℕ) :
    Pr[replacementNoiseVec r 0 d, {f | w < hammingNorm f}] = 0 ∧
      Pr[replacementNoiseVec r 0 d, {f | 0 ≤ hammingNorm f}] = 1 := by
  rw [replacementNoiseVec_zero 0 rfl]
  constructor
  · rw [PMF.toOuterMeasure_pure_apply]
    simp
  · rw [PMF.toOuterMeasure_pure_apply]
    simp

/-- With `w ≥ d` no word has weight above `w`, and the bound holds trivially (positive control). -/
theorem weightCap_of_le {r : ℕ} [NeZero r] (τ : ℝ) {d w : ℕ} (h : d ≤ w) (x : ℝ) :
    Pr[replacementNoiseVec r τ d, {f | w < hammingNorm f}] ≤ (Real.exp 1 / 4) ^ x := by
  have : {f : Fin d → ZMod r | w < hammingNorm f} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin d)).trans h
  rw [this, MeasureTheory.measure_empty]
  simp only [ENNReal.toReal_zero]
  positivity

/-- At `r = 3`, `τ = 1`, `d = 2`, the cap `⌈2dτ(1−1/r)⌉` is `3`. Lowering it to `0`
gives tail probability `1 − (1/3)² = 8/9`, above the paper's bound `(e/4)^{(1−1/r)dτ}`. -/
theorem weightCap_needs_w :
    (Real.exp 1 / 4) ^ (2 * tauBar 3 1) <
      Pr[replacementNoiseVec 3 1 2, {f | 0 < hammingNorm f}] := by
  have hzero : ({f : Fin 2 → ZMod 3 | 0 < hammingNorm f})ᶜ = {0} := by
    ext f
    simp
  have hpt : (replacementNoiseVec 3 1 2 0).toReal = 1 / 9 := by
    rw [replacementNoiseVec, PMF.pi_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Pi.zero_apply]
    rw [replacementNoise_apply_zero 3 zero_le_one le_rfl]
    norm_num
  have hsum := PMF.toOuterMeasure_toReal_add_compl (replacementNoiseVec 3 1 2)
    {f | 0 < hammingNorm f}
  rw [hzero, PMF.toOuterMeasure_apply_singleton, hpt] at hsum
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  calc
    (Real.exp 1 / 4) ^ (2 * tauBar 3 1) ≤ Real.exp 1 / 4 :=
      Real.rpow_le_self_of_le_one (by positivity) (by linarith) (by norm_num [tauBar])
    _ < Pr[replacementNoiseVec 3 1 2, {f | 0 < hammingNorm f}] := by linarith

/-- **The base `e/4` is below `1`**, so the bound decays in `d_r τ̄_r`; the swapped base `4/e` would
give a bound at least `1` for every non-negative exponent, which no probability exceeds. -/
theorem weightCap_base :
    Real.exp 1 / 4 < 1 ∧ ∀ x : ℝ, 0 ≤ x → 1 ≤ (4 / Real.exp 1) ^ x := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  refine ⟨by linarith, fun x hx => Real.one_le_rpow ?_ hx⟩
  rw [le_div_iff₀ (Real.exp_pos 1)]; linarith

/-! ### `lem:mask-hybrid`: the actual proposition against a written-out specification

Gate 1 delta external audit, group 2, finding F1: the checks above spell the guard and the weight
event out locally (`if P then maskRealWord …`, `w < hammingNorm f`), so a change to
`Statements.lem_mask_hybrid` alone (an inverted guard, a non-strict or capped tail, a dropped
negligibility clause) would leave them intact. Here the actual proposition is compared, by
definitional equality (`Iff.rfl`), with a specification written out in this file
(`lem_mask_hybrid_iff_spec`); the first law is a shared definition (`maskFirstLaw`), whose two
branches are exercised; and the raw tail bound and the negligibility of its extension by `0` are
projected from `h : Statements.lem_mask_hybrid` (`lem_mask_hybrid_tail`,
`lem_mask_hybrid_negligible`). -/

section MaskSpec

open Classical in
/-- **The first law of `lem:mask-hybrid`, written out**: at `λ`, with `r = r_λ`, `t`, `d_r`, `τ_r`
and `w` of `params α θ δ' λ` and the simulator's output law `sim λ`, the encoded law of
`(𝖺𝗎𝗑, A_r, A_r f_r + 𝐱)` (capped mask) if the setup tests pass at `λ`, and of `(𝖺𝗎𝗑, A_r, u)` if one
fails ("defined as `0` at every `λ` at which a setup test fails"). -/
noncomputable def maskFirstLaw (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)]
    (sim : ℕ → PMF (List Bool × List ℕ)) (lam : ℕ) : PMF (List Bool) :=
  if SetupTests α θ δ' lam then
    maskRealWord (r lam) (4 * (params α θ δ' lam).t) ((params α θ δ' lam).d (r lam))
      ((params α θ δ' lam).tau (r lam)) ((params α θ δ' lam).w (r lam)) (sim lam)
  else maskRandomWord (r lam) (4 * (params α θ δ' lam).t) ((params α θ δ' lam).d (r lam)) (sim lam)

/-- **The second law of `lem:mask-hybrid`**: the encoded law of `(𝖺𝗎𝗑, A_r, u)` at every `λ`. -/
noncomputable def maskSecondLaw (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)]
    (sim : ℕ → PMF (List Bool × List ℕ)) (lam : ℕ) : PMF (List Bool) :=
  maskRandomWord (r lam) (4 * (params α θ δ' lam).t) ((params α θ δ' lam).d (r lam)) (sim lam)

/-- **The raw weight tail** at `λ`: `Pr[wt(f) > w]` for `f` of law `𝒟_{τ_r}^{d_r}`, uncapped, with the
strict event `w < wt(f)`. -/
noncomputable def maskTail (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)] (lam : ℕ) : ℝ :=
  Pr[replacementNoiseVec (r lam) ((params α θ δ' lam).tau (r lam)) ((params α θ δ' lam).d (r lam)),
    {f | (params α θ δ' lam).w (r lam) < hammingNorm f}]

/-- The tail bound at `λ` is `(e/4)^{d_r τ̄_r}`, where `τ̄_r = (1 - 1/r) τ_r`. -/
noncomputable def maskTailBound (α θ δ' : ℚ) (r : ℕ → ℕ) (lam : ℕ) : ℝ :=
  (Real.exp 1 / 4) ^ (((params α θ δ' lam).d (r lam) : ℝ) *
    ((1 - 1 / (r lam : ℝ)) * (params α θ δ' lam).tau (r lam)))

open Classical in
/-- **The tail bound extended by `0`**: the bound where the setup tests pass and `0` where one fails,
as a sequence of non-negative reals. -/
noncomputable def maskTailBoundExt (α θ δ' : ℚ) (r : ℕ → ℕ) (lam : ℕ) : NNReal :=
  if SetupTests α θ δ' lam then Real.toNNReal (maskTailBound α θ δ' r lam) else 0

open Turing.MultiTapeTM in
/-- **The specification of `lem:mask-hybrid`**: for a template `(α, θ, δ')` for `(ε_D, δ, ε_L)`,
under `asm:lpn` with exponents `ε_L` and `δ`, for every choice `λ ↦ r_λ` with `r_λ ∈ ℛ` wherever the
setup tests pass: (1) for every strict-PPT simulator with polynomially bounded advice, the first and
second laws of its output are nonuniformly indistinguishable; (2) the raw tail is at most the bound
wherever the tests pass; (3) the bound extended by `0` is negligible. -/
def lemMaskHybridSpec : Prop :=
  ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' → LPNAssumption εL δ →
  ∀ (r : ℕ → ℕ) [∀ lam, NeZero (r lam)],
    (∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) →
    (∀ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × List ℕ),
      IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) Sim →
      ∀ simAdvice : ℕ → List Bool, PolynomiallyBounded (fun lam => (simAdvice lam).length) →
        NonuniformlyIndistinguishable
          (maskFirstLaw α θ δ' r fun lam => ProbComp.eval (Sim ((lam, simAdvice lam), [])))
          (maskSecondLaw α θ δ' r fun lam => ProbComp.eval (Sim ((lam, simAdvice lam), [])))) ∧
    (∀ lam, SetupTests α θ δ' lam → maskTail α θ δ' r lam ≤ maskTailBound α θ δ' r lam) ∧
    Negligible (maskTailBoundExt α θ δ' r)

/-- **`Statements.lem_mask_hybrid` is the specification**, by definitional equality. -/
theorem lem_mask_hybrid_iff_spec : Statements.lem_mask_hybrid ↔ lemMaskHybridSpec := Iff.rfl

/-- The first law is the real law (capped mask) where the setup tests pass. -/
theorem maskFirstLaw_of_pass (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)]
    (sim : ℕ → PMF (List Bool × List ℕ)) {lam : ℕ} (h : SetupTests α θ δ' lam) :
    maskFirstLaw α θ δ' r sim lam =
      maskRealWord (r lam) (4 * (params α θ δ' lam).t) ((params α θ δ' lam).d (r lam))
        ((params α θ δ' lam).tau (r lam)) ((params α θ δ' lam).w (r lam)) (sim lam) := by
  simp [maskFirstLaw, h]

/-- The first law is the second (uniform) law where a setup test fails. -/
theorem maskFirstLaw_of_fail (α θ δ' : ℚ) (r : ℕ → ℕ) [∀ lam, NeZero (r lam)]
    (sim : ℕ → PMF (List Bool × List ℕ)) {lam : ℕ} (h : ¬ SetupTests α θ δ' lam) :
    maskFirstLaw α θ δ' r sim lam = maskSecondLaw α θ δ' r sim lam := by
  simp [maskFirstLaw, maskSecondLaw, h]

/-- **Both branches are exercised**: at `λ = 0` for the exhibit template, where the setup tests fail
(`not_setupTests_exhibit_zero`), the first law is the uniform one, so every test has advantage `0`
there (`advantage_guardedMaskWords`); where they pass it is the real law, which can differ from the
uniform one (`mask_support_separates`, at `r = 3`, `k = d = 1`, `τ = 0`). With
`lem_mask_hybrid_iff_spec`, a guard inverted in the statement alone (which would make the two laws
equal wherever the tests pass, so the first conclusion trivial) fails this file. -/
theorem maskFirstLaw_exhibit_zero (r : ℕ → ℕ) [∀ lam, NeZero (r lam)]
    (sim : ℕ → PMF (List Bool × List ℕ)) :
    maskFirstLaw (9 / 2) 4 (3 / 5) r sim 0 = maskSecondLaw (9 / 2) 4 (3 / 5) r sim 0 :=
  maskFirstLaw_of_fail _ _ _ r sim not_setupTests_exhibit_zero

/-- At every `λ` where the setup tests pass, the raw noise law satisfies
`Pr[wt(f) > w_r] ≤ (e/4)^{d_r τ̄_r}`. -/
theorem lem_mask_hybrid_tail (h : Statements.lem_mask_hybrid) {εD δ εL : ℝ} {α θ δ' : ℚ}
    (hT : IsTemplate εD δ εL α θ δ') (hL : LPNAssumption εL δ) (r : ℕ → ℕ)
    [∀ lam, NeZero (r lam)] (hr : ∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist)
    {lam : ℕ} (hlam : SetupTests α θ δ' lam) :
    maskTail α θ δ' r lam ≤ maskTailBound α θ δ' r lam :=
  (h εD δ εL α θ δ' hT hL r hr).2.1 lam hlam

/-- The bound `(e/4)^{d_r τ̄_r}` where the setup tests pass, extended by zero, is negligible. -/
theorem lem_mask_hybrid_negligible (h : Statements.lem_mask_hybrid) {εD δ εL : ℝ} {α θ δ' : ℚ}
    (hT : IsTemplate εD δ εL α θ δ') (hL : LPNAssumption εL δ) (r : ℕ → ℕ)
    [∀ lam, NeZero (r lam)] (hr : ∀ lam, SetupTests α θ δ' lam → r lam ∈ (params α θ δ' lam).Rlist) :
    Negligible (maskTailBoundExt α θ δ' r) :=
  (h εD δ εL α θ δ' hT hL r hr).2.2

/-- **The tail of the capped mask is `0`**: `cappedMask` replaces every word of weight above `w` by
`0`, so a tail taken after the cap would be trivially bounded. The statement's tail is the raw one
(`maskTail`, projected in `lem_mask_hybrid_tail`). -/
theorem cappedMask_tail_zero {r : ℕ} [NeZero r] (τ : ℝ) (d w : ℕ) :
    Pr[cappedMask r τ d w, {f | w < hammingNorm f}] = 0 := by
  have h : (cappedMask r τ d w).toOuterMeasure {f | w < hammingNorm f} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro f hf hw
    rw [cappedMask, PMF.mem_support_map_iff] at hf
    obtain ⟨g, -, rfl⟩ := hf
    simp only [Set.mem_ofPred_eq] at hw
    split_ifs at hw with hg
    · omega
    · simp at hw
  rw [h, ENNReal.toReal_zero]

/-- At `r = 3`, `τ = 1`, `d = 2` and `w = 0`, the raw tail has positive probability
(`weightCap_needs_w`) and the capped tail has probability `0`. -/
theorem maskTail_raw_ne_capped :
    Pr[cappedMask 3 1 2 0, {f | 0 < hammingNorm f}] = 0 ∧
      0 < Pr[replacementNoiseVec 3 1 2, {f | 0 < hammingNorm f}] :=
  ⟨cappedMask_tail_zero 1 2 0,
    lt_trans (Real.rpow_pos_of_pos (by positivity) _) weightCap_needs_w⟩

end MaskSpec

/-! ### `lem:paillier-hybrid` at `ab9760e4`: the `λ` with `t ≥ 3` -/

/-- The hypotheses `0 < ε_D` and `θ ε_D > 1` of `lem_paillier_hybrid` give `θ > 0`. -/
theorem theta_pos {εD : ℝ} {θ : ℚ} (h0 : 0 < εD) (h1 : 1 < (θ : ℝ) * εD) : 0 < (θ : ℝ) := by
  by_contra hc
  have : (θ : ℝ) * εD ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) h0.le
  linarith

/-- **`t ≥ 3` for all large `λ`** when `θ > 0`: `t = ⌈⌈log(λ+2)⌉^θ⌉` tends to infinity. So the
paper's "for each `λ` at which the parameter `t` of `def:params` is at least `3`" excludes only `λ`
below some `λ₁`, and the conclusion of `lem_paillier_hybrid`, for `λ ≥ λ₀` with `λ₀` existential,
can always take `λ₀ ≥ λ₁`. -/
theorem eventually_three_le_t (α θ δ' : ℚ) (hθ : 0 < (θ : ℝ)) :
    ∀ᶠ lam in Filter.atTop, 3 ≤ (params α θ δ' lam).t := by
  have hlog : Filter.Tendsto logLam Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun a ha => ?_⟩
    calc b = Nat.clog 2 (2 ^ b) := (Nat.clog_pow 2 b (by norm_num)).symm
      _ ≤ Nat.clog 2 (a + 2) := Nat.clog_mono_right 2 (by omega)
  have hv := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop.comp hlog)
  filter_upwards [hv.eventually_gt_atTop 2] with lam hlam
  show 3 ≤ ⌈((logLam lam : ℕ) : ℝ) ^ ((θ : ℚ) : ℝ)⌉₊
  exact Nat.lt_ceil.mpr (by simpa using hlam)

open Turing.MultiTapeTM in
/-- The Paillier hybrid compares a real Paillier ciphertext with a fresh uniform unit, using
the same simulator and test in both cases. The cutoff in `λ` may depend on their advice. -/
def lemPaillierHybridSpec : Prop :=
  ∀ (εD : ℝ) (α θ δ' : ℚ), 0 < εD → DCRAssumption εD → 1 < (θ : ℝ) * εD →
  ∀ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ),
    IsPPTOn encAdvisedInput (encProd encBits encNat) Sim →
  ∀ simAdvice : ℕ → List Bool, PolynomiallyBounded (fun lam => (simAdvice lam).length) →
  ∀ A : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool A →
  ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun lam => (advice lam).length) →
  ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
    let t := (params α θ δ' lam).t
    let sim := fun N => ProbComp.eval (Sim ((lam, simAdvice lam), encNat N))
    let test := fun x => A ((lam, advice lam), x)
    (Game.advantage (distinguishingGame (paillierRealWord t sim) test)
      (distinguishingGame (paillierRandomWord t sim) test) : ℝ) ≤ (2 : ℝ) ^ (-((2 * (t : ℝ) - 2) ^ εD))

/-- Pins both Paillier laws, the eventual threshold after the machines and advice, and the
advantage bound. Reusing the real law on both sides fails this check. -/
theorem lem_paillier_hybrid_iff_spec : Statements.lem_paillier_hybrid ↔ lemPaillierHybridSpec := by
  unfold Statements.lem_paillier_hybrid lemPaillierHybridSpec dcrExponent
  with_reducible exact Iff.rfl

/-! ### The hypothesis `r_λ ∈ ℛ` is satisfiable -/

/-- `3 ∈ ℛ` at every `λ` and every template: `ℛ` takes the odd primes from `3` until their product
exceeds `T ≥ 1`, so it starts with `3`. The choice `r_λ = 3` satisfies the hypothesis of
`lem:prefix` and `lem:mask-hybrid` (`r_λ ∈ ℛ` at every `λ`, or at every `λ` where the setup tests
pass, the form since `ab9760e4`). -/
theorem three_mem_Rlist (α θ δ' : ℚ) (lam : ℕ) : 3 ∈ (params α θ δ' lam).Rlist := by
  obtain ⟨tail, h⟩ := Sanity.Params.Rlist_cons α θ δ' lam
  rw [h]
  exact List.mem_cons_self

/-! ### The positivity hypotheses of `thm:levelled-secure` are implied by `IsTemplate` -/

/-- `0 < δ < 1`, `0 < ε_D` and `0 < ε_L` follow from `IsTemplate` (gate 1b pre-pass, group 4, note
G4-7): `0 < δ' ≤ δ`; `α(1 - δ) > 1` with `α ≥ θ ≥ 1`; `θ ε_D > 1`; `α ε_L > 1`. The hypotheses of
`thm_levelled_secure` that state them are redundant. -/
theorem template_pos {εD δ εL : ℝ} {α θ δ' : ℚ} (h : IsTemplate εD δ εL α θ δ') :
    0 < δ ∧ δ < 1 ∧ 0 < εD ∧ 0 < εL := by
  have hθ : (1 : ℝ) ≤ θ := by exact_mod_cast h.one_le_theta
  have hα : (θ : ℝ) ≤ α := by exact_mod_cast h.theta_le_alpha
  have hδ' : (0 : ℝ) < δ' := by exact_mod_cast h.delta'_pos
  have h1 := h.one_lt_theta_mul_eps
  have h2 := h.one_lt_alpha_mul_c
  have h3 := h.one_lt_alpha_mul
  have h4 := h.delta'_le_delta
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · by_contra hc
    replace hc := not_lt.mp hc
    have : (α : ℝ) * (1 - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · by_contra hc
    replace hc := not_lt.mp hc
    have : (θ : ℝ) * εD ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  · by_contra hc
    replace hc := not_lt.mp hc
    have : (α : ℝ) * εL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith

/-! ### The public-evaluation-key IND-CPA game -/

section LevelledSecurity

open Encryption Turing.MultiTapeTM

/-- The nonuniform security predicate for a scheme whose messages are unrestricted Boolean bits. -/
abbrev bitINDCPA
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (enc : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen enc

/-- Levelled security for every polynomial depth family, with both keys in the public word and
bit encryption using its public key. -/
def thmLevelledSecureSpec : Prop :=
  ∀ εD δ εL : ℝ, 0 < δ → δ < 1 → 0 < εD → 0 < εL →
  ∀ S : LevelledSetup, IsTemplate εD δ εL S.alpha S.theta S.delta' →
    DCRAssumption εD → LPNAssumption εL δ →
    ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      bitINDCPA
        (fun lam => (fun keys : Keys =>
            ((encProd encPublicKey encEvaluationKey) (keys.pk, keys.evk), encSecretKey keys.sk)) <$>
          (S.keyGen lam (L lam)).run)
        (fun lam publicWord b => (S.enc lam (pkOfWord publicWord) b).run)

/-- Pins public access to the evaluation key and unrestricted challenge bits along with the
template, hardness and depth hypotheses. -/
theorem thm_levelled_secure_iff_spec : Statements.thm_levelled_secure ↔ thmLevelledSecureSpec :=
  Iff.rfl

/-- The pair `(false, true)` is admissible. Returning the first ciphertext bit distinguishes
the two runs of encryption returning `[b]` with advantage `1` at every size. -/
theorem bitINDCPA_rejects_plaintext :
    ¬ bitINDCPA (fun _ => pure ([], [])) (fun _ _ b => pure [b]) := by
  intro h
  let A : AdvisedAdversaryOf Bool :=
    { choose := fun _ => pure ((false, true), [])
      guess := fun _ _ ct => pure (ct.headD false) }
  have hA : A.IsPPT encBool := by
    refine ⟨?_, ?_⟩
    · unfold encChoiceOut encAdvisedInput encAdvisedInputWith
      dsimp only [A]
      realize_ppt
    · unfold encGuessInput
      dsimp only [A]
      realize_ppt
  refine not_negligible_const one_ne_zero
    ((h (fun _ => []) (PolynomiallyBounded.const 0) A hA).congr fun lam => ?_)
  simp [A, eval_gameOn, AdvisedAdversaryOf.withAdvice, Game.succProbability]

end LevelledSecurity

end LevelledHE.Sanity.Hybrids

end
