module

public import LevelledHE.Defs.P2.Params

/-! Checks of the ceilings, rounded powers, dictionary order, and setup gate. -/

@[expose] public section

namespace LevelledHE.Sanity.P2.Params

open LevelledHE.P2

def rounded : Params := LevelledHE.P2.params (1 / 3) (5 / 2) 3

/-- The dimension calculation rounds `3^(5/2)` upward. -/
theorem rounded_sizes : rounded.v = 3 ∧ rounded.n = 16 ∧ rounded.noiseBits = 2 ∧
    rounded.kappa = 1 ∧ rounded.w = 2 ∧ rounded.d = 1 ∧ rounded.qBits = 12 ∧
    rounded.q = 4096 ∧ rounded.c = 2 ^ 24 ∧ rounded.g = 201 * 4096 := by decide +kernel

theorem noise_ceiling_boundary :
    binaryNoiseBits (1 / 2) 64 = 3 ∧ binaryNoiseBits (1 / 2) 65 = 4 := by decide +kernel

theorem rounded_table :
    rounded.J = 65536 ∧ rounded.tableRecords = 67108864 ∧ rounded.tableRows = 805306368 ∧
    rounded.phaseCap = 5898240000 := by decide +kernel

theorem rounded_rates :
    rounded.eta = 1 / 4 ∧ rounded.window = 1 / 655360000 ∧
    rounded.implementationError = 1 / 512 := by
  have h : rounded.implementationPrecision = 9 := by decide +kernel
  rw [Params.eta, Params.window, Params.implementationError, rounded_sizes.2.2.1, rounded_table.1, h]
  norm_num

theorem rounded_budgets :
    rounded.implementationPrecision = 9 ∧ rounded.actPrecision = 18 ∧
    rounded.nu = 65536 ∧ rounded.nuL 0 = 65536 ∧ rounded.nuL 8 = 131072 := by decide +kernel

def tiny : Params := LevelledHE.P2.params (3 / 5) 1 1

theorem tiny_n : tiny.n = 2 := by decide +kernel

def first : Fin tiny.n := ⟨0, by rw [tiny_n]; decide⟩

def second : Fin tiny.n := ⟨1, by rw [tiny_n]; decide⟩

/-- The two singleton dictionary entries are ordered by increasing index after the empty set. -/
theorem tiny_dictionary : tiny.dictionaryList = [∅, {first}, {second}, {first, second}] ∧
    tiny.dictionary.card = 4 := by
  let entries : List (Finset (Fin tiny.n)) := [∅, {first}, {second}, {first, second}]
  have hset : monomialDictionary tiny.n tiny.g = entries.toFinset := by decide +kernel
  have hnd : entries.Nodup := by decide +kernel
  refine ⟨?_, by rw [LevelledHE.P2.Params.dictionary, hset]; decide +kernel⟩
  unfold LevelledHE.P2.Params.dictionaryList monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin tiny.n) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin tiny.n)) ≤ toLex (K.card, K.sort)) entries
  simp [entries, List.pairwise_cons, Prod.Lex.toLex_le_toLex, first, second]
  exact le_of_lt (List.Lex.rel (show first < second from by decide))

theorem rounded_rejects_setup : ¬ LevelledHE.P2.SetupTests rounded := by decide +kernel

/-- The parameter functions accept this out-of-template input, which isolates the group-size
test from the other three parameter tests. -/
theorem setup_requires_group_capacity :
    let p := LevelledHE.P2.params 100 (1 / 4) 127
    (8 ≤ p.v ∧ p.J ≤ 2 ^ p.v ∧ 200 * p.d * p.qBits ≤ 2 ^ p.noiseBits) ∧
      ¬ LevelledHE.P2.SetupTests p := by decide +kernel

theorem template_boundary :
    LevelledHE.P2.IsTemplate (1 / 2) 4 (1 / 2) ∧ ¬ LevelledHE.P2.IsTemplate (1 / 2) 4 (1 / 4) ∧
    ¬ LevelledHE.P2.IsTemplate (1 / 2) 3 (1 / 2) := by norm_num [LevelledHE.P2.IsTemplate]

private theorem v_at_power (δ α : ℚ) (k : ℕ) (hk : 0 < k) :
    (LevelledHE.P2.params δ α (2 ^ k - 2)).v = k := by
  have hpow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  simp only [Params.v, LevelledHE.P2.params, LevelledHE.logLam, Nat.sub_add_cancel hpow]
  exact Nat.clog_pow 2 k (by decide)

def wideDigits : Params := LevelledHE.P2.params (2 / 3) 3 (2 ^ (2 ^ 30) - 2)

/-- The group spans eight radix digits at this parameter. The powers of two also
exercise the upward rounding of the replica and lane counts. -/
theorem wide_param_sizes :
    wideDigits.kappa = 4248807160 ∧ wideDigits.w = 2 ^ 29 ∧
    wideDigits.d = 8 ∧ wideDigits.q = 2 ^ 14 ∧ wideDigits.c = 2 ^ 87 ∧
    wideDigits.nu = 2 ^ 73 ∧ wideDigits.nuL (2 ^ 60) = 2 ^ 74 := by
  have hv : wideDigits.v = 2 ^ 30 := v_at_power _ _ _ (by decide)
  have hα : wideDigits.α = 3 := rfl
  have hn : wideDigits.n = 2 ^ 90 := by
    rw [Params.n, hv, hα]
    decide +kernel
  have hk : wideDigits.kappa = 4248807160 := by
    rw [Params.kappa, hv, hn]
    decide +kernel
  have hw : wideDigits.w = 2 ^ 29 := by
    rw [Params.w, hv]
    decide +kernel
  have hd : wideDigits.d = 8 := by
    rw [Params.d, hk, hw]
    decide +kernel
  refine ⟨hk, hw, hd, ?_, ?_, ?_, ?_⟩
  · rw [Params.q, Params.qBits, hd]
    decide +kernel
  · rw [Params.c, hv, hd]
    decide +kernel
  · rw [Params.nu, hv]
    decide +kernel
  · rw [Params.nuL, hv]
    decide +kernel

/-- The size cap removes the triples and the full set. Among pairs, `{0,3}` precedes `{1,2}`. -/
theorem capped_dictionary_order :
    monomialDictionaryList 4 2 = [∅, {0}, {1}, {2}, {3},
      {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] := by
  let entries : List (Finset (Fin 4)) := [∅, {0}, {1}, {2}, {3},
    {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
  have hset : monomialDictionary 4 2 = entries.toFinset := by decide +kernel
  have hnd : entries.Nodup := by decide +kernel
  unfold monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin 4) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin 4)) ≤ toLex (K.card, K.sort)) entries
  have sort_pair (i j : Fin 4) (h : i < j) :
      ({i, j} : Finset (Fin 4)).sort = [i, j] := by
    have least : ∀ t ∈ ({j} : Finset (Fin 4)), i ≤ t := by
      intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact h.le
    rw [Finset.sort_insert (s := {j}) (· ≤ ·) least (Finset.notMem_singleton.mpr h.ne),
      Finset.sort_singleton]
  simp (disch := decide) [entries, List.pairwise_cons, sort_pair,
    Prod.Lex.toLex_le_toLex]
  decide +kernel

/-- All four parameter tests can pass. These exponents are outside the paper's template. -/
theorem setup_tests_pass :
    LevelledHE.P2.SetupTests (LevelledHE.P2.params 100 (1 / 8) (2 ^ (2 ^ 18) - 2)) := by
  let p := LevelledHE.P2.params 100 (1 / 8) (2 ^ (2 ^ 18) - 2)
  change LevelledHE.P2.SetupTests p
  have hv : p.v = 2 ^ 18 := v_at_power _ _ _ (by decide)
  have hα : p.α = 1 / 8 := rfl
  have hδ : p.δ = 100 := rfl
  have hn : p.n = 5 := by
    rw [Params.n, hv, hα]
    decide +kernel
  have hk : p.kappa = 57 := by
    rw [Params.kappa, hv, hn]
    decide +kernel
  have hd : p.d = 1 := by
    rw [Params.d, hk, Params.w, hv]
    decide +kernel
  have hq : p.qBits = 12 := by
    rw [Params.qBits, hd]
    decide +kernel
  have hJ : p.J = 32 := by
    rw [Params.J, hn, Params.g, Params.q, hq]
    decide +kernel
  have hnoise : p.noiseBits = 233 := by
    rw [Params.noiseBits, hδ, hn]
    decide +kernel
  rw [LevelledHE.P2.SetupTests, hv, hJ, hk, hd, hq, hnoise]
  refine ⟨by decide, ?_, by decide +kernel, by decide +kernel⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 2 ^ 18)

end LevelledHE.Sanity.P2.Params

end
