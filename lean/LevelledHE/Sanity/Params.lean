module

public import LevelledHE.Defs.Params
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Statements.lem_param_asymptotics
public import LevelledHE.Statements.lem_prime_counts
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.Prime

/-!
# Sanity checks for the parameters and setup tests

The examples check the prime search, dense rates, field-specific widths and degree bounds at
small inputs. The setup equivalence writes the individual tests independently, including the
dictionary budget and the sampler bound. Symbolic bounds avoid enumerating large prime intervals
or dictionaries.
-/

@[expose] public section

namespace LevelledHE.Sanity.Params

open LevelledHE Filter Asymptotics

/-! ### Templates -/

/-- The exponent conditions of a template imply the standing hypotheses `0 < δ < 1`, `ε_D > 0`,
`ε_L > 0` of `def:params` (so the statements of gate 1b need not repeat them). -/
theorem IsTemplate.standing {εD δ εL : ℝ} {α θ δ' : ℚ} (h : IsTemplate εD δ εL α θ δ') :
    0 < δ ∧ δ < 1 ∧ 0 < εD ∧ 0 < εL := by
  have hθ : (1 : ℝ) ≤ θ := by exact_mod_cast h.one_le_theta
  have hα : (θ : ℝ) ≤ α := by exact_mod_cast h.theta_le_alpha
  have hδ' : (0 : ℝ) < δ' := by exact_mod_cast h.delta'_pos
  have h1 := h.one_lt_theta_mul_eps
  have h2 := h.one_lt_alpha_mul_c
  have h3 := h.delta'_le_delta
  have h4 := h.one_lt_alpha_mul
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

/-- The exhibit `(9/2, 4, 3/5)` is a template for `(ε_D, δ, ε_L) = (3/10, 3/5, 3/10)`. -/
example : IsTemplate (3/10) (3/5) (3/10) (9/2) 4 (3/5) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- An additional template for the same exponents is `(4, 4, 3/5)`. -/
example : IsTemplate (3/10) (3/5) (3/10) 4 4 (3/5) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Negative control: the exhibit is not a template for `ε_D = 1/5` (`θ ε_D = 4/5 ≤ 1`). -/
example : ¬ IsTemplate (1/5) (3/5) (3/10) (9/2) 4 (3/5) := fun h => by
  have := h.one_lt_theta_mul_eps; norm_num at this

/-! ### `logLam` -/

/-- `⌈log(λ + 2)⌉` at `λ = 0, 1, 2, 6, 7`. -/
example : logLam 0 = 1 ∧ logLam 1 = 2 ∧ logLam 2 = 2 ∧ logLam 6 = 3 ∧ logLam 7 = 4 := by decide

/-- Negative controls: the floor `⌊log(λ+2)⌋` differs at `λ = 1`, and `⌈log λ⌉` at `λ = 2`. -/
example : Nat.log 2 (1 + 2) = 1 ∧ logLam 1 = 2 ∧ Nat.clog 2 2 = 1 ∧ logLam 2 = 2 := by decide

/-! ### `takeUntilProductExceeds` -/

/-- The product exceeds `B = 10` at `5`: the primes up to `5` are taken. -/
example : takeUntilProductExceeds 10 [2, 3, 5, 7] = [2, 3, 5] := by decide

/-- The product never exceeds `B = 1000`: all of them are taken. -/
example : takeUntilProductExceeds 1000 [2, 3, 5] = [2, 3, 5] := by decide

/-- "Exceeds" is strict: the product `6` does not exceed `6`, so `5` is taken. -/
example : takeUntilProductExceeds 6 [2, 3, 5, 7] = [2, 3, 5] := by decide

/-- The empty list. -/
example : takeUntilProductExceeds 6 [] = [] := by decide

/-- A plausible wrong reading: the primes whose running product stays at most `B`. -/
def takeWhileProductAtMost (B : ℕ) : List ℕ → List ℕ :=
  go 1
where
  /-- The prefix, with the product so far. -/
  go (acc : ℕ) : List ℕ → List ℕ
    | [] => []
    | p :: ps => if B < acc * p then [] else p :: go (acc * p) ps

/-- Negative control: the wrong reading stops before the product exceeds `B`. -/
example : takeWhileProductAtMost 10 [2, 3, 5, 7] = [2, 3] ∧
    ([2, 3] : List ℕ).prod ≤ 10 ∧ 10 < (takeUntilProductExceeds 10 [2, 3, 5, 7]).prod := by decide

/-- The result is always a prefix of the list. -/
theorem takeUntilProductExceeds_prefix (B : ℕ) (l : List ℕ) :
    takeUntilProductExceeds B l <+: l := by
  suffices h : ∀ acc, takeUntilProductExceeds.go B acc l <+: l from h 1
  induction l with
  | nil => intro acc; simp [takeUntilProductExceeds.go]
  | cons p ps ih =>
    intro acc
    by_cases h : B < acc
    · simp [takeUntilProductExceeds.go, h]
    · simpa [takeUntilProductExceeds.go, h] using ih (acc * p)

/-! ### `params`, formula by formula -/

/-- (1) `t = ⌈⌈log(λ+2)⌉^θ⌉`. -/
theorem t_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).t = ⌈(logLam lam : ℝ) ^ (θ : ℝ)⌉₊ := by simp only [params]

/-- (2) `K_* = 2^14 t²`. -/
theorem Kstar_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).Kstar = 2 ^ 14 * (params α θ δ' lam).t ^ 2 := by simp only [params]

/-- (2) `𝗒 = 2^{⌈log(4096 t²)⌉}`. -/
theorem y_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).y = 2 ^ Nat.clog 2 (4096 * (params α θ δ' lam).t ^ 2) := by
  simp only [params]

/-- The CRT prime search uses the revised product bound. -/
theorem Plist_eq (α θ δ' : ℚ) (lam : ℕ) :
    let p := params α θ δ' lam
    p.Plist = takeUntilProductExceeds (TransitionParams.crtProductBound p.t p.Kstar)
      ((List.range' p.y p.y).filter Nat.Prime) := rfl

/-- The checksum bound uses the largest possible prime in the search interval. -/
theorem T_eq (α θ δ' : ℚ) (lam : ℕ) :
    let p := params α θ δ' lam
    p.T = 4 * p.t * (2 * p.y - 2) := rfl

/-- (3) `𝗒' = 2^{⌈log(128(64 + ⌈log(T+2)⌉)²)⌉}`. -/
theorem y'_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).y' =
      2 ^ Nat.clog 2 (128 * (64 + Nat.clog 2 ((params α θ δ' lam).T + 2)) ^ 2) := by
  simp only [params]

/-- (3) `ℛ`: the odd primes below `2𝗒'`, in increasing order until their product exceeds `T`. -/
theorem Rlist_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).Rlist = takeUntilProductExceeds (params α θ δ' lam).T
      ((List.range' 3 (2 * (params α θ δ' lam).y' - 3)).filter fun r => r.Prime ∧ r ≠ 2) := by
  simp only [params]

/-- (4) `n_* = 2^{⌈log(2⌈⌈log(λ+2)⌉^α⌉)⌉}`. -/
theorem nstar_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).nstar = 2 ^ Nat.clog 2 (2 * ⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊) := by
  simp only [params]

/-- The dense rate is rounded up to a power of two. -/
theorem tau_eq (α θ δ' : ℚ) (lam r : ℕ) :
    (params α θ δ' lam).tau r = (2 : ℝ) ^ ⌈Real.logb 2
      ((r : ℝ) / ((r : ℝ) - 1) * ((params α θ δ' lam).n r : ℝ) ^ (-(δ' : ℝ)))⌉ := by
  simp only [params, SchemeParams.n]

/-- (7) `ν = 2^{⌈log(4096(⌈log(λ+2)⌉² + 1))⌉}`. -/
theorem nu_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).nu = 2 ^ Nat.clog 2 (4096 * (logLam lam ^ 2 + 1)) := by
  simp only [params]

/-- The cap uses twice the field's expected weight. -/
theorem w_eq (α θ δ' : ℚ) (lam r : ℕ) :
    let p := params α θ δ' lam
    p.w r = ⌈2 * (p.d r : ℝ) * p.tau r * (1 - 1 / (r : ℝ))⌉₊ := by
  simp only [params, SchemeParams.d, SchemeParams.n]

/-- The revised depth bound. -/
theorem Gamma_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).Gamma =
      9 * Nat.clog 2 (64 * ((params α θ δ' lam).t + 1)) ^ 3 + 1 := rfl

/-- The revised gate bound. -/
theorem H_eq (α θ δ' : ℚ) (lam : ℕ) :
    let p := params α θ δ' lam
    p.H = 1201 * p.t * (16 * p.t ^ 2 + 1) ^ 3 * p.Gamma := rfl

/-- (6) `Ξ = 2^14 H K_* |ℛ|`. -/
theorem Xi_eq (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).Xi = 2 ^ 14 * (params α θ δ' lam).H * (params α θ δ' lam).Kstar *
      (params α θ δ' lam).Rlist.length := by
  simp only [params]

/-- The revised half-width uses the centred radius and the field's own cap. -/
theorem W_eq (α θ δ' : ℚ) (lam r : ℕ) :
    let p := params α θ δ' lam
    p.W r = (r - 1) / 2 + r * ⌈Real.sqrt
      ((7 : ℝ) / 20 * p.w r * Nat.clog 2 p.Xi)⌉₊ := rfl

/-- The tighter of the three per-field degree bounds. -/
theorem g_eq (α θ δ' : ℚ) (lam r : ℕ) :
    let p := params α θ δ' lam
    p.g r = min (4 * p.W r) (min (p.w r) (p.d r)) := rfl

/-- **`V = Σ_{r∈ℛ} d_r (r - 1)`** (`def:params`(4), "their number `V`"), for every transition
parameter set: the number of indicator variables `z_{r,j,a}` (`r ∈ ℛ`, `j < d_r`, `1 ≤ a < r`).
Unlike the unfoldings above, this is proved by counting; it would catch an indicator set with
`a = 0` included or `j ≤ d_r` (the mutants of `Sanity/Transition.lean`) in general, not only at
`π₂`. -/
theorem numVars_eq (π : TransitionParams) : numVars π = ∑ r ∈ π.R, π.d r * (r - 1) := by
  rw [numVars, Fintype.card_coe, TransitionParams.varSet, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_image_of_injective _ (fun x y h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), Finset.card_product,
      Finset.card_range, Nat.card_Ioo, Nat.sub_zero]
  · intro r _ r' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

/-- Once the running product exceeds `B`, the search stops. -/
theorem go_of_lt {B acc : ℕ} (h : B < acc) (l : List ℕ) :
    takeUntilProductExceeds.go B acc l = [] := by
  cases l <;> simp [takeUntilProductExceeds.go, h]

/-- While the running product is at most `B`, the next element is taken. -/
theorem go_cons_of_le {B acc p : ℕ} (h : acc ≤ B) (l : List ℕ) :
    takeUntilProductExceeds.go B acc (p :: l) = p :: takeUntilProductExceeds.go B (acc * p) l := by
  simp [takeUntilProductExceeds.go, Nat.not_lt.mpr h]

/-! ### `𝒫` and `ℛ` as lists and as sets -/

/-- `𝒫` and `ℛ` are increasing lists: the index of `r` in `ℛ` (`SchemeParams.n`) is its rank, as in
"the `i`-th smallest element of `ℛ`". -/
theorem lists_sorted (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).Plist.Pairwise (· < ·) ∧ (params α θ δ' lam).Rlist.Pairwise (· < ·) := by
  constructor
  · rw [Plist_eq]
    exact (((List.pairwise_lt_range' (s := (params α θ δ' lam).y)
      (n := (params α θ δ' lam).y)).filter _).sublist (takeUntilProductExceeds_prefix _ _).sublist)
  · rw [Rlist_eq]
    exact (((List.pairwise_lt_range' (s := 3) (n := 2 * (params α θ δ' lam).y' - 3)).filter
      _).sublist (takeUntilProductExceeds_prefix _ _).sublist)

/-- So the lists have no repetitions, and the products and lengths that `SetupTests` takes of the
lists are those that `TransitionParams` takes of the sets: `Q`, `K`, `∏_{r∈ℛ} r`, `|ℛ|`. -/
example (α θ δ' : ℚ) (lam : ℕ) :
    (params α θ δ' lam).toTransitionParams.Q = (params α θ δ' lam).Plist.prod ∧
    (params α θ δ' lam).toTransitionParams.K = (params α θ δ' lam).Plist.length ∧
    ∏ r ∈ (params α θ δ' lam).toTransitionParams.R, r = (params α θ δ' lam).Rlist.prod ∧
    (params α θ δ' lam).toTransitionParams.R.card = (params α θ δ' lam).Rlist.length := by
  obtain ⟨hP, hR⟩ := lists_sorted α θ δ' lam
  have hP' : (params α θ δ' lam).Plist.Nodup := hP.imp (ne_of_lt)
  have hR' : (params α θ δ' lam).Rlist.Nodup := hR.imp (ne_of_lt)
  simp only [SchemeParams.toTransitionParams, TransitionParams.Q, TransitionParams.K]
  refine ⟨?_, List.toFinset_card_of_nodup hP', ?_, List.toFinset_card_of_nodup hR'⟩
  · rw [List.prod_toFinset _ hP', List.map_id']
  · rw [List.prod_toFinset _ hR', List.map_id']

/-! ### `params` depends on `λ` only through `⌈log(λ+2)⌉` -/

/-- `def:params`, after the definition: every parameter except `ν_L` is a function of `λ`
through `⌈log(λ+2)⌉`. -/
example (α θ δ' : ℚ) (lam lam' : ℕ) (h : logLam lam = logLam lam') :
    params α θ δ' lam = params α θ δ' lam' := by
  simp only [params, h]

/-- `𝒫`, `ℛ`, `K_*` and `T` depend on `λ` and the template only through `t` (so `lem:prime-counts`,
stated at `params α θ δ' λ`, is a statement about every `t` that occurs). -/
example (α θ δ' α₂ θ₂ δ'₂ : ℚ) (lam lam₂ : ℕ)
    (h : (params α θ δ' lam).t = (params α₂ θ₂ δ'₂ lam₂).t) :
    (params α θ δ' lam).Plist = (params α₂ θ₂ δ'₂ lam₂).Plist ∧
    (params α θ δ' lam).Rlist = (params α₂ θ₂ δ'₂ lam₂).Rlist ∧
    (params α θ δ' lam).Kstar = (params α₂ θ₂ δ'₂ lam₂).Kstar ∧
    (params α θ δ' lam).T = (params α₂ θ₂ δ'₂ lam₂).T := by
  simp only [Plist_eq, Rlist_eq, y_eq, y'_eq, T_eq, Kstar_eq, h, and_self]

/-- `⌈log(λ+2)⌉ = v` at `λ = 2^v - 2`: every `v ≥ 1` occurs. -/
theorem logLam_two_pow_sub_two (v : ℕ) (hv : 1 ≤ v) : logLam (2 ^ v - 2) = v := by
  have h2 : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  rw [logLam, Nat.sub_add_cancel h2, Nat.clog_pow _ _ (by norm_num)]

/-- Every `t ≥ 1` is the `t` of `params 1 1 δ' (2^t - 2)`. -/
example (t : ℕ) (ht : 1 ≤ t) (δ' : ℚ) : (params 1 1 δ' (2 ^ t - 2)).t = t := by
  rw [t_eq, logLam_two_pow_sub_two t ht]
  simp

/-! ### `params` at the exhibit, `λ = 0` (`⌈log(λ+2)⌉ = 1`) -/

theorem t0 : (params (9/2) 4 (3/5) 0).t = 1 := by
  rw [t_eq]; norm_num [logLam]

theorem y0 : (params (9/2) 4 (3/5) 0).y = 4096 := by
  rw [y_eq, t0]; norm_num

theorem T0 : (params (9/2) 4 (3/5) 0).T = 32760 := by
  rw [T_eq, t0, y0]

theorem y'0 : (params (9/2) 4 (3/5) 0).y' = 2 ^ 20 := by
  rw [y'_eq, T0]; decide

theorem Plist0 : (params (9/2) 4 (3/5) 0).Plist =
    [4099, 4111, 4127, 4129, 4133, 4139, 4153] := by
  rw [Plist_eq, y0, t0, show (params (9/2) 4 (3/5) 0).Kstar = 2 ^ 14 by rw [Kstar_eq, t0]; norm_num,
    ← List.range'_append_1 (s := 4096) (m := 58) (n := 4038), List.filter_append,
    show (List.range' 4096 58).filter (fun r => decide r.Prime) =
      [4099, 4111, 4127, 4129, 4133, 4139, 4153] by
        simp [List.range'_succ]
        norm_num]
  generalize List.filter _ (List.range' _ 4038) = rest
  simp (disch := norm_num [TransitionParams.crtProductBound]) only [takeUntilProductExceeds,
    List.cons_append, List.nil_append, go_cons_of_le, go_of_lt]

theorem Rlist0 : (params (9/2) 4 (3/5) 0).Rlist = [3, 5, 7, 11, 13, 17] := by
  rw [Rlist_eq, y'0, T0, show 2 * 2 ^ 20 - 3 = 15 + 2097134 by decide,
    ← List.range'_append_1, List.filter_append,
    show (List.range' 3 15).filter (fun r => decide (r.Prime ∧ r ≠ 2)) =
      [3, 5, 7, 11, 13, 17] by decide]
  generalize List.filter _ (List.range' _ 2097134) = rest
  simp (disch := norm_num) only [takeUntilProductExceeds, List.cons_append, List.nil_append,
    go_cons_of_le, go_of_lt]

theorem Kstar0 : (params (9/2) 4 (3/5) 0).Kstar = 2 ^ 14 := by
  rw [Kstar_eq, t0]; norm_num

theorem nstar0 (θ δ' : ℚ) : (params (9/2) θ δ' 0).nstar = 2 := by
  rw [nstar_eq]; norm_num [logLam]

example : (params (9/2) 4 (3/5) 0).nu = 8192 := by
  rw [nu_eq]; norm_num [logLam]

/-! ### `params` at the exhibit, `λ = 2` (`⌈log(λ+2)⌉ = 2`) -/

theorem t2 : (params (9/2) 4 (3/5) 2).t = 16 := by
  rw [t_eq]; norm_num [logLam]

theorem T2 : (params (9/2) 4 (3/5) 2).T = 134217600 := by
  rw [T_eq, y_eq, t2]; decide

theorem y'2 : (params (9/2) 4 (3/5) 2).y' = 2 ^ 21 := by
  rw [y'_eq, T2]; decide

theorem ceil_two_rpow : ⌈(2 : ℝ) ^ (((9/2 : ℚ)) : ℝ)⌉₊ = 23 := by
  have hx : ((2 : ℝ) ^ ((9/2 : ℚ) : ℝ)) ^ 2 = 512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((9/2 : ℚ) : ℝ) := by positivity
  rw [Nat.ceil_eq_iff (by norm_num)]
  constructor <;> push_cast <;> nlinarith

theorem nstar2 : (params (9/2) 4 (3/5) 2).nstar = 64 := by
  rw [nstar_eq, show ((logLam 2 : ℕ) : ℝ) = 2 by norm_num [logLam], ceil_two_rpow]; norm_num

theorem Rlist2 : (params (9/2) 4 (3/5) 2).Rlist = [3, 5, 7, 11, 13, 17, 19, 23, 29] := by
  rw [Rlist_eq, y'2, T2, show 2 * 2 ^ 21 - 3 = 27 + 4194274 by decide,
    ← List.range'_append_1, List.filter_append,
    show (List.range' 3 27).filter (fun r => decide (r.Prime ∧ r ≠ 2)) =
      [3, 5, 7, 11, 13, 17, 19, 23, 29] by decide]
  generalize List.filter _ (List.range' _ 4194274) = rest
  simp (disch := norm_num) only [takeUntilProductExceeds, List.cons_append, List.nil_append,
    go_cons_of_le, go_of_lt]

theorem Kstar2 : (params (9/2) 4 (3/5) 2).Kstar = 2 ^ 22 := by
  rw [Kstar_eq, t2]; norm_num

/-! ### Negative control for `t` -/

/-- With the floor of the logarithm, `t` would be `1` at `λ = 1`; it is `16`. -/
example : (params (9/2) 4 (3/5) 1).t = 16 ∧
    ⌈((Nat.log 2 (1 + 2) : ℕ) : ℝ) ^ ((4 : ℚ) : ℝ)⌉₊ = 1 := by
  rw [t_eq]; norm_num [logLam]

/-- **`t` at a non-integral power**: at `θ = 9/2` and `λ = 2` (`v = 2`), `t = ⌈2^{9/2}⌉ = ⌈22.6…⌉ = 23`.
The other values of `t` checked here are at integral powers, where the ceiling and the floor of
`v^θ` agree; this one separates `⌈·⌉` from `⌊·⌋` (`floor_two_rpow`). -/
theorem t_nonintegral : (params (9/2) (9/2) (3/5) 2).t = 23 := by
  rw [t_eq, show ((logLam 2 : ℕ) : ℝ) = 2 by norm_num [logLam], ceil_two_rpow]

/-- Negative control: with the floor, `t` would be `⌊2^{9/2}⌋ = 22`. -/
theorem floor_two_rpow : ⌊(2 : ℝ) ^ (((9/2 : ℚ)) : ℝ)⌋₊ = 22 := by
  have hx : ((2 : ℝ) ^ ((9/2 : ℚ) : ℝ)) ^ 2 = 512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((9/2 : ℚ) : ℝ) := by positivity
  rw [Nat.floor_eq_iff h0]
  constructor <;> push_cast <;> nlinarith

/-! ### The index of `r` in `ℛ`, and `τ_r` -/

/-- `ℛ` starts with `3` (so `n_3 = n_*`, index `0`). -/
theorem Rlist_cons (α θ δ' : ℚ) (lam : ℕ) : ∃ l, (params α θ δ' lam).Rlist = 3 :: l := by
  have hy' : 2 ≤ (params α θ δ' lam).y' := by
    rw [y'_eq]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.clog_pos (by norm_num) (by
        have : 1 ≤ (64 + Nat.clog 2 ((params α θ δ' lam).T + 2)) ^ 2 :=
          Nat.one_le_pow _ _ (by omega)
        omega))
  have ht : 0 < (params α θ δ' lam).t := by
    rw [t_eq, Nat.ceil_pos]
    exact Real.rpow_pos_of_pos (by
      exact_mod_cast Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < lam + 2)) _
  have hy : 4096 ≤ (params α θ δ' lam).y := by
    rw [y_eq]
    exact (Nat.le_mul_of_pos_right _ (pow_pos ht _)).trans (Nat.le_pow_clog (by decide) _)
  have hT : 0 < (params α θ δ' lam).T := by
    rw [T_eq]
    exact Nat.mul_pos (Nat.mul_pos (by decide) ht) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 2 * (params α θ δ' lam).y' - 3 = k + 1 :=
    ⟨2 * (params α θ δ' lam).y' - 4, by omega⟩
  rw [Rlist_eq, hk, List.range'_succ, List.filter_cons_of_pos (by decide)]
  unfold takeUntilProductExceeds
  rw [go_cons_of_le hT]
  exact ⟨_, rfl⟩

theorem n_three (α θ δ' : ℚ) (lam : ℕ) : (params α θ δ' lam).n 3 = (params α θ δ' lam).nstar := by
  obtain ⟨l, hl⟩ := Rlist_cons α θ δ' lam
  simp [SchemeParams.n, hl]

theorem n_pos (α θ δ' : ℚ) (lam r : ℕ) : 0 < (params α θ δ' lam).n r := by
  simp only [SchemeParams.n, nstar_eq]
  have := Nat.one_le_two_pow (n := Nat.clog 2 (2 * ⌈(logLam lam : ℝ) ^ (α : ℝ)⌉₊))
  omega

/-- The dense rate lies between the input threshold and twice that threshold. -/
theorem tau_bounds (α θ δ' : ℚ) (lam r : ℕ) (hr : 1 < r) :
    let p := params α θ δ' lam
    let x := (r : ℝ) / ((r : ℝ) - 1) * (p.n r : ℝ) ^ (-(δ' : ℝ))
    x ≤ p.tau r ∧ p.tau r < 2 * x := by
  dsimp only
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hn : (0 : ℝ) < (params α θ δ' lam).n r := by exact_mod_cast n_pos α θ δ' lam r
  let x := (r : ℝ) / ((r : ℝ) - 1) * ((params α θ δ' lam).n r : ℝ) ^ (-(δ' : ℝ))
  have hx : 0 < x := mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hn _)
  change x ≤ _ ∧ _ < 2 * x
  rw [tau_eq, ← Real.rpow_intCast]
  change x ≤ (2 : ℝ) ^ (⌈Real.logb 2 x⌉ : ℝ) ∧ (2 : ℝ) ^ (⌈Real.logb 2 x⌉ : ℝ) < 2 * x
  constructor
  · calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 x⌉ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)
  · calc (2 : ℝ) ^ (⌈Real.logb 2 x⌉ : ℝ) < (2 : ℝ) ^ (Real.logb 2 x + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one _)
      _ = 2 * x := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
          Real.rpow_one, mul_comm]

/-- The ceiling of the binary logarithm selects the interval `(2^(e-1), 2^e]`. -/
theorem tau_eq_of_bounds (α θ δ' : ℚ) (lam r m : ℕ) (e : ℤ)
    (hm : (params α θ δ' lam).n r = m)
    (h1 : (2 : ℝ) ^ (e - 1) < (r : ℝ) / ((r : ℝ) - 1) * (m : ℝ) ^ (-(δ' : ℝ)))
    (h2 : (r : ℝ) / ((r : ℝ) - 1) * (m : ℝ) ^ (-(δ' : ℝ)) ≤ (2 : ℝ) ^ e) :
    (params α θ δ' lam).tau r = (2 : ℝ) ^ e := by
  let x := (r : ℝ) / ((r : ℝ) - 1) * (m : ℝ) ^ (-(δ' : ℝ))
  have hx : 0 < x := (zpow_pos (by norm_num) _).trans h1
  have hceil : ⌈Real.logb 2 x⌉ = e := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx]
      rw [← Real.rpow_intCast] at h1
      simpa only [Int.cast_sub, Int.cast_one, x] using h1
    · rw [Real.logb_le_iff_le_rpow (by norm_num) hx]
      rw [← Real.rpow_intCast] at h2
      simpa only [x] using h2
  rw [tau_eq, hm, hceil]

/-- At `n_3 = 2` and `δ' = 1`, the input `3/4` rounds up to `1`. -/
theorem tau_small : (params (9/2) 4 1 0).tau 3 = 1 := by
  have h := tau_eq_of_bounds (9/2) 4 1 0 3 2 0 (by rw [n_three, nstar0])
    (by norm_num) (by norm_num)
  simpa using h

example : (2 : ℝ) ^ ⌊Real.logb 2 (3/4)⌋ = 1/2 ∧ (params (9/2) 4 1 0).tau 3 ≠ 1/2 := by
  have h1 : (-1 : ℝ) ≤ Real.logb 2 (3/4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.logb 2 (3/4) < 0 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hfloor : ⌊Real.logb 2 (3/4)⌋ = -1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [hfloor, tau_small]; norm_num

/-- Compare the dense rate to adjacent powers of two by raising to the fifth power. -/
theorem tau_eq_of_pow (α θ : ℚ) (lam r m : ℕ) (e : ℤ)
    (hm : (params α θ (3/5) lam).n r = m) (hm0 : 0 < m) (hr : 1 < r)
    (h1 : ((2 : ℝ) ^ (e - 1)) ^ 5 * (m : ℝ) ^ 3 < ((r : ℝ) / ((r : ℝ) - 1)) ^ 5)
    (h2 : ((r : ℝ) / ((r : ℝ) - 1)) ^ 5 ≤ ((2 : ℝ) ^ e) ^ 5 * (m : ℝ) ^ 3) :
    (params α θ (3/5) lam).tau r = (2 : ℝ) ^ e := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hrR : (1 : ℝ) < r := by exact_mod_cast hr
  let a := (r : ℝ) / ((r : ℝ) - 1)
  let x := a * (m : ℝ) ^ (-((3/5 : ℚ) : ℝ))
  have hx : 0 ≤ x := mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  have hy : ((m : ℝ) ^ (-((3/5 : ℚ) : ℝ))) ^ 5 = ((m : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le,
      show (-((3/5 : ℚ) : ℝ)) * ((5 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hmR.le, Real.rpow_natCast]
  have hx5 : x ^ 5 = a ^ 5 / (m : ℝ) ^ 3 := by
    change (a * (m : ℝ) ^ (-((3/5 : ℚ) : ℝ))) ^ 5 = _
    rw [mul_pow, hy, div_eq_mul_inv]
  refine tau_eq_of_bounds α θ (3/5) lam r m e hm ?_ ?_
  · change _ < x
    refine lt_of_pow_lt_pow_left₀ 5 hx ?_
    rw [hx5, lt_div_iff₀ (by positivity)]; exact h1
  · change x ≤ _
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [hx5, div_le_iff₀ (by positivity)]; exact h2

/-! ### Negative control for `n_*` -/

/-- The factor `2` in `n_*` ("gives `4t ≤ 2n_r + 1` even when `α = θ`"): at the template
`(4, 4, 3/5)` and `λ = 2`, `t = 16` and `n_* = 32`, so test (5) holds at `r = 3`; without the
factor, `n_*` would be `16` and `4t = 64 > 33`. -/
example : (params 4 4 (3/5) 2).t = 16 ∧ (params 4 4 (3/5) 2).nstar = 32 ∧
    4 * (params 4 4 (3/5) 2).t ≤ 2 * (params 4 4 (3/5) 2).n 3 + 1 ∧
    2 ^ Nat.clog 2 ⌈((logLam 2 : ℕ) : ℝ) ^ ((4 : ℚ) : ℝ)⌉₊ = 16 ∧ ¬ (4 * 16 ≤ 2 * 16 + 1) := by
  have ht : (params 4 4 (3/5) 2).t = 16 := by rw [t_eq]; norm_num [logLam]
  have hn : (params 4 4 (3/5) 2).nstar = 32 := by rw [nstar_eq]; norm_num [logLam]
  refine ⟨ht, hn, ?_, by norm_num [logLam], by norm_num⟩
  rw [n_three, ht, hn]
  norm_num

set_option exponentiation.threshold 600 in
/-- `32 < 2^{501/100} < 33` (`32^100 = 2^500 < 2^501 < 33^100`). -/
theorem two_rpow_501 :
    32 < (2 : ℝ) ^ (((501/100 : ℚ)) : ℝ) ∧ (2 : ℝ) ^ (((501/100 : ℚ)) : ℝ) < 33 := by
  have hx : ((2 : ℝ) ^ ((501/100 : ℚ) : ℝ)) ^ 100 = 2 ^ 501 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((501/100 : ℚ) : ℝ) := by positivity
  constructor
  · refine lt_of_pow_lt_pow_left₀ 100 h0 ?_
    have h : (32 : ℕ) ^ 100 < 2 ^ 501 := by norm_num
    rw [hx]; exact_mod_cast h
  · refine lt_of_pow_lt_pow_left₀ 100 (by norm_num) ?_
    have h : (2 : ℕ) ^ 501 < 33 ^ 100 := by norm_num
    rw [hx]; exact_mod_cast h

/-- **`n_*` at a non-integral power whose floor is a power of two**: at `α = 501/100` and `λ = 2`
(`v = 2`), `⌈2^{5.01}⌉ = 33`, so `n_* = 2^{⌈log 66⌉} = 128`. In the other examples of `n_*` here the
floor would give the same final dyadic value (at `α = 9/2`, `λ = 2`, `v^α = 2^{9/2}` is not integral,
but `2 · 23 = 46` and `2 · 22 = 44` both round up to `64`; the others are at integral powers); this
one separates the ceiling in `n_*` from the floor (`nstar_nonintegral_floor`). -/
theorem nstar_nonintegral (θ δ' : ℚ) : (params (501/100) θ δ' 2).nstar = 128 := by
  have hc : ⌈(2 : ℝ) ^ (((501/100 : ℚ)) : ℝ)⌉₊ = 33 := by
    have h := two_rpow_501
    rw [Nat.ceil_eq_iff (by norm_num)]
    push_cast at h ⊢
    exact ⟨by linarith, h.2.le⟩
  rw [nstar_eq, show ((logLam 2 : ℕ) : ℝ) = 2 by norm_num [logLam], hc]
  norm_num

/-- Negative control: with the floor, `n_*` would be `2^{⌈log(2 · 32)⌉} = 64`, not `128`. -/
theorem nstar_nonintegral_floor :
    2 ^ Nat.clog 2 (2 * ⌊(2 : ℝ) ^ (((501/100 : ℚ)) : ℝ)⌋₊) = 64 := by
  have hf : ⌊(2 : ℝ) ^ (((501/100 : ℚ)) : ℝ)⌋₊ = 32 := by
    have h := two_rpow_501
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast at h ⊢
    exact ⟨h.1.le, by linarith⟩
  rw [hf]; norm_num

/-! ### The revised field parameters at two small inputs -/

theorem n0 (r : ℕ) : (params (9/2) 4 (3/5) 0).n r = 2 + [3, 5, 7, 11, 13, 17].idxOf r := by
  rw [SchemeParams.n, nstar0, Rlist0]

theorem n2 (r : ℕ) : (params (9/2) 4 (3/5) 2).n r =
    64 + [3, 5, 7, 11, 13, 17, 19, 23, 29].idxOf r := by
  rw [SchemeParams.n, nstar2, Rlist2]

theorem tau0 : (params (9/2) 4 (3/5) 0).tau 3 = 1 ∧
    (params (9/2) 4 (3/5) 0).tau 11 = 1/2 := by
  have h3 := tau_eq_of_pow (9/2) 4 0 3 2 0 (by rw [n0]; decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have h11 := tau_eq_of_pow (9/2) 4 0 11 5 (-1) (by rw [n0]; decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  exact ⟨by simpa using h3, by simpa using h11⟩

theorem w0 : (params (9/2) 4 (3/5) 0).w 3 = 12 ∧
    (params (9/2) 4 (3/5) 0).w 11 = 20 := by
  constructor <;> rw [w_eq, SchemeParams.d]
  · rw [n0, tau0.1]
    norm_num [Nat.ceil_eq_iff]
  · rw [n0, tau0.2]
    rw [show ([3, 5, 7, 11, 13, 17] : List ℕ).idxOf 11 = 3 by decide]
    norm_num [Nat.ceil_eq_iff]

theorem Gamma0 : (params (9/2) 4 (3/5) 0).Gamma = 3088 := by
  rw [Gamma_eq, t0]; decide

theorem H0 : (params (9/2) 4 (3/5) 0).H = 18220784144 := by
  rw [H_eq, t0, Gamma0]; decide

theorem Xi0 : (params (9/2) 4 (3/5) 0).Xi = 29346627002233257984 := by
  rw [Xi_eq, H0, Kstar0, Rlist0]; decide

theorem clogXi0 : Nat.clog 2 (params (9/2) 4 (3/5) 0).Xi = 65 := by rw [Xi0]; decide

example : Nat.clog 2 (2 ^ 14 * 18220784144 * 2 ^ 14) = 63 ∧
    Nat.clog 2 (params (9/2) 4 (3/5) 0).Xi ≠ 63 := by rw [clogXi0]; decide

theorem W0_three : (params (9/2) 4 (3/5) 0).W 3 = 52 := by
  have h : ⌈Real.sqrt ((7 : ℝ) / 20 * 12 * 65)⌉₊ = 17 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [W_eq, w0.1, clogXi0]
  change (3 - 1) / 2 + 3 * ⌈Real.sqrt ((7 : ℝ) / 20 * 12 * 65)⌉₊ = 52
  rw [h]

theorem g0 : (params (9/2) 4 (3/5) 0).g 3 = 9 := by
  rw [g_eq, W0_three, w0.1, SchemeParams.d, n0]; decide

theorem V0 : numVars (params (9/2) 4 (3/5) 0).toTransitionParams = 1146 := by
  rw [numVars_eq]
  show ∑ r ∈ (params (9/2) 4 (3/5) 0).Rlist.toFinset, (params (9/2) 4 (3/5) 0).d r * (r - 1) = _
  simp only [SchemeParams.d, n0, Rlist0]; decide

theorem tau2 : (params (9/2) 4 (3/5) 2).tau 3 = 1/8 := by
  have h := tau_eq_of_pow (9/2) 4 2 3 64 (-3) (by rw [n2]; decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem w2 : (params (9/2) 4 (3/5) 2).w 3 = 43 := by
  rw [w_eq, SchemeParams.d, n2, tau2]
  norm_num [Nat.ceil_eq_iff]

theorem clogXi2 : Nat.clog 2 (params (9/2) 4 (3/5) 2).Xi = 103 := by
  rw [Xi_eq, H_eq, Gamma_eq, t2, Kstar2, Rlist2]; decide

theorem W2_three : (params (9/2) 4 (3/5) 2).W 3 = 121 := by
  have h : ⌈Real.sqrt ((7 : ℝ) / 20 * 43 * 103)⌉₊ = 40 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [W_eq, w2, clogXi2]
  change (3 - 1) / 2 + 3 * ⌈Real.sqrt ((7 : ℝ) / 20 * 43 * 103)⌉₊ = 121
  rw [h]

theorem g2 : (params (9/2) 4 (3/5) 2).g 3 = 43 := by
  rw [g_eq, W2_three, w2, SchemeParams.d, n2]; decide

theorem V2 : numVars (params (9/2) 4 (3/5) 2).toTransitionParams = 32966 := by
  rw [numVars_eq]
  show ∑ r ∈ (params (9/2) 4 (3/5) 2).Rlist.toFinset, (params (9/2) 4 (3/5) 2).d r * (r - 1) = _
  simp only [SchemeParams.d, n2, Rlist2]; decide

/-! ### Computed exhibit parameters at `⌈log(λ+2)⌉ = 2^530`

The value `v = 2^530` is attained by `logLam_two_pow_sub_two`. The calculations give
`t = 2^2120`, `n_* = 2^2386`, `τ_3 = 2^{-1431}` and `ν = 2^1073`. -/

section Table

-- The numbers below have at most a few thousand bits; evaluating them is cheap.
set_option exponentiation.threshold 3000

variable (lam : ℕ) (hv : logLam lam = 2 ^ 530)
include hv

theorem tTable : (params (9/2) 4 (3/5) lam).t = 2 ^ 2120 := by
  rw [t_eq, hv]
  have : ((2 ^ 530 : ℕ) : ℝ) ^ ((4 : ℚ) : ℝ) = ((2 ^ 2120 : ℕ) : ℝ) := by
    rw [show ((4 : ℚ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow,
      ← pow_mul]
  rw [this, Nat.ceil_natCast]

theorem nstarTable : (params (9/2) 4 (3/5) lam).nstar = 2 ^ 2386 := by
  rw [nstar_eq, hv]
  have : ((2 ^ 530 : ℕ) : ℝ) ^ ((9/2 : ℚ) : ℝ) = ((2 ^ 2385 : ℕ) : ℝ) := by
    have e1 : ((2 ^ 530 : ℕ) : ℝ) = (2 : ℝ) ^ ((530 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    have e2 : ((2 ^ 2385 : ℕ) : ℝ) = (2 : ℝ) ^ ((2385 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; norm_num
    rw [e1, e2, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [this, Nat.ceil_natCast, ← pow_succ', Nat.clog_pow _ _ (by norm_num)]

theorem nuTable : (params (9/2) 4 (3/5) lam).nu = 2 ^ 1073 := by
  rw [nu_eq, hv]; norm_num

theorem tauTable : (params (9/2) 4 (3/5) lam).tau 3 = (2 : ℝ) ^ (-1431 : ℤ) := by
  have hn : (params (9/2) 4 (3/5) lam).n 3 = 2 ^ 2386 := by rw [n_three, nstarTable lam hv]
  have e : ((2 ^ 2386 : ℕ) : ℝ) = (2 : ℝ) ^ ((2386 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; norm_num
  rw [tau_eq, hn, e, ← Real.rpow_mul (by norm_num),
    show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3/2 by norm_num,
    show ((2386 : ℕ) : ℝ) * -((3/5 : ℚ) : ℝ) = -(7158/5) by norm_num,
    Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  have h1 : 0 < Real.logb 2 (3/2) := Real.logb_pos (by norm_num) (by norm_num)
  have h2 : Real.logb 2 (3/2) ≤ 3/5 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    have h5 : ((2 : ℝ) ^ (3/5 : ℝ)) ^ (5 : ℕ) = 2 ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by rw [h5]; norm_num)
  have hceil : ⌈Real.logb 2 (3/2) + -(7158/5 : ℝ)⌉ = -1431 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hceil]

end Table

/-! ### `SchemeParams.n`, `SchemeParams.d`, `SchemeParams.toTransitionParams` -/

/-- A hand-made instance with `ℛ = (3, 5, 7)`, `n_* = 10` and `𝒫 = (5, 7)`. -/
noncomputable def toy : SchemeParams :=
  { t := 64, Kstar := 0, y := 0, Plist := [5, 7], T := 0, y' := 0, Rlist := [3, 5, 7],
    nstar := 10, tau := fun _ => 0, w := fun r => if r = 3 then 1 else 2, Gamma := 0, H := 0, Xi := 0, W := fun r => r,
    nu := 0 }

/-- `n_r = n_* + i` for the `i`-th smallest `r ∈ ℛ`, from `i = 0`; `d_r = 4n_r + 1`. -/
example : toy.n 3 = 10 ∧ toy.n 5 = 11 ∧ toy.n 7 = 12 ∧ toy.d 3 = 41 ∧ toy.d 7 = 49 := by
  simp [toy, SchemeParams.n, SchemeParams.d]

/-- Negative control: counting from `1`, `n_3` would be `n_* + 1`. -/
example : toy.n 3 ≠ toy.nstar + 1 := by simp [toy, SchemeParams.n]

/-- The transition parameters: the sets of the lists, the same `t`, `d`, `W`; `K = 2`, `Q = 35`. -/
example : toy.toTransitionParams.P = {5, 7} ∧ toy.toTransitionParams.R = {3, 5, 7} ∧
    toy.toTransitionParams.K = 2 ∧ toy.toTransitionParams.Q = 35 ∧
    toy.toTransitionParams.t = 64 ∧ toy.toTransitionParams.d 5 = 45 ∧
    toy.toTransitionParams.W 7 = 7 ∧ toy.toTransitionParams.w 5 = 2 := by
  simp [toy, SchemeParams.toTransitionParams, SchemeParams.d, SchemeParams.n,
    TransitionParams.K, TransitionParams.Q]

/-! ### `nuL` -/

/-- `ν_L` at `(λ, L) = (0, 0), (0, 1), (2, 0)`. -/
example : nuL 0 0 = 8192 ∧ nuL 0 1 = 16384 ∧ nuL 2 0 = 32768 := by
  norm_num [nuL, logLam]

/-- `ν` is `ν_L` at `L = 0`. -/
example (α θ δ' : ℚ) (lam : ℕ) : nuL lam 0 = (params α θ δ' lam).nu := by
  rw [nu_eq, nuL, Nat.zero_add]

/-- `ν_L ≥ 4096(L + ⌈log(λ+2)⌉² + 1)` (used in the proof of `thm:levelled-correct`). -/
example (lam L : ℕ) : 4096 * (L + logLam lam ^ 2 + 1) ≤ nuL lam L :=
  Nat.le_pow_clog (by norm_num) _

/-- Negative control: without the `+ 1`, `ν_0` at `λ = 0` would be `4096`, not `8192`. -/
example : 2 ^ Nat.clog 2 (4096 * (0 + logLam 0 ^ 2)) = 4096 ∧ nuL 0 0 ≠ 4096 := by
  norm_num [nuL, logLam]

/-! ### `SetupTests` -/

/-- Direct calculation at the exhibit and `λ = 0` (`v = 1`) gives failures of (1), (2), (4), (6)
and (8), and verifies (3) and (5). -/
example : ¬ SetupTests (9/2) 4 (3/5) 0 ∧
    ¬ (64 ≤ (params (9/2) 4 (3/5) 0).t) ∧
    ¬ ((params (9/2) 4 (3/5) 0).Kstar < 2 ^ ((params (9/2) 4 (3/5) 0).t - 1)) ∧
    (TransitionParams.crtProductBound (params (9/2) 4 (3/5) 0).t
      (params (9/2) 4 (3/5) 0).Kstar < (params (9/2) 4 (3/5) 0).Plist.prod ∧
      (params (9/2) 4 (3/5) 0).T < (params (9/2) 4 (3/5) 0).Rlist.prod) ∧
    ¬ ((params (9/2) 4 (3/5) 0).Rlist.length < (params (9/2) 4 (3/5) 0).nstar) ∧
    (∀ r ∈ (params (9/2) 4 (3/5) 0).Rlist,
      4 * (params (9/2) 4 (3/5) 0).t ≤ 2 * (params (9/2) 4 (3/5) 0).n r + 1) ∧
    ¬ ((params (9/2) 4 (3/5) 0).tau 3 < 1 / 8) ∧
    ¬ (((params (9/2) 4 (3/5) 0).Kstar : ℝ) / (Nstar (params (9/2) 4 (3/5) 0).t : ℝ) ^ 2 <
      1 / 8) := by
  have h6 : ¬ ((params (9/2) 4 (3/5) 0).tau 3 < 1 / 8) := by rw [tau0.1]; norm_num
  refine ⟨fun h => by have := h.t_ge; rw [t0] at this; norm_num at this, ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
  · rw [t0]; norm_num
  · rw [Kstar0, t0]; norm_num
  · rw [t0, Kstar0, Plist0, Rlist0, T0]; decide
  · rw [Rlist0, nstar0]; norm_num
  · intro r _
    have := n_pos (9/2) 4 (3/5) 0 r
    simp only [SchemeParams.n, nstar0, t0] at this ⊢
    omega
  · rw [Kstar0, t0]; norm_num [Nstar]

/-- At the exhibit and `λ = 2` (`v = 2`), tests (1) and (2) fail and tests (4) and (8) hold. -/
example : ¬ SetupTests (9/2) 4 (3/5) 2 ∧
    ¬ (64 ≤ (params (9/2) 4 (3/5) 2).t) ∧
    ¬ ((params (9/2) 4 (3/5) 2).Kstar < 2 ^ ((params (9/2) 4 (3/5) 2).t - 1)) ∧
    (params (9/2) 4 (3/5) 2).Rlist.length < (params (9/2) 4 (3/5) 2).nstar ∧
    ((params (9/2) 4 (3/5) 2).Kstar : ℝ) / (Nstar (params (9/2) 4 (3/5) 2).t : ℝ) ^ 2 < 1 / 8 := by
  refine ⟨fun h => by have := h.t_ge; rw [t2] at this; norm_num at this, ?_, ?_, ?_, ?_⟩
  · rw [t2]; norm_num
  · rw [Kstar2, t2]; norm_num
  · rw [Rlist2, nstar2]; norm_num
  · rw [Kstar2, t2]; norm_num [Nstar]

/-- At the exhibit and `λ = 7` (`v = 4`): tests (1) and (2) hold (`t = 256`). -/
example : 64 ≤ (params (9/2) 4 (3/5) 7).t ∧
    (params (9/2) 4 (3/5) 7).Kstar < 2 ^ ((params (9/2) 4 (3/5) 7).t - 1) := by
  have ht : (params (9/2) 4 (3/5) 7).t = 256 := by rw [t_eq]; norm_num [logLam]
  rw [Kstar_eq, ht]; norm_num

/-! ### `SetupTests` field by field (gate 1b external audit, group 1, finding G1-2)

The negative examples above are all refuted by test (1); they would survive a change of another
field (for instance `τ_r ≤ 1/8` in test (6), or test (7) reversed). The equivalence below pins every
field down against the paper's ten tests written out independently: the real divisions of tests (8)
and (10) cleared (`N_* > 0`, `2^{t²} > 0`), and `N_*`, `B_0`, `V`, `J` written as the paper defines
them. A positive instance is out of reach (see the module docstring). -/

/-- `SetupTests` projected to the independently written bounds, with divisions cleared. -/
theorem setupTests_iff (α θ δ' : ℚ) (lam : ℕ) :
    SetupTests α θ δ' lam ↔
      let P := params α θ δ' lam
      let V := ∑ r ∈ P.Rlist.toFinset, P.d r * (r - 1)
      let J := (dictionary P.toTransitionParams).card
      64 ≤ P.t ∧ P.Kstar < 2 ^ (P.t - 1) ∧
      2 ^ (4 * P.t * (4 * P.t + Nat.clog 2 (P.Kstar + 1))) < P.Plist.prod ∧ P.T < P.Rlist.prod ∧
      P.Rlist.length < P.nstar ∧
      (∀ r ∈ P.Rlist, 4 * P.t ≤ 2 * P.n r + 1) ∧
      (∀ r ∈ P.Rlist, P.tau r < 1 / 8) ∧
      (∑ r ∈ P.Rlist.toFinset, P.g r * Nat.clog 2 ((3 * P.d r * (r - 1)) ⌈/⌉ P.g r)) ≤ logLam lam ∧
      8 * P.Kstar < (2 ^ (2 * P.t - 2)) ^ 2 ∧
      P.Kstar < 2 ^ (2 * P.t - 2) ∧
      (P.Gamma + 1) * Nat.clog 2 (16 * (P.Kstar + 4) + 1) +
        Nat.clog 2 (J + P.Kstar ^ 2 + 2) + 6 ≤ 2 * P.t - 2 ∧
      4096 * (3 * P.H * P.Kstar * V) < 2 ^ (P.t ^ 2) := by
  have hV : numVars (params α θ δ' lam).toTransitionParams =
      ∑ r ∈ (params α θ δ' lam).Rlist.toFinset, (params α θ δ' lam).d r * (r - 1) := by
    rw [numVars_eq]; rfl
  have hN : (0 : ℝ) < (Nstar (params α θ δ' lam).t : ℝ) ^ 2 := by
    have : 0 < Nstar (params α θ δ' lam).t := by unfold Nstar; positivity
    positivity
  have h8 : ∀ K N : ℕ, (0 : ℝ) < (N : ℝ) ^ 2 →
      ((K : ℝ) / (N : ℝ) ^ 2 < 1 / 8 ↔ 8 * K < N ^ 2) := by
    intro K N hN
    rw [div_lt_iff₀ hN, ← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h10 : ∀ X t : ℕ, ((X : ℝ) / 2 ^ t < 1 / 4096 ↔ 4096 * X < 2 ^ t) := by
    intro X t
    rw [div_lt_iff₀ (by positivity), ← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨h.t_ge, h.Kstar_lt, h.P_prod, h.R_prod, h.R_card, h.four_t_le, h.tau_lt,
      h.dictionary_budget, (h8 _ _ hN).1 h.Kstar_div, h.Kstar_lt_Nstar, h.precision, ?_⟩
    rw [← hV]
    exact (h10 _ _).1 (by exact_mod_cast h.sampler_caps)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hbudget, h9, h10', h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, hbudget, (h8 _ _ hN).2 h9, h10', h11, ?_⟩
    rw [← hV] at h12
    exact_mod_cast (h10 _ _).2 h12

theorem toTransitionParams_g (p : SchemeParams) : p.toTransitionParams.g = p.g := rfl

/-- The setup test budgets the joint slot and derived draws with the factor three. -/
theorem sampler_budget (α θ δ' : ℚ) (lam : ℕ) (h : SetupTests α θ δ' lam) :
    let p := params α θ δ' lam
    (3 * p.H * p.Kstar * numVars p.toTransitionParams : ℝ) / 2 ^ (p.t ^ 2) < 1 / 4096 := by
  with_reducible exact h.sampler_caps

/-- At `d = 13`, `g = 9` the ratio is `78/9`; its logarithm rounds up to four. -/
example : ({toy with Rlist := [3], nstar := 3, w := fun _ => 9}).dictionaryLogBound = 36 := by
  decide

/-- The first field alone exceeds the budget at the exhibit, `λ = 0`. -/
theorem not_g_log0 : ¬ ((params (9/2) 4 (3/5) 0).dictionaryLogBound ≤ logLam 0) := by
  intro h
  have hterm := Finset.single_le_sum (f := fun r =>
    (params (9/2) 4 (3/5) 0).g r * Nat.clog 2
      ((3 * (params (9/2) 4 (3/5) 0).d r * (r - 1)) ⌈/⌉ (params (9/2) 4 (3/5) 0).g r))
    (fun r _ => Nat.zero_le _) (a := 3)
    (show 3 ∈ (params (9/2) 4 (3/5) 0).toTransitionParams.R by
      change 3 ∈ (params (9/2) 4 (3/5) 0).Rlist.toFinset
      rw [Rlist0]; decide)
  change _ ≤ (params (9/2) 4 (3/5) 0).dictionaryLogBound at hterm
  have h' := hterm.trans h
  rw [g0, SchemeParams.d, n0] at h'
  exact (by decide : ¬ (9 * Nat.clog 2 ((3 * (4 * (2 + ([3, 5, 7, 11, 13, 17] : List ℕ).idxOf 3) + 1) *
    (3 - 1)) ⌈/⌉ 9) ≤ logLam 0)) h'

theorem nstar2_any (θ δ' : ℚ) : (params (9/2) θ δ' 2).nstar = 64 := by
  rw [nstar_eq, show ((logLam 2 : ℕ) : ℝ) = 2 by norm_num [logLam], ceil_two_rpow]; norm_num

theorem rpow_64 : ((64 : ℕ) : ℝ) ^ (-((2/3 : ℚ) : ℝ)) = 2 ^ (-4 : ℤ) ∧
    ((64 : ℕ) : ℝ) ^ (-((5/6 : ℚ) : ℝ)) = 2 ^ (-5 : ℤ) := by
  have e : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ ((6 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
  constructor
  · rw [e, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]; norm_num
  · rw [e, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]; norm_num

/-- An exact rate of `1/8` fails the setup comparison, while `1/16` passes it. -/
theorem tau_boundary : (params (9/2) 4 (2/3) 2).tau 3 = 1 / 8 ∧
    ¬ ((params (9/2) 4 (2/3) 2).tau 3 < 1 / 8) ∧
    (params (9/2) 4 (5/6) 2).tau 3 = 1 / 16 ∧ (params (9/2) 4 (5/6) 2).tau 3 < 1 / 8 := by
  have h1 : (params (9/2) 4 (2/3) 2).tau 3 = (2 : ℝ) ^ (-3 : ℤ) :=
    tau_eq_of_bounds _ _ _ _ _ 64 (-3) (by rw [n_three, nstar2_any])
      (by rw [rpow_64.1]; norm_num) (by rw [rpow_64.1]; norm_num)
  have h2 : (params (9/2) 4 (5/6) 2).tau 3 = (2 : ℝ) ^ (-4 : ℤ) :=
    tau_eq_of_bounds _ _ _ _ _ 64 (-4) (by rw [n_three, nstar2_any])
      (by rw [rpow_64.2]; norm_num) (by rw [rpow_64.2]; norm_num)
  rw [h1, h2]; norm_num

/-! ### Transcription checks for admissibility, asymptotics and the prime searches -/

/-- The dictionary bound holds for every input. The tested conclusions include a strict cap on
the CRT primes and both inequalities relating `J`, `2^v` and `2(λ + 2)`. -/
theorem lem_admissible_iff : Statements.lem_admissible ↔
    ∀ (α θ δ' : ℚ) (lam : ℕ),
      let p := params α θ δ' lam
      let π := p.toTransitionParams
      let J := numMonomials π
      let v := logLam lam
      J ≤ 2 ^ (∑ r ∈ π.R, p.g r * Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r)) ∧
      (SetupTests α θ δ' lam →
        π.Admissible ∧ (∀ P ∈ π.P, P < p.Kstar) ∧ J ≤ 2 ^ v ∧ 2 ^ v < 2 * (lam + 2)) :=
  Iff.rfl

/-- The parameter orders and ratios use bounds uniform in `r`. Test (5) holds at every input, and
`t ≥ 64` implies both product inequalities of test (3). -/
theorem lem_param_asymptotics_iff : Statements.lem_param_asymptotics ↔
    ∀ (εD δ εL : ℝ) (α θ δ' : ℚ), IsTemplate εD δ εL α θ δ' →
      let p := params α θ δ'
      let v : ℕ → ℝ := fun lam => logLam lam
      let logv : ℕ → ℝ := fun lam => Real.logb 2 (v lam)
      let e : ℝ := (α : ℝ) * (1 - (δ' : ℝ))
      -- (a)
      ((fun lam => ((p lam).t : ℝ)) =Θ[atTop] fun lam => v lam ^ (θ : ℝ)) ∧
      (∃ C : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist, (r : ℝ) ≤ C * logv lam) ∧
      ((fun lam => ((p lam).Rlist.length : ℝ)) =O[atTop] logv) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist,
        c * v lam ^ (α : ℝ) ≤ ((p lam).n r : ℝ) ∧ ((p lam).n r : ℝ) ≤ C * v lam ^ (α : ℝ)) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist,
        c * v lam ^ e ≤ ((p lam).d r : ℝ) * (p lam).tau r ∧
        ((p lam).d r : ℝ) * (p lam).tau r ≤ C * v lam ^ e) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist,
        c * v lam ^ e ≤ ((p lam).w r : ℝ) ∧ ((p lam).w r : ℝ) ≤ C * v lam ^ e) ∧
      ((fun lam => (numVars (p lam).toTransitionParams : ℝ)) =O[atTop]
        fun lam => v lam ^ (α : ℝ) * logv lam ^ 2) ∧
      (∃ C : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist,
        let bound := C * v lam ^ (e / 2) * logv lam ^ ((3 : ℝ) / 2)
        ((p lam).W r : ℝ) ≤ bound ∧ ((p lam).g r : ℝ) ≤ bound) ∧
      ((fun lam => ((((p lam).Gamma + 1) * Nat.clog 2 (16 * ((p lam).Kstar + 4) + 1) : ℕ) : ℝ))
        =O[atTop] fun lam => logv lam ^ 4) ∧
      -- (b)
      (∀ lam, ∀ r ∈ (p lam).Rlist, 4 * (p lam).t ≤ 2 * (p lam).n r + 1) ∧
      (∀ lam, 64 ≤ (p lam).t →
        2 ^ (4 * (p lam).t * (4 * (p lam).t + Nat.clog 2 ((p lam).Kstar + 1))) < (p lam).Plist.prod) ∧
      (∀ lam, 64 ≤ (p lam).t → (p lam).T < (p lam).Rlist.prod) ∧
      (∀ᶠ lam in atTop, SetupTests α θ δ' lam) ∧
      -- (c)
      Tendsto (fun lam => (2 * ((p lam).t : ℝ) - 2) ^ εD / v lam) atTop atTop ∧
      (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist, M ≤ ((p lam).n r : ℝ) ^ εL / v lam) ∧
      (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist, M ≤ ((p lam).n r : ℝ) / v lam) ∧
      (∀ M : ℝ, ∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist,
        M ≤ ((p lam).d r : ℝ) * (p lam).tau r / v lam) ∧
      (∀ᶠ lam in atTop, ∀ r ∈ (p lam).Rlist, (r : ℝ) ≤ Real.logb 2 ((p lam).n r) ^ 2) :=
  Iff.rfl

/-- The prime-count interval, both product bounds and the strict bound `65 log₂ T` hold under
the inclusive threshold `t ≥ 64`. The list products give test (3) in the form used by `SetupTests`. -/
theorem lem_prime_counts_iff : Statements.lem_prime_counts ↔
    (∀ t : ℕ, 64 ≤ t →
      (2 ^ (t - 1) : ℝ) / (2 * (t : ℝ)) <
        (((Finset.Ico (2 ^ (t - 1)) (2 ^ t)).filter Nat.Prime).card : ℝ)) ∧
    ∀ (α θ δ' : ℚ) (lam : ℕ),
      let p := params α θ δ' lam
      let π := p.toTransitionParams
      let Qmin := 2 ^ (4 * p.t * (4 * p.t + Nat.clog 2 (p.Kstar + 1)))
      64 ≤ p.t →
        ((Qmin < ∏ P ∈ π.P, P) ∧ π.P.card < p.Kstar ∧ (∀ P ∈ π.P, P < p.Kstar)) ∧
        ((p.T < ∏ r ∈ π.R, r) ∧ (∀ r ∈ π.R, (r : ℝ) < 65 * Real.logb 2 p.T)) ∧
        (Qmin < p.Plist.prod ∧ p.T < p.Rlist.prod) :=
  Iff.rfl

/-- At `t = 64`, the first ten odd primes are exactly `ℛ` and satisfy both conclusions of
`lem:prime-counts`(c). Computing only this prefix suffices. -/
theorem prime_counts_at_t64 (δ' : ℚ) :
    let p := params 1 1 δ' (2 ^ 64 - 2)
    p.t = 64 ∧ p.Rlist = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] ∧
    (p.T < ∏ r ∈ p.toTransitionParams.R, r) ∧
    (∀ r ∈ p.toTransitionParams.R, (r : ℝ) < 65 * Real.logb 2 p.T) := by
  intro p
  have ht : p.t = 64 := by
    rw [t_eq, logLam_two_pow_sub_two 64 (by decide)]
    simp
  have hT : p.T = 2 ^ 33 - 512 := by
    rw [T_eq, y_eq, ht]
    decide
  have hy' : p.y' = 2 ^ 21 := by
    rw [y'_eq, hT]
    decide
  have hlist : p.Rlist = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
    change takeUntilProductExceeds p.T
      ((List.range' 3 (2 * p.y' - 3)).filter fun r => r.Prime ∧ r ≠ 2) = _
    rw [hy', hT, show 2 * 2 ^ 21 - 3 = 29 + 4194272 by decide,
      ← List.range'_append_1, List.filter_append,
      show (List.range' 3 29).filter (fun r => decide (r.Prime ∧ r ≠ 2)) =
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] by decide]
    generalize List.filter _ (List.range' _ 4194272) = rest
    simp (disch := norm_num) only [takeUntilProductExceeds, List.cons_append, List.nil_append,
      go_cons_of_le, go_of_lt]
  refine ⟨ht, hlist, ?_, ?_⟩
  · change p.T < ∏ r ∈ p.Rlist.toFinset, r
    rw [hT, hlist]
    decide
  · intro r hr
    change r ∈ p.Rlist.toFinset at hr
    rw [hlist] at hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hr31 : (r : ℝ) ≤ 31 := by exact_mod_cast (show r ≤ 31 by omega)
    have hlog : (32 : ℝ) < Real.logb 2 (p.T : ℝ) := by
      rw [hT]
      calc
        (32 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (32 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        _ < _ := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    linarith

/-! ### `lem:samplers`(c): every `r ∈ ℛ` is below `2^t` (`252fd8d2`) -/

/-- Every element of `ℛ` is below `2𝗒'`, the end of the search range of `def:params`(3). -/
theorem Rlist_lt_two_y' (α θ δ' : ℚ) (lam r : ℕ) (hr : r ∈ (params α θ δ' lam).Rlist) :
    r < 2 * (params α θ δ' lam).y' := by
  rw [Rlist_eq] at hr
  have h := (takeUntilProductExceeds_prefix _ _).subset hr
  rw [List.mem_filter, List.mem_range'_1] at h
  omega

/-- `128 (4t + 87)² ≤ 2^{t-1}` for `t ≥ 64`. -/
theorem rcap_bound (t : ℕ) (ht : 64 ≤ t) : 128 * (4 * t + 87) ^ 2 ≤ 2 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [e]
    nlinarith

/-- **The clause added to `lem:samplers`(c) at `252fd8d2`, proved**: for `t ≥ 64`, every `r ∈ ℛ` is
less than `2^t`. Every `r ∈ ℛ` is below `2𝗒'`, and `𝗒' = 2^{⌈log(128(64 + ⌈log(T+2)⌉)²)⌉}` with
`⌈log(T+2)⌉ ≤ 4t + 23` from `T = 4t(2y-2)` and `y ≤ 2^(12+2t)`, so `2𝗒' ≤ 2^t` once
`128(4t+87)² ≤ 2^{t-1}`. The paper's proof uses `r < 65 log T` from `lem:prime-counts`(c). -/
theorem Rlist_lt_two_pow_t (α θ δ' : ℚ) (lam : ℕ) (ht : 64 ≤ (params α θ δ' lam).t) :
    ∀ r ∈ (params α θ δ' lam).Rlist, r < 2 ^ (params α θ δ' lam).t := by
  intro r hr
  have h1 := Rlist_lt_two_y' α θ δ' lam r hr
  have ht1 : 1 ≤ (params α θ δ' lam).t := by omega
  let t := (params α θ δ' lam).t
  have ht_pow : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  have hy0 : (params α θ δ' lam).y ≤ 2 ^ (12 + 2 * t) := by
    rw [y_eq]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.clog_le_iff_le_pow (by decide)]
    calc 4096 * t ^ 2 ≤ 4096 * (2 ^ t) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_pow 2)
      _ = 2 ^ (12 + 2 * t) := by
        rw [pow_add, Nat.mul_comm 2 t, pow_mul, show (2 : ℕ) ^ 12 = 4096 by decide]
  have hT : Nat.clog 2 ((params α θ δ' lam).T + 2) ≤ 4 * t + 23 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num), T_eq]
    have ht2 : 2 ≤ 4 * t * (2 * 2 ^ (12 + 2 * t)) := by
      have hp := Nat.two_pow_pos (12 + 2 * t)
      nlinarith
    calc 4 * t * (2 * (params α θ δ' lam).y - 2) + 2
        ≤ 2 * (4 * t * (2 * 2 ^ (12 + 2 * t))) := by
          have h := Nat.mul_le_mul_left (4 * t) (show
              2 * (params α θ δ' lam).y - 2 ≤ 2 * 2 ^ (12 + 2 * t) by omega)
          omega
      _ ≤ 2 * (4 * 2 ^ t * (2 * 2 ^ (12 + 2 * t))) := by gcongr
      _ = 2 ^ (16 + 3 * t) := by
        rw [show 16 + 3 * t = 1 + (2 + t) + (1 + (12 + 2 * t)) by omega,
          pow_add 2 (1 + (2 + t)), pow_add 2 1 (2 + t), pow_add 2 2 t, pow_add 2 1]
        ring
      _ ≤ 2 ^ (4 * t + 23) := Nat.pow_le_pow_right (by decide) (by omega)
  have hy : (params α θ δ' lam).y' ≤ 2 ^ ((params α θ δ' lam).t - 1) := by
    rw [y'_eq]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc 128 * (64 + Nat.clog 2 ((params α θ δ' lam).T + 2)) ^ 2
        ≤ 128 * (4 * (params α θ δ' lam).t + 87) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ 2 ^ ((params α θ δ' lam).t - 1) := rcap_bound _ ht
  calc r < 2 * (params α θ δ' lam).y' := h1
    _ ≤ 2 * 2 ^ ((params α θ δ' lam).t - 1) := by omega
    _ = 2 ^ (params α θ δ' lam).t := by
      rw [← pow_succ']; congr 1; omega

/-- **Negative control: the clause needs `t ≥ 64`** (or some bound): at the exhibit and `λ = 0`,
`t = 1` and `3 ∈ ℛ`, and `3 ≥ 2^1`. -/
theorem not_Rlist_lt_two_pow_t0 :
    ¬ ∀ r ∈ (params (9/2) 4 (3/5) 0).Rlist, r < 2 ^ (params (9/2) 4 (3/5) 0).t := by
  intro h
  have := h 3 (by rw [Rlist0]; decide)
  rw [t0] at this
  omega

end LevelledHE.Sanity.Params

end
