module

public import LevelledHE.Defs.Template
public import LevelledHE.Defs.Gates
public import LevelledHE.Defs.AppCircuit
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

/-!
# Parameters and setup tests

`def:params` and `def:setup-tests`, paper-v2 p1_levelled.tex at f8b6d4a6. Parameters use the
template `(α, θ, δ')` and `v = ⌈log₂(λ+2)⌉`. The internal lane count `ν_L` also takes the depth
bound `L`. Natural ceiling logarithms use `Nat.clog 2`. The least integral power of two at least
a positive real `x` uses the integer exponent `⌈log₂ x⌉`. The two prime searches use
`takeUntilProductExceeds` on increasing prime lists.
-/

@[expose] public section

namespace LevelledHE

/-- `⌈log(λ + 2)⌉`. -/
def logLam (lam : ℕ) : ℕ := Nat.clog 2 (lam + 2)

/-- The shortest prefix of `l` whose product exceeds `B`, or all of `l` if none does ("taken in
increasing order until their product exceeds `B` (all of them if it never does)"). -/
def takeUntilProductExceeds (B : ℕ) : List ℕ → List ℕ :=
  go 1
where
  /-- The prefix, with the product so far. -/
  go (acc : ℕ) : List ℕ → List ℕ
    | [] => []
    | p :: ps => if B < acc then [] else p :: go (acc * p) ps

/-- **The parameters at a template `(α, θ, δ')` and at `λ`** (`def:params`). -/
structure SchemeParams where
  /-- (1) `t = ⌈⌈log(λ+2)⌉^θ⌉`. -/
  t : ℕ
  /-- (2) `K_* = 2^14 t²`. -/
  Kstar : ℕ
  /-- (2) `𝗒 = 2^{⌈log(4096 t²)⌉}`. -/
  y : ℕ
  /-- (2) The CRT primes `𝒫`, in increasing order. -/
  Plist : List ℕ
  /-- (3) `T = 4t(2y - 2)`. -/
  T : ℕ
  /-- (3) `𝗒' = 2^{⌈log(128(64 + ⌈log(T+2)⌉)²)⌉}`. -/
  y' : ℕ
  /-- (3) The small primes `ℛ`, in increasing order. -/
  Rlist : List ℕ
  /-- (4) `n_* = 2^{⌈log(2⌈⌈log(λ+2)⌉^α⌉)⌉}`. -/
  nstar : ℕ
  /-- (4) The rates `τ_r` (a real number for each prime; read on `ℛ`). -/
  tau : ℕ → ℝ
  /-- (4) The weight caps `w_r` (read on `ℛ`). -/
  w : ℕ → ℕ
  /-- (5) `Γ`. -/
  Gamma : ℕ
  /-- (5) `H`. -/
  H : ℕ
  /-- (6) `Ξ = 2^14 H K_* |ℛ|`. -/
  Xi : ℕ
  /-- (6) The half-widths `W_r` (read on `ℛ`). -/
  W : ℕ → ℕ
  /-- (7) The number of delivered lanes `ν`. -/
  nu : ℕ

namespace SchemeParams

/-- (4) The LPN dimension `n_r = n_* + i` of the `i`-th smallest prime `r` of `ℛ` (from `i = 0`). -/
def n (p : SchemeParams) (r : ℕ) : ℕ := p.nstar + p.Rlist.idxOf r

/-- (4) The mask width `d_r = 4 n_r + 1`. -/
def d (p : SchemeParams) (r : ℕ) : ℕ := 4 * p.n r + 1

/-- The transition parameters (`def:transition-params`) of the scheme's parameters. -/
def toTransitionParams (p : SchemeParams) : TransitionParams where
  t := p.t
  Kstar := p.Kstar
  T := p.T
  w := p.w
  P := p.Plist.toFinset
  R := p.Rlist.toFinset
  d := p.d
  W := p.W

/-- (6) The dictionary degree cap `g_r = min(4W_r, w_r, d_r)`. -/
def g (p : SchemeParams) (r : ℕ) : ℕ := p.toTransitionParams.g r

/-- The bound on `log J` in test (7) of `def:setup-tests`, with `A = 3d_r(r - 1)`.
Since `A/g_r ≥ 1` on the searched odd primes, `⌈log₂(A/g_r)⌉ = Nat.clog 2 ⌈A/g_r⌉`. -/
def dictionaryLogBound (p : SchemeParams) : ℕ :=
  ∑ r ∈ p.toTransitionParams.R, p.g r * Nat.clog 2 ((3 * p.d r * (r - 1)) ⌈/⌉ p.g r)

end SchemeParams

/-- **The parameters at the template `(α, θ, δ')` and at `λ`**, `def:params`,
paper-v2 p1_levelled.tex at f8b6d4a6.
The internal lane count is `nuL`. -/
noncomputable def params (α θ δ' : ℚ) (lam : ℕ) : SchemeParams :=
  let v := logLam lam
  let t := ⌈(v : ℝ) ^ (θ : ℝ)⌉₊
  let Kstar := 2 ^ 14 * t ^ 2
  let y := 2 ^ Nat.clog 2 (4096 * t ^ 2)
  let Plist := takeUntilProductExceeds (TransitionParams.crtProductBound t Kstar)
    ((List.range' y y).filter Nat.Prime)
  let T := 4 * t * (2 * y - 2)
  let y' := 2 ^ Nat.clog 2 (128 * (64 + Nat.clog 2 (T + 2)) ^ 2)
  let Rlist := takeUntilProductExceeds T
    ((List.range' 3 (2 * y' - 3)).filter fun r => r.Prime ∧ r ≠ 2)
  let nstar := 2 ^ Nat.clog 2 (2 * ⌈(v : ℝ) ^ (α : ℝ)⌉₊)
  let n := fun r => nstar + Rlist.idxOf r
  let d := fun r => 4 * n r + 1
  let tau : ℕ → ℝ := fun r =>
    (2 : ℝ) ^ ⌈Real.logb 2 ((r : ℝ) / ((r : ℝ) - 1) * (n r : ℝ) ^ (-(δ' : ℝ)))⌉
  let w : ℕ → ℕ := fun r => ⌈2 * (d r : ℝ) * tau r * (1 - 1 / (r : ℝ))⌉₊
  let Gamma := paramΓ t
  let H := paramH t
  let Xi := 2 ^ 14 * H * Kstar * Rlist.length
  let W : ℕ → ℕ := fun r =>
    (r - 1) / 2 + r * ⌈Real.sqrt ((7 : ℝ) / 20 * w r * Nat.clog 2 Xi)⌉₊
  let nu := 2 ^ Nat.clog 2 (4096 * (v ^ 2 + 1))
  { t := t, Kstar := Kstar, y := y, Plist := Plist, T := T, y' := y', Rlist := Rlist,
    nstar := nstar, tau := tau, w := w, Gamma := Gamma, H := H, Xi := Xi, W := W,
    nu := nu }

/-- (7) **The number of internal lanes** `ν_L = 2^{⌈log(4096(L + ⌈log(λ+2)⌉² + 1))⌉}`. -/
def nuL (lam L : ℕ) : ℕ := 2 ^ Nat.clog 2 (4096 * (L + logLam lam ^ 2 + 1))

/-- **The setup tests at `λ`**, `def:setup-tests`, paper-v2 p1_levelled.tex at f8b6d4a6.
`V` and `J` are `numVars` and `numMonomials` of the transition parameters. -/
structure SetupTests (α θ δ' : ℚ) (lam : ℕ) : Prop where
  /-- (1) `t ≥ 64`. -/
  t_ge : 64 ≤ (params α θ δ' lam).t
  /-- (2) `K_* < 2^(t-1)`. -/
  Kstar_lt : (params α θ δ' lam).Kstar < 2 ^ ((params α θ δ' lam).t - 1)
  /-- (3) The product of the primes of `𝒫` exceeds `2^{4t(4t + ⌈log₂(K_* + 1)⌉)}`. -/
  P_prod :
    let p := params α θ δ' lam
    TransitionParams.crtProductBound p.t p.Kstar < p.Plist.prod
  /-- (3) The product of the primes of `ℛ` exceeds `T`. -/
  R_prod : (params α θ δ' lam).T < (params α θ δ' lam).Rlist.prod
  /-- (4) `|ℛ| < n_*`. -/
  R_card : (params α θ δ' lam).Rlist.length < (params α θ δ' lam).nstar
  /-- (5) `4t ≤ 2n_r + 1` for every `r ∈ ℛ`. -/
  four_t_le : ∀ r ∈ (params α θ δ' lam).Rlist,
    4 * (params α θ δ' lam).t ≤ 2 * (params α θ δ' lam).n r + 1
  /-- (6) `τ_r < 1/8` for every `r ∈ ℛ`. -/
  tau_lt : ∀ r ∈ (params α θ δ' lam).Rlist, (params α θ δ' lam).tau r < 1 / 8
  /-- (7) `Σ_{r∈ℛ} g_r ⌈log₂(3d_r(r-1)/g_r)⌉ ≤ v`. -/
  dictionary_budget : (params α θ δ' lam).dictionaryLogBound ≤ logLam lam
  /-- (8) `K_*/N_*² < 1/8`. -/
  Kstar_div : ((params α θ δ' lam).Kstar : ℝ) / (Nstar (params α θ δ' lam).t : ℝ) ^ 2 < 1 / 8
  /-- (9) `K_* < N_*`. -/
  Kstar_lt_Nstar : (params α θ δ' lam).Kstar < Nstar (params α θ δ' lam).t
  /-- (9) `(Γ+1)⌈log(B₀+1)⌉ + ⌈log(J + K_*² + 2)⌉ + 6 ≤ 2t - 2`. -/
  precision : ((params α θ δ' lam).Gamma + 1) *
      Nat.clog 2 (B0 (params α θ δ' lam).toTransitionParams + 1) +
      Nat.clog 2 (numMonomials (params α θ δ' lam).toTransitionParams +
        (params α θ δ' lam).Kstar ^ 2 + 2) + 6 ≤ 2 * (params α θ δ' lam).t - 2
  /-- (10) `3 H K_* V 2^{-t²} < 1/4096`. -/
  sampler_caps :
    let p := params α θ δ' lam
    (3 * p.H * p.Kstar * numVars p.toTransitionParams : ℝ) / 2 ^ (p.t ^ 2) < 1 / 4096

end LevelledHE

end
