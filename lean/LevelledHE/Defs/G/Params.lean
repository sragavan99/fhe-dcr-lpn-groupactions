module

public import LevelledHE.Defs.P2.Params
public import Mathlib.Data.Nat.Sqrt

/-! # The two grids and the parameters of the third version's Part II -/

@[expose] public section

namespace LevelledHE.G

/-- The first prime at or above `lower`, by trial division. The interval from `start` to
`2 * start` contains a prime by Bertrand's postulate. -/
def nextPrime (lower : ℕ) : ℕ :=
  let start := max 2 lower
  let primeByTrial (n : ℕ) := (List.range' 2 (n - 2)).all fun d => n % d != 0
  ((List.range' start (start + 1)).find? primeByTrial).getD start

/-- The shortest prefix of the increasing primes whose product reaches `threshold`.
There are at most `⌈log₂ threshold⌉` factors, since every factor is at least two. -/
def crtPrimes (threshold : ℕ) : List ℕ :=
  go (Nat.clog 2 threshold) 2 1
where
  go : ℕ → ℕ → ℕ → List ℕ
    | 0, _, _ => []
    | fuel + 1, lower, product =>
        if threshold ≤ product then []
        else
          let prime := nextPrime lower
          prime :: go fuel (prime + 1) (product * prime)

/-- Least integral square root rounded upwards. -/
def ceilSqrt (n : ℕ) : ℕ :=
  let s := n.sqrt
  if s * s < n then s + 1 else s

/-- The first and second grids and the polynomial and dictionary parameters at bit length `b`.
They are defined at any bit length, as used by `lem:g-sizes`. -/
structure Grid where
  b : ℕ

namespace Grid

variable (p : Grid)

/-- The increasingly ordered primes of the first grid. -/
def primes : List ℕ := crtPrimes (2 ^ 14 * p.b)

/-- The number of primes of the first grid. -/
def r : ℕ := p.primes.length

/-- The product of the primes of the first grid. -/
def Q : ℕ := p.primes.prod

/-- One prime, with zero-based indexing in its public order. -/
def prime (k : Fin p.r) : ℕ := p.primes[k.val]'k.isLt

/-- The largest prime of the first grid. The grid is nonempty for positive bit lengths. -/
def lastPrime : ℕ := p.primes.getLastD 0

/-- The inverse of `Q / p_k` modulo `p_k`, sought among the least nonnegative residues. -/
def crtWeight (k : Fin p.r) : ℕ :=
  let prime := p.prime k
  ((List.range prime).find? fun x => (p.Q / prime * x) % prime == 1).getD 0

/-- `log₂ U`, the least `k` with `2^(2k) ≥ 4096² r`. -/
def uBits : ℕ := (Nat.clog 2 (2 ^ 24 * p.r) + 1) / 2

/-- The least power of two at least `4096 * √r`. -/
def U : ℕ := 2 ^ p.uBits

/-- The number of votes per majority. -/
def c (_ : Grid) : ℕ := 201

/-- The number of formal bits in one gate. -/
def W : ℕ := 2 * p.c * p.r * p.uBits

/-- The precision used in the gate polynomial. -/
def E : ℕ := p.W + Nat.clog 2 (p.c * p.U + 1) + 20

/-- The binary ceiling logarithm of `b + 1`. -/
def j : ℕ := Nat.clog 2 (p.b + 1)

/-- The recurrence `g₀ = 0` and `gᵢ₊₁ = gᵢ + 2 p_r (E+1+gᵢ j)`. -/
def degree : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
      let previous := degree i
      previous + 2 * p.lastPrime * (p.E + 1 + previous * p.j)

/-- The exponent `κ_i` for `i ≥ 1`. -/
def kappa (i : ℕ) : ℕ := p.E + 1 + p.degree (i - 1) * p.j

/-- The degree bound of the gate polynomial. -/
def g : ℕ := p.degree (p.c * p.U)

/-- The dictionary of subsets of the bit indices with size at most `g`. -/
def dictionary : Finset (Finset (Fin p.b)) := P2.monomialDictionary p.b p.g

/-- The dictionary in the size-then-lexicographic order of `def:g-params`. -/
def dictionaryList : List (Finset (Fin p.b)) := P2.monomialDictionaryList p.b p.g

/-- The dictionary size computed by binomial coefficients. -/
def J : ℕ := ∑ i ∈ Finset.range (min p.b p.g + 1), p.b.choose i

end Grid

/-- `def:g-params`, paper-v3 g_setup.tex at 42f397fa. The bit length and lane counts are
functions of `lam`, independent of the hardness exponent and the levelled depth bound. -/
structure Params where
  lam : ℕ

/-- Parameters at security parameter `lam`. -/
def params (lam : ℕ) : Params := ⟨lam⟩

namespace Params

variable (p : Params)

/-- `⌈log₂ (λ+2)⌉`. -/
abbrev v : ℕ := logLam p.lam

/-- `G = ⌈log₂ v⌉` in `def:g-params`. -/
def e : ℕ := Nat.clog 2 p.v

/-- The bit length of the action group. -/
def b : ℕ := 2 ^ (p.e * max 4 (ceilSqrt p.e)) + 8

/-- The grids and dictionary at the action group's bit length. -/
def grid : Grid := ⟨p.b⟩

abbrev primes := p.grid.primes
abbrev r := p.grid.r
abbrev Q := p.grid.Q
abbrev prime := p.grid.prime
abbrev lastPrime := p.grid.lastPrime
abbrev crtWeight := p.grid.crtWeight
abbrev uBits := p.grid.uBits
abbrev U := p.grid.U
abbrev c := p.grid.c
abbrev W := p.grid.W
abbrev E := p.grid.E
abbrev j := p.grid.j
abbrev degree := p.grid.degree
abbrev kappa := p.grid.kappa
abbrev g := p.grid.g
abbrev dictionary := p.grid.dictionary
abbrev dictionaryList := p.grid.dictionaryList
abbrev J := p.grid.J

/-- The number of delivered lanes. -/
def nu : ℕ := 2 ^ Nat.clog 2 (2 ^ 16 * (p.v ^ 2 + 1))

/-- The number of internal lanes for a circuit with the given node or gate count. -/
def nuIn (nodes : ℕ) : ℕ := 2 ^ Nat.clog 2 (2 ^ 16 * (p.v ^ 2 + 1 + Nat.clog 2 (nodes + 2)))

end Params
end LevelledHE.G
