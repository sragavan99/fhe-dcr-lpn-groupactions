module

public import LevelledHE.Defs.Assumptions
public import LevelledHE.Defs.SE.PrimeSampler
public import Mathlib.Data.Nat.NthRoot.Defs

@[expose] public section

namespace LevelledHE.SE

open Cslib.Probability

/-- The prime length of the entry, using the integer cube root of the squared exponent length. -/
def seT (ell : ℕ) : ℕ := max 3 (Nat.nthRoot 3 (ell ^ 2) ^ 4)

/-- Uniform on `[0,m)`, with the point mass at zero for an empty range. -/
noncomputable def uniformRange (m : ℕ) : PMF ℕ :=
  if h : (Finset.range m).Nonempty then PMF.uniformOfFinset (Finset.range m) h else PMF.pure 0

/-- The joint exact law of the modulus `N` and the base seed `γ`. The modulus is
the product of the ordered factors conditioned on two successes and distinctness.
At a length with no possible distinct successful draw, use the placeholder `(0, 1)`;
the exact assumption's laws are used on the sampler's set of lengths. -/
noncomputable def exactSetupLaw (P : PrimeSampler) (t : ℕ) : PMF (ℕ × ℕ) :=
  (P.modulusLaw t).bind fun
    | none => PMF.pure (0, 1)
    | some (p, q) =>
      let N := p * q
      if h : 0 < N then
        letI : NeZero (N ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt h)⟩
        (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map fun γ : (ZMod (N ^ 2))ˣ =>
          (N, (γ : ZMod (N ^ 2)).val)
      else PMF.pure (0, 1)

/-- Compute `g = [γ^(2N)]_(N²)` from the unit seed. -/
def baseFromSeed (N gamma : ℕ) : ℕ :=
  ((gamma : ZMod (N ^ 2)) ^ (2 * N)).val

/-- The public power `h = [g^x]_(N²)`. -/
def publicPower (N g x : ℕ) : ℕ := ((g : ZMod (N ^ 2)) ^ x).val

/-- The common hidden setup `(N,g,x)` of the exact games. -/
noncomputable def seddhSetup (P : PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ) : PMF (ℕ × ℕ × ℕ) :=
  (exactSetupLaw P (tOf ell)).bind fun (N, gamma) =>
    (uniformRange (2 ^ ell)).map fun x => (N, baseFromSeed N gamma, x)

/-- The real pair for the given long exponent. -/
def seddhRealPairAt (N g x rho : ℕ) : ℕ × ℕ :=
  (publicPower N g rho, publicPower N g (x * rho))

/-- The random pair for the given two long exponents and message residue. -/
def seddhRandomPairAt (N g rhoPrime s a : ℕ) : ℕ × ℕ :=
  (publicPower N g rhoPrime, ((g : ZMod (N ^ 2)) ^ s * (1 + (N : ZMod (N ^ 2))) ^ a).val)

/-- The real challenge, drawing `ρ` uniformly from the literal interval `[0,N²)`. -/
noncomputable def seddhRealPair (N g x : ℕ) : PMF (ℕ × ℕ) :=
  (uniformRange (N ^ 2)).map (seddhRealPairAt N g x)

/-- The random challenge with independent literal draws `ρ',s ∈ [0,N²)` and `a ∈ [0,N)`. -/
noncomputable def seddhRandomPair (N g : ℕ) : PMF (ℕ × ℕ) :=
  (uniformRange (N ^ 2)).bind fun rhoPrime =>
    (uniformRange (N ^ 2)).bind fun s =>
      (uniformRange N).map (seddhRandomPairAt N g rhoPrime s)

/-- Encode `(N,g,h,A,B)` by five words of `4t` bits, all least significant bit first. -/
def encSEDDHInput (t : ℕ) (input : ℕ × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  let (N, g, h, A, B) := input
  writeBits (4 * t) N ++ writeBits (4 * t) g ++ writeBits (4 * t) h ++
    writeBits (4 * t) A ++ writeBits (4 * t) B

/-- The encoded exact law `D₀(ell)`. -/
noncomputable def seddhReal (P : PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ) : PMF (List Bool) :=
  (seddhSetup P tOf ell).bind fun (N, g, x) =>
    (seddhRealPair N g x).map fun (A, B) =>
      encSEDDHInput (tOf ell) (N, g, publicPower N g x, A, B)

/-- The encoded exact law `D₁(ell)`. -/
noncomputable def seddhRandom (P : PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ) : PMF (List Bool) :=
  (seddhSetup P tOf ell).bind fun (N, g, x) =>
    (seddhRandomPair N g).map fun (A, B) =>
      encSEDDHInput (tOf ell) (N, g, publicPower N g x, A, B)

/-- The hardness scale `η = ell^ε`. -/
noncomputable def seddhExponent (ε : ℝ) (ell : ℕ) : ℝ := (ell : ℝ) ^ ε

/-- For a fixed advised machine, all lengths from the cutoff lie in the sampler's set
and satisfy the advantage bound on the admissible inputs. -/
def SEDDHBoundFrom (P : PrimeSampler) (tOf : ℕ → ℕ) (ε : ℝ)
    (D : AdvisedTest) (ell₀ : ℕ) : Prop :=
  ∀ ell ≥ ell₀, tOf ell ∈ P.lengths ∧
    (1 ≤ ell → ∀ advice : List Bool,
      D.SizeAtMostOn ell advice ((seddhReal P tOf ell).support ∪ (seddhRandom P tOf ell).support)
          ((2 : ℝ) ^ seddhExponent ε ell) →
        (D.advantage ell advice (seddhReal P tOf ell) (seddhRandom P tOf ell) : ℝ) ≤
          (2 : ℝ) ^ (-seddhExponent ε ell))

/-- `asm:se-ddh`, short-exponent write-up s2_assumption.tex at a7d4e8d8.
The parameter domain is `0 < ε < 1` and `tOf ell ≥ 3` for positive `ell`.
Under D1 a fixed advised machine precedes its cutoff, and both the advice length and
the running time on the support of the encoded games count towards the size bound.
The cutoff asserts membership in the sampler's length set and the advantage bound. -/
def SEDDHAssumption (P : PrimeSampler) (tOf : ℕ → ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ (∀ ell : ℕ, 1 ≤ ell → 3 ≤ tOf ell) ∧
    ∀ D : AdvisedTest, ∃ ell₀ : ℕ, SEDDHBoundFrom P tOf ε D ell₀

end LevelledHE.SE

end
