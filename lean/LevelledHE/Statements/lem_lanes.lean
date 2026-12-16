module

public import LevelledHE.Defs.Levelled
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability Cslib.Circuits

/-- `lem:lanes`, paper-v2 p1_levelled.tex at f8b6d4a6. The setup tests pass at `λ`, `L ≥ 0`,
and a well-formed key is fixed (an
output of `KeyGen(1^λ, 1^L)`, not a dummy key); `C` is a circuit with `ℓ` inputs and depth at most
`L`, and `C'` its levelization in `Eval`; `μ ∈ {0,1}^ℓ`; `c_1, …, c_ℓ` are outputs of
`Enc(pk, μ_1), …, Enc(pk, μ_ℓ)`. The value `b_u` of a node is the bit it computes on `μ`; a bundle
under `N` is good for `b` if at least `7/8` of its lanes are units modulo `N²` with decoded bit `b`.
Over the coins of `Eval`:
(a) Let `u` be a node of `C'` at layer `ι + 1`, and condition on the bundles of all nodes at layers
at most `ι`, such that the bundles of the operands of `u` are good for their values. Then the lanes
of `u` are independent, and each is a unit modulo `M_{ι+1}²` whose decoded bit is `b_u`, except with
probability at most `1/100`.
(b) Under the same conditioning, if `u` has `ν_u` lanes, then its bundle is not good for `b_u` with
probability at most `e^{-ν_u/50}`, and the majority of the decoded bits of its lanes, with ties
going to `0`, differs from `b_u` with probability at most `e^{-ν_u/4}`.
(c) `Dec(sk, Eval(evk, C, c_1, …, c_ℓ)) ≠ C(μ)` with probability at most
`2^L e^{-ν_L/50} + e^{-ν/4}`.

The scheme uses the generators of L10′. The local law fixes the supported previous-layer bundles
`prev` of `evalLayers`. Earlier bundles and nodes already computed in the current layer can also
be conditioned on, since `nodeBundle` uses the fixed operand bundles and fresh draws. Independence
is the product formula for the probabilities of lists of `laneCount` lanes. In (c), the inputs
`c_i` are fixed outputs of Enc and the probability is over the coins of Eval.

For `lem:lane-votes-generic` (paper-v2 prelims.tex at f8b6d4a6), order the positive-layer nodes
by layer and then by `wireList`. Use the fixed singleton input bundles and `laneCount` for each
positive-layer node. A lane of the generic process is a pair `(N, c)` carrying its modulus and
ciphertext representative, with correctness `IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b`.
The finite process records every earlier stage's draws and bundles. Part (a) with `a = 7/8` and
`p = 1/100` gives (b), using the at-most-half event for a wrong majority. Parts (b) and (c) of the
generic lemma apply to each output operand cone in the positive-depth case. At depth zero Eval
copies the selected input lane. -/
def lem_lanes : Prop :=
  ∀ S : LevelledSetup, IsLaneCircuitGenerator S.nandGen S.identGen →
  ∀ lam : ℕ, S.Tests lam → ∀ L : ℕ,
  ∀ keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support, ¬ keys.IsDummy →
  ∀ ek : EvalKey, keys.evk = .key ek →
  ∀ (ℓ : ℕ) (C : Circuit nandSignature ℓ 1), C.depth ≤ L →
  ∀ μ : Fin ℓ → Bool,
  ∀ cs : List (List Bool), cs.length = ℓ →
    (∀ i : Fin ℓ, cs.getD i [] ∈ (ProbComp.eval (DrawComp.run (S.enc lam keys.pk (μ i)))).support) →
  -- (a) and (b)
  (∀ ι < L,
    ∀ prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs ι))).support,
    ∀ w : Wire ℓ C.size, IsNode C L w (ι + 1) →
    (∀ w' ∈ operandWires C w (ι + 1),
      GoodBundle (ek.boundary.getD ι 0) (prev w') (wireValue C μ w')) →
    -- (a) the lanes are independent ...
    (∀ B : List ℕ, ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C ι prev w)) B =
      if B.length = S.laneCount lam L C w (ι + 1) then
        (B.map (ProbComp.eval (DrawComp.run (S.lane lam ek ι (nodeType C w (ι + 1))
          ((operandWires C w (ι + 1)).map prev))))).prod
      else 0) ∧
    -- ... and each fails with probability at most `1/100`
    Pr[ProbComp.eval (DrawComp.run (S.lane lam ek ι (nodeType C w (ι + 1))
          ((operandWires C w (ι + 1)).map prev))),
        {c | ¬ (IsUnit (c : ZMod (ek.boundary.getD (ι + 1) 0 ^ 2)) ∧
          decodedBit (ek.boundary.getD (ι + 1) 0) c = wireValue C μ w)}] ≤ 1 / 100 ∧
    -- (b)
    Pr[ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C ι prev w)),
        {B | ¬ GoodBundle (ek.boundary.getD (ι + 1) 0) B (wireValue C μ w)}] ≤
      Real.exp (-(S.laneCount lam L C w (ι + 1) : ℝ) / 50) ∧
    Pr[ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C ι prev w)),
        {B | majorityBit (B.map (decodedBit (ek.boundary.getD (ι + 1) 0))) ≠ wireValue C μ w}] ≤
      Real.exp (-(S.laneCount lam L C w (ι + 1) : ℝ) / 4)) ∧
  -- (c)
  Pr[ProbComp.eval (DrawComp.run (S.eval lam keys.evk ⟨ℓ, C⟩ cs)),
      {c' | S.dec lam keys.sk c' ≠ C.eval nandInterpretation μ 0}] ≤
    2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4)

end LevelledHE.Statements

end
