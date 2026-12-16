module

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Advice

/-!
# Adversaries: one machine with advice, within an explicit step schedule

Paper-v2 prelims.tex at f8b6d4a6, "Circuits and classical adversaries". The paper's adversaries
are non-uniform Boolean circuits, and its two assumptions (`asm:dcr`, `asm:lpn`) bound circuits of a given size
`S`. Decision L1 of the project formalises "a circuit of size at most `S`" as "a machine running
in time at most `S` with an advice word of length at most `S`".

An `AdvisedTest` is one probabilistic program reading the size parameter `k` in unary, an advice
word `a` and an encoded input `x`, in cslib-frontier's advised-input encoding `encAdvisedInput`
(the encoding of `Cslib.Crypto.IndistinguishableWithAdvice`). One fair-coin multi-tape machine
realises the program within the step schedule `time` (`Cslib.Probability.ComputesInTimeOn`).

**The machine is fixed across all sizes; only the advice varies with the size.** This is the
standard model of non-uniform computation as a Turing machine with advice. It is essential: a
machine chosen separately for each size has no bound on its number of states, so it could hold a
lookup table in its finite control and decide every instance of size `k` in about `|x|` steps,
which would falsify both assumptions. The assumptions therefore quantify over the test first and
over the size threshold afterwards (`Defs/Assumptions.lean`).

The step bound is required on the inputs that the experiment can produce (`SizeAtMostOn`), not
on every word: for a circuit, size is a property of one input length, and a machine can be clocked
outside the inputs that matter. The two models agree up to polynomial factors in `S`; this
equivalence is not proved here (decision L1). Deviations D1 and D3 in `CORRESPONDENCE.md`.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- **An advised test** (decision L1): one program `run` on `((k, a), x)`, the size parameter `k`
in unary, an advice word `a` and an encoded input `x`, realised by one fair-coin multi-tape machine
that halts within `time ((k, a), x)` steps on every input (`ComputesInTimeOn`, on cslib-frontier's
advised-input encoding `encAdvisedInput`). The program and its machine do not depend on `k`. -/
structure AdvisedTest where
  /-- The program, run on the size parameter, an advice word and an encoded input. -/
  run : (ℕ × List Bool) × List Bool → ProbComp Bool
  /-- A step schedule within which one machine realises `run`. -/
  time : (ℕ × List Bool) × List Bool → ℕ
  /-- One fair-coin machine realises `run` within `time` steps on every input. -/
  realized : ComputesInTimeOn encAdvisedInput encBool time run

namespace AdvisedTest

/-- The test at size `k` with advice `a`, as a distinguisher on encoded inputs. -/
def atSize (D : AdvisedTest) (k : ℕ) (a : List Bool) : List Bool → ProbComp Bool :=
  fun x => D.run ((k, a), x)

/-- The test has **size at most `S` on the inputs `X`** at size `k` with advice `a`: the advice
has at most `S` bits, and the machine halts within `S` steps on every input of `X`. -/
def SizeAtMostOn (D : AdvisedTest) (k : ℕ) (a : List Bool) (X : Set (List Bool)) (S : ℝ) :
    Prop :=
  (a.length : ℝ) ≤ S ∧ ∀ x ∈ X, (D.time ((k, a), x) : ℝ) ≤ S

/-- The **advantage** of the test at size `k` with advice `a` between two laws on encoded inputs:
`|Pr[D(k, a, x) = 1 : x ← P] - Pr[D(k, a, x) = 1 : x ← P']|`, with cslib-frontier's
`distinguishingGame`. -/
noncomputable def advantage (D : AdvisedTest) (k : ℕ) (a : List Bool) (P P' : PMF (List Bool)) :
    ℝ≥0 :=
  Game.advantage (distinguishingGame P (D.atSize k a)) (distinguishingGame P' (D.atSize k a))

end AdvisedTest

end LevelledHE

end
