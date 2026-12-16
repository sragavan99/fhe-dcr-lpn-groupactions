module

public import LevelledHE.Defs.Transition
public import Cslib.Probability.PMF

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib.Probability

/-- `lem:interval-failure` (paper-v2 p1_read.tex at f8b6d4a6).
Fix a transition key (admissible parameters) and `r ∈ ℛ`. A lifted read
at `r` whose vector `𝛚` may depend on everything computed before it, with fresh coins, violates its
interval event, conditionally on everything computed before it, with probability at most
`2 exp(-2(W_r - (r-1)/2)²/(w_r r²))`, stated for each fixed `𝛚` over its uniform coins. For a
computation that makes lifted reads at valid fixed transition keys with shared parameters, every
read uses fresh coins. A `ReadStrategy` chooses the key, prime and vector of each read from the
coins of the earlier reads. The probability that some read violates its
interval event is at most `q β` for `q` reads and any `β` bounding each field's `readFailureBound`.

The fixed-round strategy represents a bounded computation by padding it to its maximum number
of reads. It may use independent extra randomness by conditioning on that randomness first.
Each round's tape has a block for every prime, and a read uses the block of its chosen prime. -/
def lem_interval_failure : Prop :=
  ∀ π : TransitionParams, π.Admissible → ∀ key : TransitionKey π, key.Valid →
    (∀ r ∈ π.R, ∀ ω : Fin (4 * π.t) → ZMod r,
      ((PMF.uniformOfFintype (ReadCoins π r)).toOuterMeasure
          {u | ¬ IntervalEvent key r (liftedRead key.pub r ω u)}).toReal ≤
        readFailureBound π r) ∧
    (∀ (ι : Type) (keys : ι → TransitionKey π), (∀ i, (keys i).Valid) →
      ∀ (q : ℕ) (S : ReadStrategy π ι q) (β : ℝ),
      (∀ r ∈ π.R, readFailureBound π r ≤ β) →
      ((PMF.uniformOfFintype (Fin q → RoundCoins π)).toOuterMeasure
          {u | ∃ k : Fin q, ¬ IntervalEvent (keys (S.query u k).1) (S.query u k).2.1
            (S.read (fun i => (keys i).pub) u k)}).toReal ≤
        q * β)

end LevelledHE.Statements

end
