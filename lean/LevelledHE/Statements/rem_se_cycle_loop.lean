module

public import LevelledHE.Defs.SE.Cycle

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto

/-- `rem:se-cycle-loop`, short-exponent write-up s11_closed.tex at a7d4e8d8.
The degree comparison uses direct-v1's decoder constants on any extension of the
capped small-prime prefix. Test (4) makes the two lists agree on the game domain.
At passing parameters in the sampler's set, deleting the extra rows preserves the exact
game laws for the same sampler. At the uniform sampler the modulus law agrees with loop-v1.
The two wiring comparisons address the tuple encoding and the dictionary order. The
description of leading zero padding is rendered as big-endian within each number. -/
def rem_se_cycle_loop : Prop :=
  let directDegree := fun (p : SE.SchemeParams) (primes : List ℕ) =>
    let f := Nat.clog 2 (64 * p.t ^ 2)
    let n := 2 ^ f
    let Gamma := 2 ^ 14 * f ^ 3
    let H := 2 ^ 24 * n ^ 8 * Gamma
    let A := Nat.clog 2 (2 ^ 18 * H * p.Kstar * primes.length)
    4 * (primes.map fun r => (r - 1) / 2 + r * G.ceilSqrt (p.ell * A)).sum
  let widerGame := fun (P : SE.PrimeSampler) (lam : ℕ) (z : Bool) =>
    let p := SE.params lam
    SE.keyCycleGameWith P lam { p.toTransitionParams with d := directDegree p p.Rlist }
      (SE.keyCycleChallenge z)
  (∀ lam,
    let p := SE.params lam
    ∀ primes : List ℕ, p.Rlist.IsPrefix primes →
      let π := { p.toTransitionParams with d := directDegree p primes }
      p.d ≤ π.d ∧ (SE.dictionaryList π).take p.J = SE.dictionaryList p.toTransitionParams) ∧
  (∀ P : SE.PrimeSampler, ∀ lam, SE.KeyCycleDefined P lam →
    let p := SE.params lam
    let J' := SE.numMonomials { p.toTransitionParams with d := directDegree p p.Rlist }
    let deleteRows := fun (w : List Bool) =>
      w.take (12 * p.t + 8 * p.t * p.J) ++ w.drop (12 * p.t + 8 * p.t * J')
    (∀ z, (widerGame P lam z).map deleteRows = SE.keyCycleGame P lam z) ∧
    SE.IsFixedWiring (SE.keyCycleViewWidth p.t J') (SE.keyCycleViewWidth p.t p.J) deleteRows) ∧
  (∀ P : SE.PrimeSampler,
    NonuniformlyIndistinguishable (fun lam => widerGame P lam false) (fun lam => widerGame P lam true) →
      SE.KeyCycleAssumption P) ∧
  (∀ P : SE.PrimeSampler, P.IsUniform → ∀ lam, SE.SetupTests lam →
    let p := SE.params lam
    p.t ∈ P.lengths ∧ P.modulusLaw p.t = (dcrModulusLaw p.t).map (fun factors => some factors.val)) ∧
  (∀ P : SE.PrimeSampler, P.IsUniform →
    ∀ lam ≥ SE.setupCutoff, SE.KeyCycleDefined P lam) ∧
  (∀ t J : ℕ,
    let bigWidth := 18 * t + 8 * t * J
    let littleWidth := SE.keyCycleViewWidth t J
    ∃ toLittle toBig : List Bool → List Bool,
      SE.IsFixedWiring bigWidth littleWidth toLittle ∧
      SE.IsFixedWiring littleWidth bigWidth toBig ∧
      ∀ view : SE.KeyCycleView, view.table.length = J → view.publicData.N < 2 ^ (2 * t) →
        toLittle (SE.encKeyCycleBigEndian t view) = SE.encKeyCycleView t view ∧
        toBig (SE.encKeyCycleView t view) = SE.encKeyCycleBigEndian t view) ∧
  (∀ π : SE.TransitionParams,
    let width := SE.keyCycleViewWidth π.t (SE.numMonomials π)
    ∃ toMaskOrder toSizeOrder : List Bool → List Bool,
      SE.IsFixedWiring width width toMaskOrder ∧ SE.IsFixedWiring width width toSizeOrder ∧
      ∀ (pub : SE.PublicData) (table : Finset (SE.Var π) → SE.Pair) (challenge : SE.Pair),
        let sizeWord := SE.encKeyCycleView π.t ⟨pub, (SE.dictionaryList π).map table, challenge⟩
        let maskWord := SE.encKeyCycleView π.t
          ⟨pub, (SE.keyCycleDictionaryByMask π).map table, challenge⟩
        toMaskOrder sizeWord = maskWord ∧ toSizeOrder maskWord = sizeWord)

end LevelledHE.Statements

end
