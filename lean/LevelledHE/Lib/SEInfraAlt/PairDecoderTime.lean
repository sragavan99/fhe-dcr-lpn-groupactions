module

public import LevelledHE.Lib.SEInfraAlt.LaneGeneratorClock
import LevelledHE.Lib.Arith.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private abbrev PadInput := ℕ × ℕ × ℕ × SE.Pair

private abbrev encPadInput : PadInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat (encProd encNat encNat)))

private abbrev PadIndex := Σ p : PadInput, Fin (4 * p.1)

private abbrev encPadIndex : PadIndex ↪ List Bool :=
  Circuit.encWithFinUnary encPadInput (fun p => 4 * p.1)

private theorem inverse_zero (c : ℕ) : SE.inverseResidue 0 c = 0 ∨ SE.inverseResidue 0 c = 1 := by
  by_cases h : c = 1
  · subst c
    right
    simp [SE.inverseResidue, TransitionAlt.invNat]
  · left
    simp [SE.inverseResidue, Nat.coprime_zero_right, h]

private theorem squarings_eq (N c i : ℕ) :
    squarings N (SE.inverseResidue N c : ZMod (N ^ 2)) i =
      if N = 0 then SE.inverseResidue N c else
        powMod (N ^ 2) (SE.inverseResidue N c) (2 ^ i) := by
  by_cases hN : N = 0
  · subst N
    obtain hb | hb := inverse_zero c
    · simp [squarings, hb, zero_pow (Nat.two_pow_pos i).ne']
    · simp [squarings, hb]
  · simp only [hN, ite_false, powMod_of_ne_zero (pow_ne_zero _ hN), squarings,
      ← Nat.cast_pow, ZMod.val_natCast]

private theorem inverseResidue_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => SE.inverseResidue p.1 p.2)
      (encProd encNat encNat) encNat := by
  have hN := fst encNat encNat
  have hc := snd encNat encNat
  have hN2 := binary_mul' hN hN
  have hcop := decide_eq' (binary_gcd' hc hN2) (const 1)
  exact (hcop.ite (TransitionAlt.invNat_polytime.comp (hc.prod hN2)) (const 0)).of_enc_eq
      (fun p => by simp only [SE.inverseResidue, pow_two, Nat.Coprime,
        Function.comp_apply, decide_eq_true_eq])

private theorem padEntry_polytime :
    ComputableInPolyTime
      (fun q : PadIndex => let (_, ell, N, c) := q.1
        if q.2.val = 0 then c.2 % N ^ 2 else
          if q.2.val ≤ ell then squarings N (SE.inverseResidue N c.1 : ZMod (N ^ 2))
            (q.2.val - 1) else 1)
      encPadIndex encNat := by
  have hp := Arith.fin_parameter encPadInput (fun p => 4 * p.1)
  have hi := Arith.fin_index_unary encPadInput (fun p => 4 * p.1)
  have hell := hp.snd'.fst'
  have hN := hp.snd'.snd'.fst'
  have hN2 := binary_mul' hN hN
  have hleft := hp.snd'.snd'.snd'.fst'
  have hright := hp.snd'.snd'.snd'.snd'
  have hinv := inverseResidue_polytime.comp (hN.prod hleft)
  have hpow := computableInPolyTime_powMod hN2 hinv
    (binary_two_pow.comp (unary_sub' hi (const 1)))
  have hzero : ComputableInPolyTime (fun q : PadIndex => decide (q.1.2.2.1 = 0))
      encPadIndex encBool := by polytime
  have hfirst : ComputableInPolyTime (fun q : PadIndex => decide (q.2.val = 0))
      encPadIndex encBool := by
    have := unary_to_binary.comp hi
    polytime
  refine (hfirst.ite (binary_mod' hright hN2)
    ((Arith.unary_le' hi hell).ite (hzero.ite hinv hpow) (const 1))).of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨⟨t, ell, N, c⟩, i⟩
  simp only [Function.comp_apply, decide_eq_true_eq, squarings_eq, pow_two]

/-- The actual padded list has a total polynomial-time certificate. The modular inverse
uses Part I's `TransitionAlt.invNat_polytime`. At modulus zero the inverse is zero or one,
so the unreduced powers also have bounded length. -/
theorem pairDecList_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × SE.Pair =>
      SE.pairDecList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encNat (encProd encNat encNat)))) (encList encNat) := by
  apply Circuit.computableInPolyTime_ofFn_unary (unary_mul' (const 4) (fst encUnary _))
  exact padEntry_polytime

/-- Total clock for the concrete NAND lane generator of `lem:se-dec-circuit`. -/
theorem laneNandGen_polyTime :
    ComputableInPolyTime SE.laneNandGen SE.encLaneCircuitInput encLeveledCircuit :=
  (laneGenerators_polyTime_of_pairDecList pairDecList_polytime).1

/-- Total clock for the concrete identity lane generator of `lem:se-dec-circuit`. -/
theorem laneIdentGen_polyTime :
    ComputableInPolyTime SE.laneIdentGen SE.encLaneCircuitInput encLeveledCircuit :=
  (laneGenerators_polyTime_of_pairDecList pairDecList_polytime).2

end LevelledHE.Lib.SEInfraAlt

end
