module

public import LevelledHE.Lib.KDM.Program
public import LevelledHE.Lib.MajorityAlt.PackedInvocation
import LevelledHE.Lib.Efficiency.EncryptionMachine
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.FinRange

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Efficiency (isPPTOn_drawUnit isPPTOn_drawBits isPPTOn_drawCleanBit
  drawRun_bind drawRun_mapM drawRun_pure)

private theorem rerandomizeDerived_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => KDM.rerandomizeDerived p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
  let ei := encProd encNat (encProd encNat encNat)
  let hN := fst encNat (encProd encNat encNat)
  let hx := (snd encNat (encProd encNat encNat)).fst'
  let hy := (snd encNat (encProd encNat encNat)).snd'
  have hM : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1 ^ 2) ei encNat :=
    by polytime [ei]
  have hpow1 := computableInPolyTime_powMod hM hx (binary_sub' hN (const 2))
  have hpow2 := computableInPolyTime_powMod hM hy hN
  refine ((hN.decide_eq' (const 0)).ite (const 1)
    (binary_mod' (binary_mul' hpow1 hpow2) hM)).of_enc_eq ?_
  rintro ⟨N, c, u⟩
  by_cases hN : N = 0
  · subst N
    change encNat ((c : ZMod 0) ^ (0 : ℕ) * (u : ZMod 0) ^ (0 : ℕ)).val = encNat 1
    rw [pow_zero, pow_zero, one_mul, ZMod.val_one']
  · symm
    change encNat
      (if decide (N = 0) then 1 else
        powMod (N ^ 2) c (N - 2) * powMod (N ^ 2) u N % N ^ 2) =
      encNat (KDM.rerandomizeDerived N c u)
    rw [ite_eq_right (by simp [hN] : decide (N = 0) ≠ true), KDM.rerandomizeDerived,
      ← ZMod.val_natCast, Nat.cast_mul, natCast_powMod (pow_ne_zero _ hN),
      natCast_powMod (pow_ne_zero _ hN)]

/-- The public width parameter, modulus, challenge and the derived ciphertexts. -/
abbrev DerivedVector := ℕ × ℕ × ℕ × List ℕ

abbrev encDerivedVector : DerivedVector ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat (encList encNat)))

private abbrev WithUnits := DerivedVector × List ℕ
private abbrev encWithUnits : WithUnits ↪ List Bool :=
  encProd encDerivedVector (encList encNat)

/-- Serialize the modulus, rerandomized ciphertext vector and challenge in fixed-width blocks. -/
def encodeRerandomized (a : DerivedVector) (units : List ℕ) : List Bool :=
  encExponentCiphertextView a.1 ⟨a.2.1, fun i : Fin (4 * a.1) =>
    KDM.rerandomizeDerived a.2.1 (a.2.2.2.getD i.val 0) (units.getD i.val 1), a.2.2.1⟩

private theorem encodeRerandomized_polyTime :
    ComputableInPolyTime (fun p : WithUnits => encodeRerandomized p.1 p.2)
      encWithUnits encBits := by
  let eL := encList encNat
  let ei := encProd encWithUnits encNat
  let hA := fst encDerivedVector eL
  let ht := hA.fst'
  let hN := hA.snd'.fst'
  let hc := hA.snd'.snd'.fst'
  let hbase := fst encWithUnits encNat
  have hw := unary_mul' (const 4) ht
  have hrange := range_binary.comp hw
  have hvec : ComputableInPolyTime (fun p : WithUnits × ℕ =>
      KDM.rerandomizeDerived p.1.1.2.1 (p.1.1.2.2.2.getD p.2 0) (p.1.2.getD p.2 1)) ei encNat := by
    refine rerandomizeDerived_polyTime.comp (g := fun p : WithUnits × ℕ =>
      (p.1.1.2.1, p.1.1.2.2.2.getD p.2 0, p.1.2.getD p.2 1)) ?_
    refine (hN.comp hbase).prod ?_
    simp only [List.getD_eq_getElem?_getD]
    exact (by polytime [ei, encWithUnits, encDerivedVector] : ComputableInPolyTime
      (fun p : WithUnits × ℕ => (p.1.1.2.2.2[p.2]?.getD 0, p.1.2[p.2]?.getD 1))
      ei (encProd encNat encNat))
  have hmiddle := flatMapToBitsWithInput
    (f := fun (p : WithUnits) i => writeBits (4 * p.1.1)
      (KDM.rerandomizeDerived p.1.2.1 (p.1.2.2.2.getD i 0) (p.2.getD i 1)))
    hrange (Main.writeBits_polyTime (hw.comp hbase) hvec)
  refine (bitsAppend (bitsAppend (Main.writeBits_polyTime hw hN) hmiddle)
    (Main.writeBits_polyTime hw hc)).of_enc_eq ?_
  intro p
  simp only [Function.comp_apply, encodeRerandomized, encExponentCiphertextView, List.append_assoc]
  congr 2
  rw [List.ofFn_eq_map, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem isPPTOn_drawUnits :
    IsPPTOn encDerivedVector (encList encNat)
      (fun a : DerivedVector =>
        ((List.finRange (4 * a.1)).mapM fun _ => drawUnit a.1 a.2.1).run) := by
  let hA := fst encDerivedVector encNat
  have ht := (fst encUnary (encProd encNat (encProd encNat (encList encNat))))
  have hN := (snd encUnary (encProd encNat (encProd encNat (encList encNat)))).fst'
  have hsampler := isPPTOn_drawUnit.preprocess ((ht.comp hA).prod (hN.comp hA))
  refine (IsPPTOn.mapMWith (program := fun (a : DerivedVector) (_ : ℕ) =>
    (drawUnit a.1 a.2.1).run) hsampler (range_binary.comp (unary_mul' (const 4) ht))).congr ?_
  intro a
  simp only [Function.comp_apply, drawRun_mapM, ← List.map_coe_finRange_eq_range, List.mapM_map]
  rfl

/-- The capped rerandomizations used in a single EXB call. -/
noncomputable def linearTail (a : DerivedVector) : ProbComp (List Bool) :=
  (fun units => encodeRerandomized a units) <$>
    ((List.finRange (4 * a.1)).mapM fun _ => drawUnit a.1 a.2.1).run

/-- The capped rerandomizations and fresh challenge used in a pair of EXB calls. -/
noncomputable def quadraticTail (a : DerivedVector) : ProbComp PackedCalls := do
  let units ← ((List.finRange (4 * a.1)).mapM fun _ => drawUnit a.1 a.2.1).run
  let coin ← (drawBits 1).run
  let b := decide (coin = 1)
  let c ← (drawCleanBit a.1 a.2.1 b).run
  pure (encodeRerandomized a units, encodeRerandomized (a.1, a.2.1, c, a.2.2.2) units, b)

theorem isPPTOn_linearTail : IsPPTOn encDerivedVector encBits linearTail :=
  isPPTOn_drawUnits.map_with encodeRerandomized_polyTime

private theorem quadraticTail_finish_polyTime :
    ComputableInPolyTime
      (fun p : (WithUnits × ℕ) × ℕ => (encodeRerandomized p.1.1.1 p.1.1.2,
        encodeRerandomized (p.1.1.1.1, p.1.1.1.2.1, p.2, p.1.1.1.2.2.2) p.1.1.2,
        decide (p.1.2 = 1)))
      (encProd (encProd encWithUnits encNat) encNat) encPackedCalls := by
  let ei := encProd (encProd encWithUnits encNat) encNat
  let hp := fst (encProd encWithUnits encNat) encNat
  let hbase := hp.fst'
  let ha := hbase.fst'
  let hc := snd (encProd encWithUnits encNat) encNat
  have hsecond := (ha.fst'.prod (ha.snd'.fst'.prod (hc.prod ha.snd'.snd'.snd'))).prod hbase.snd'
  exact (encodeRerandomized_polyTime.comp hbase).prod
    ((encodeRerandomized_polyTime.comp hsecond).prod (hp.snd'.decide_eq' (const 1)))

theorem isPPTOn_quadraticTail : IsPPTOn encDerivedVector encPackedCalls quadraticTail := by
  let hp := fst encWithUnits encNat
  let ha := hp.fst'
  have hchallenge := isPPTOn_drawCleanBit.preprocess
    (ha.fst'.prod (ha.snd'.fst'.prod ((snd encWithUnits encNat).decide_eq' (const 1))))
  have hcoin := isPPTOn_drawBits.preprocess (const (encIn := encWithUnits) 1)
  let finish (p : WithUnits × ℕ) (c : ℕ) : PackedCalls :=
    (encodeRerandomized p.1.1 p.1.2,
      encodeRerandomized (p.1.1.1, p.1.1.2.1, c, p.1.1.2.2.2) p.1.2, decide (p.2 = 1))
  let second (p : WithUnits) (coin : ℕ) : ProbComp PackedCalls :=
    finish (p, coin) <$> (drawCleanBit p.1.1 p.1.2.1 (decide (coin = 1))).run
  have htail := hcoin.bind_with (second := second)
    (hchallenge.map_with (f := finish) quadraticTail_finish_polyTime)
  exact (isPPTOn_drawUnits.bind_with (second := fun a us =>
    (drawBits 1).run >>= second (a, us)) htail).congr fun a => by
    simp only [second, finish, quadraticTail, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ← PMF.bind_pure_comp]
    rfl

end LevelledHE.Lib.MajorityAlt

end
