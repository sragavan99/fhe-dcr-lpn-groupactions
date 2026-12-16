module

public import LevelledHE.Lib.FHEMachineAlt.ClosedLanes
public import LevelledHE.Lib.Main.Width
public import LevelledHE.Defs.LevelledMachines
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.DecMachineLanes
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! The closed wrapper's deterministic decryption machine. -/

@[expose] public section

namespace LevelledHE.Lib.FHEMachineAlt

open Cslib Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime

private theorem closedLaneBit_polyTime :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ℕ =>
      if a.2 < a.1.1 ^ 2 then laneBit a.1.1 a.1.2 a.2 else false)
      (encProd (encProd encNat encNat) encNat) encBool := by
  have hpair := fst (encProd encNat encNat) encNat
  have hN := hpair.fst'
  have hD := hpair.snd'
  have hval := snd (encProd encNat encNat) encNat
  have htest := binary_lt' hval (binary_mul' hN hN)
  have hbit := EfficiencyAlt.laneBit_polyTime.comp (hN.prod (hD.prod hval))
  exact (ComputableInPolyTime.ite htest hbit (const false)).of_enc_eq
    (fun _ => by simp only [Function.comp_apply, decide_eq_true_eq, pow_two])

/-- Decryption has a strict polynomial certificate on every encoded key and ciphertext word. -/
theorem closedDecryptWord_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool =>
      S.closedDec a.1 (Main.secretOfWord S a.1 a.2.1) a.2.2)
      (encKeyedInput encBits) encBool := by
  classical
  let tail := encProd encBits encBits
  have hlam := fst encUnary tail
  have htail := snd encUnary tail
  have hkey := htail.fst'
  have hword := htail.snd'
  have ht := (Efficiency.unary_t_at_lambda S htable).comp hlam
  have hnuBin := encParamTable_nu_polyTime htable
  change ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encNat at hnuBin
  have hnu := (Efficiency.unary_of_polyBounded hnuBin id' (Efficiency.polyBounded_nu S)).comp hlam
  have hp := Main.natOfBits_polyTime.comp (bitsTakeWithInput hkey ht)
  have hq := Main.natOfBits_polyTime.comp (bitsTakeWithInput (bitsDropWithInput hkey ht) ht)
  have hN := binary_mul' hp hq
  have hD := EfficiencyAlt.decExpOfFactors_polyTime.comp (hp.prod hq)
  have hlanes := (readClosedLanes_polyTime.comp (ht.prod (hnu.prod hword))).optionGetDWithInput
    (const [])
  have hbits : ComputableInPolyTime (fun a : ℕ × List Bool × List Bool =>
      let t := (S.prm a.1).t
      let p := natOfBits (a.2.1.take t)
      let q := natOfBits ((a.2.1.drop t).take t)
      ((readClosedLanes t (S.prm a.1).nu a.2.2).getD []).map fun x =>
        if x < (p * q) ^ 2 then laneBit (p * q) (decExpOfFactors p q) x else false)
      (encKeyedInput encBits) (encList encBool) :=
    mapWith closedLaneBit_polyTime (hN.prod hD) hlanes
  have hvote := unary_lt' ((length_list encBool).comp hbits)
    (unary_mul' (const 2) (countWithInput hbits (const true)))
  have hclear := (headD (encA := encBool) (encL := encBits) false).comp hword
  have htests := (encParamTable_testsPass_polyTime htable).comp hlam
  refine (ComputableInPolyTime.ite htests
    (ComputableInPolyTime.ite (hN.decide_eq' (const 0)) (const false) hvote) hclear).of_enc_eq ?_
  rintro ⟨lam, key, word⟩
  by_cases h : S.Tests lam
  · simp only [Main.secretOfWord, LevelledSetup.closedDec, LevelledSetup.paramTable,
      Function.comp_apply, h, ite_true, decide_true, decide_eq_true_eq]
    split
    · rfl
    · cases readClosedLanes (S.prm lam).t (S.prm lam).nu word <;> rfl
  · simp only [Main.secretOfWord, LevelledSetup.closedDec, LevelledSetup.paramTable,
      Function.comp_apply, h, ite_false, decide_false, Bool.false_eq_true]

end LevelledHE.Lib.FHEMachineAlt

end
