module

public import LevelledHE.Defs.Amend.ClosedTiming
public import LevelledHE.Lib.FHE.ClosedKeyShape
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.DecMachineLanes
import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
import LevelledHE.Lib.FHEMachineAlt.ClosedLanes
import LevelledHE.Proofs.lem_admissible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Foundations.Data.Nat.BinarySize

@[expose] public section

namespace LevelledHE.Lib.Costs

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.Efficiency Lib.EfficiencyAlt Lib.FHE
open Cslib.Encoding (length_encProd)

private abbrev DecInput := ℕ × SecretKey × List Bool

private noncomputable def closedDecCutoff (S : LevelledSetup) (lam : ℕ) : ℕ :=
  4 * (S.prm lam).t * (S.prm lam).nu + 1

private noncomputable def truncateClosedDecInput (S : LevelledSetup) (a : DecInput) : DecInput :=
  (a.1, a.2.1, a.2.2.take (closedDecCutoff S a.1))

private theorem unary_nu (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encUnary := by
  have hnu := encParamTable_nu_polyTime h
  change ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encNat at hnu
  exact Efficiency.unary_of_polyBounded hnu id' (Efficiency.polyBounded_nu S)

private theorem closedDecCutoff_polyTime (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (closedDecCutoff S) encUnary encUnary :=
  unary_add' (unary_mul' (unary_mul' (const 4) (Efficiency.unary_t_at_lambda S h))
    (unary_nu S h)) (const 1)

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

set_option maxHeartbeats 600000 in
private theorem closedDec_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : ℕ × SecretKey × List Bool => S.closedDec a.1 a.2.1 a.2.2)
      encDecInput encBool := by
  classical
  let encTail := encProd encSecretKey encBits
  have hlam := fst encUnary encTail
  have htail := snd encUnary encTail
  have hsk := htail.fst'
  have hword := htail.snd'
  have hfactors := (encSecretKey_factors_payload?_polyTime.comp hsk).optionGetDWithInput (const (0, 0))
  have hN := binary_mul' hfactors.fst' hfactors.snd'
  have hD := decExpOfFactors_polyTime.comp hfactors
  have ht := (unary_t_at_lambda S htable).comp hlam
  have hnu := (unary_nu S htable).comp hlam
  have hlanes := (Lib.FHEMachineAlt.readClosedLanes_polyTime.comp
    (ht.prod (hnu.prod hword))).optionGetDWithInput (const [])
  have hbits := mapWith closedLaneBit_polyTime (hN.prod hD) hlanes
  have hvote := unary_lt' ((length_list encBool).comp hbits)
    (unary_mul' (const 2) (countWithInput hbits (const true)))
  have hclear := (headD (encA := encBool) (encL := encBits) false).comp hword
  have htests := (encParamTable_testsPass_polyTime htable).comp hlam
  refine (ComputableInPolyTime.ite htests
    (ComputableInPolyTime.ite (hN.decide_eq' (const 0)) (const false) hvote) hclear).of_enc_eq ?_
  rintro ⟨lam, sk, word⟩
  by_cases h : S.Tests lam
  · cases sk with
    | empty => simp [LevelledSetup.closedDec, LevelledSetup.paramTable, h,
        encSecretKey_factors_payload?]
    | factors p q =>
      simp only [LevelledSetup.closedDec, LevelledSetup.paramTable, Function.comp_apply, h, ite_true,
        decide_true, encSecretKey_factors_payload?, Option.getD_some]
      by_cases hz : p * q = 0
      · simp [hz]
      · simp [hz]
        cases readClosedLanes (S.prm lam).t (S.prm lam).nu word <;> simp [majorityBit]
        have hcond (c : ℕ) :
            (decide (c < (p * q) ^ 2) && laneBit (p * q) (decExpOfFactors p q) c) =
              (if c < (p * q) ^ 2 then laneBit (p * q) (decExpOfFactors p q) c else false) := by
          by_cases hc : c < (p * q) ^ 2 <;> simp [hc]
        rw [show (List.map (fun c => decide (c < (p * q) ^ 2) && laneBit (p * q) (decExpOfFactors p q) c) _) =
            List.map (fun c => if c < (p * q) ^ 2 then laneBit (p * q) (decExpOfFactors p q) c else false) _ from
          List.map_congr_left (fun c _ => hcond c)]
        rfl
  · simp only [LevelledSetup.closedDec, LevelledSetup.paramTable, Function.comp_apply,
      h, ite_false, decide_false, Bool.false_eq_true]

/-- The exact read uses the extra bit only to detect an overlong word. -/
theorem readClosedLanes_take (t nu : ℕ) (word : List Bool) :
    readClosedLanes t nu (word.take (4 * t * nu + 1)) = readClosedLanes t nu word := by
  simp only [readClosedLanes, List.take_take, min_self]

private theorem headD_take_pos (word : List Bool) (n : ℕ) :
    (word.take (n + 1)).headD false = word.headD false := by
  cases word <;> rfl

private theorem closedDec_take_cutoff (S : LevelledSetup) (lam : ℕ) (sk : SecretKey) (word : List Bool) :
    S.closedDec lam sk (word.take (closedDecCutoff S lam)) = S.closedDec lam sk word := by
  classical
  by_cases htests : S.Tests lam
  · cases sk <;> simp only [LevelledSetup.closedDec, ite_eq_left htests, closedDecCutoff,
      readClosedLanes_take]
  · simp only [LevelledSetup.closedDec, ite_eq_right htests, closedDecCutoff, headD_take_pos]

private theorem supported_closed_secret_length (S : LevelledSetup) (a : DecInput)
    (ha : ∃ keys ∈ (ProbComp.eval (S.closedKeyGen a.1).run).support, keys.sk = a.2.1) :
    (encSecretKey a.2.1).length ≤ 3 * (S.prm a.1).t + 5 := by
  rcases a with ⟨lam, sk, word⟩
  obtain ⟨keys, hk, rfl⟩ := ha
  cases closedKeyShape_of_mem lem_admissible S lam hk with
  | clear _ =>
    change 1 ≤ _
    omega
  | dummy _ =>
    change 2 ≤ _
    omega
  | @ordinary p q d _ hp hq _ _ _ _ =>
    change (true :: encProd encNat encNat (p, q)).length ≤ _
    simp only [List.length_cons, length_encProd, length_encNat_eq_size]
    have hp' := Nat.size_le.mpr hp
    have hq' := Nat.size_le.mpr hq
    omega

/-- A prefix reader followed by the closed decryption machine has a schedule independent of
ciphertext length on secret keys generated by the scheme. -/
theorem closedDec_detTimedOn (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ p : Polynomial ℕ,
      DetTimedOn encDecInput encBool
        (fun a : ℕ × SecretKey × List Bool => S.closedDec a.1 a.2.1 a.2.2)
        (fun _ : Unit => {a | ∃ keys ∈ (ProbComp.eval (S.closedKeyGen a.1).run).support,
          keys.sk = a.2.1})
        (fun _ a => p.eval a.1) := by
  obtain ⟨Tc, Sc, hTc, _, hcut⟩ := (closedDecCutoff_polyTime S htable).exists_computableInO
  obtain ⟨Td, Sd, hTd, _, hdec⟩ := (closedDec_polyTime S htable).exists_computableInO
  have hTc' : PolyBounded (fun lam : ℕ => lam) Tc := by
    simpa only [encUnary_apply, List.length_replicate] using hTc
  have hprefix : ComputableInO (truncateClosedDecInput S) encDecInput encDecInput
      (fun a => (encUnary a.1).length + (encSecretKey a.2.1).length + Tc a.1)
      (fun a => (encUnary a.1).length + (encSecretKey a.2.1).length + Sc a.1) :=
    takeAfterTwoFrames encSecretKey hcut
  have hmachine := (hdec.comp hprefix).of_enc_eq
    (encC := encBool) (g := fun a : DecInput => S.closedDec a.1 a.2.1 a.2.2) (by
      intro a
      simpa only [Function.comp_apply, truncateClosedDecInput] using
        congrArg encBool (closedDec_take_cutoff S a.1 a.2.1 a.2.2).symm)
  obtain ⟨C, hmachine, _⟩ := hmachine
  let Supported := {a : DecInput // ∃ keys ∈ (ProbComp.eval (S.closedKeyGen a.1).run).support,
    keys.sk = a.2.1}
  let input (x : Supported) : DecInput := x.1
  let size (x : Supported) := (input x).1
  have ht : PolyBounded size (fun x => (S.prm (size x)).t) :=
    (Efficiency.polyBounded_t S).comp PolyBounded.self
  have hn : PolyBounded size (fun x => (S.prm (size x)).nu) :=
    (Efficiency.polyBounded_nu S).comp PolyBounded.self
  have hlimit : PolyBounded size (fun x => closedDecCutoff S (size x)) :=
    (((PolyBounded.const 4).mul ht).mul hn).add (PolyBounded.const 1)
  have hsk : PolyBounded size (fun x => (encSecretKey (input x).2.1).length) :=
    (((PolyBounded.const 3).mul ht).add (PolyBounded.const 5)).mono
      (fun x => supported_closed_secret_length S (input x) x.2)
  have hlen : PolyBounded size (fun x => (encDecInput (truncateClosedDecInput S (input x))).length) := by
    refine (((((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hsk)).add hlimit).add (PolyBounded.const 2)).mono ?_
    intro x
    rcases hin : input x with ⟨lam, sk, word⟩
    simp only [truncateClosedDecInput, encDecInput, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, size, hin]
    have htake := List.length_take_le (closedDecCutoff S lam) word
    omega
  have htimeDec : PolyBounded size (fun x => Td (truncateClosedDecInput S (input x))) := hTd.comp hlen
  have htimeCut : PolyBounded size (fun x => Tc (size x)) := hTc'.comp PolyBounded.self
  have htime := (PolyBounded.const C).mul
    ((((PolyBounded.self.add hsk).add htimeCut).add htimeDec).add (PolyBounded.const 1))
  obtain ⟨c, d, hb⟩ := htime.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, _, _, hmachine, fun _ a ha => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, encUnary_apply, List.length_replicate] using
      hb (⟨a, ha⟩ : Supported)

end LevelledHE.Lib.Costs

end
