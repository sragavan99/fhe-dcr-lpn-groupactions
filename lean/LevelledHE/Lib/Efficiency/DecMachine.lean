module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import LevelledHE.Lib.Efficiency.KeyGenLengthSupport
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.DecMachineLanes
import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
import LevelledHE.Sanity.LevelledMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! The deterministic decryption machine reads only the ciphertext prefix used by the lanes.
Adapted from the first version's `Lib/EfficiencyAlt/DecMachine.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Turing.MultiTapeTM EfficiencyAlt
open Cslib.Encoding (length_encProd)
open ComputableInPolyTime

set_option maxRecDepth 2048

private abbrev DecInput := ℕ × SecretKey × List Bool

private noncomputable def decCutoff (S : LevelledSetup) (lam : ℕ) : ℕ :=
  4 * (S.prm lam).t * (S.prm lam).nu

private noncomputable def truncateDecInput (S : LevelledSetup) (a : DecInput) : DecInput :=
  (a.1, a.2.1, a.2.2.take (decCutoff S a.1))

private theorem unary_nu (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encUnary := by
  have hnu := encParamTable_nu_polyTime h
  change ComputableInPolyTime (fun lam => (S.prm lam).nu) encUnary encNat at hnu
  exact Efficiency.unary_of_polyBounded hnu id' (Efficiency.polyBounded_nu S)

private theorem decCutoff_polyTime (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (decCutoff S) encUnary encUnary :=
  unary_mul' (unary_mul' (const 4) (Efficiency.unary_t_at_lambda S h)) (unary_nu S h)

private theorem dec_polyTime (S : LevelledSetup)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun a : DecInput => S.dec a.1 a.2.1 a.2.2) encDecInput encBool := by
  classical
  let encTail := encProd encSecretKey encBits
  have hlam := fst encUnary encTail
  have htail := snd encUnary encTail
  have hsk := htail.fst'
  have hword := htail.snd'
  have hfactors := (encSecretKey_factors_payload?_polyTime.comp hsk).optionGetDWithInput (const (0, 0))
  have hN := binary_mul' hfactors.fst' hfactors.snd'
  have hD := decExpOfFactors_polyTime.comp hfactors
  have hwidth := (unary_mul' (const 4) (Efficiency.unary_t_at_lambda S h)).comp hlam
  have hnu := (unary_nu S h).comp hlam
  have hlanes := decLanes_polyTime.comp (hN.prod (hD.prod (hwidth.prod (hnu.prod hword))))
  have hclear := (headD (encA := encBool) (encL := encBits) false).comp hword
  have htests := (encParamTable_testsPass_polyTime h).comp hlam
  refine (ite htests (ite (hN.decide_eq' (const 0)) (const false) hlanes) hclear).of_enc_eq ?_
  rintro ⟨lam, sk, word⟩
  by_cases ht : S.Tests lam
  · cases sk <;> simp [LevelledSetup.dec, LevelledSetup.paramTable, ht, encSecretKey_factors_payload?,
      decLanes_eq_ofFn]
  · simp [LevelledSetup.dec, LevelledSetup.paramTable, ht]

private theorem drop_take_decCutoff (S : LevelledSetup) (lam : ℕ) (word : List Bool)
    (i : Fin (S.prm lam).nu) :
    (((word.take (decCutoff S lam)).drop (4 * (S.prm lam).t * i)).take (4 * (S.prm lam).t)) =
      (word.drop (4 * (S.prm lam).t * i)).take (4 * (S.prm lam).t) := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left]
  have h := Nat.mul_le_mul_left (4 * (S.prm lam).t) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at h
  unfold decCutoff
  omega

private theorem dec_take_cutoff (S : LevelledSetup) (lam : ℕ) (sk : SecretKey) (word : List Bool) :
    S.dec lam sk (word.take (decCutoff S lam)) = S.dec lam sk word := by
  classical
  by_cases htests : S.Tests lam
  · cases sk with
    | empty => simp only [LevelledSetup.dec, ite_eq_left htests]
    | factors p q =>
      by_cases hN : p * q = 0
      · simp only [LevelledSetup.dec, ite_eq_left htests, ite_eq_left hN]
      · simp only [LevelledSetup.dec, ite_eq_left htests, ite_eq_right hN, drop_take_decCutoff]
  · simp only [LevelledSetup.dec, ite_eq_right htests]
    have ht := Sanity.LevelledMachines.one_le_t S lam
    have hn : 0 < (S.prm lam).nu := by
      change 0 < 2 ^ Nat.clog 2 (4096 * (logLam lam ^ 2 + 1))
      positivity
    have hc : 0 < decCutoff S lam := by unfold decCutoff; positivity
    cases word with
    | nil => simp
    | cons b bs =>
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
      simp [hn]

private theorem supported_secret_length (S : LevelledSetup) (L : ℕ) (a : DecInput)
    (ha : a ∈ S.DecSupported L) : (encSecretKey a.2.1).length ≤ 3 * (S.prm a.1).t + 2 := by
  rcases a with ⟨lam, sk, word⟩
  obtain ⟨keys, hk, rfl⟩ := ha
  rcases (public_secret_key_bounds_of_mem_keyGen hk).2 with h | ⟨p, q, h, hp, hq⟩
  · change (encSecretKey keys.sk).length ≤ _
    rw [h]
    change 1 ≤ _
    omega
  · change (encSecretKey keys.sk).length ≤ _
    rw [h]
    change (true :: encProd encNat encNat (p, q)).length ≤ _
    simp only [List.length_cons, length_encProd, length_encNat_eq_size]
    have hp' := Nat.size_le.mpr hp
    have hq' := Nat.size_le.mpr hq
    omega

/-- Given the machine for the parameter table, Dec has one machine on all typed inputs and a
polynomial time schedule on key-generation support, for arbitrary ciphertext lengths. -/
theorem dec_detTimedOn (S : LevelledSetup)
    (h : ComputableInPolyTime (fun v => S.paramTable (2 ^ v - 2)) encUnary encParamTable) :
    ∃ p : Polynomial ℕ,
      DetTimedOn encDecInput encBool
        (fun a : ℕ × SecretKey × List Bool => S.dec a.1 a.2.1 a.2.2)
        S.DecSupported (fun _ a => p.eval a.1) := by
  have htable := Efficiency.paramTable_at_lambda S h
  obtain ⟨Tc, Sc, hTc, _, hcut⟩ := (decCutoff_polyTime S htable).exists_computableInO
  obtain ⟨Td, Sd, hTd, _, hdec⟩ := (dec_polyTime S htable).exists_computableInO
  have hTc' : PolyBounded (fun lam : ℕ => lam) Tc := by
    simpa only [encUnary_apply, List.length_replicate] using hTc
  have hprefix : ComputableInO (truncateDecInput S) encDecInput encDecInput
      (fun a => (encUnary a.1).length + (encSecretKey a.2.1).length + Tc a.1)
      (fun a => (encUnary a.1).length + (encSecretKey a.2.1).length + Sc a.1) :=
    takeAfterTwoFrames encSecretKey hcut
  have hmachine := (hdec.comp hprefix).of_enc_eq
    (encC := encBool) (g := fun a : DecInput => S.dec a.1 a.2.1 a.2.2) (by
      intro a
      simpa only [Function.comp_apply, truncateDecInput] using
        congrArg encBool (dec_take_cutoff S a.1 a.2.1 a.2.2).symm)
  obtain ⟨C, hmachine, _⟩ := hmachine
  let Supported := Σ L : ℕ, ↥(S.DecSupported L)
  let input (x : Supported) : DecInput := x.2.1
  let size (x : Supported) := (input x).1
  have ht : PolyBounded size (fun x => (S.prm (size x)).t) :=
    (Efficiency.polyBounded_t S).comp PolyBounded.self
  have hn : PolyBounded size (fun x => (S.prm (size x)).nu) :=
    (Efficiency.polyBounded_nu S).comp PolyBounded.self
  have hlimit : PolyBounded size (fun x => decCutoff S (size x)) :=
    ((PolyBounded.const 4).mul ht).mul hn
  have hsk : PolyBounded size (fun x => (encSecretKey (input x).2.1).length) :=
    (((PolyBounded.const 3).mul ht).add (PolyBounded.const 2)).mono
      (fun x => supported_secret_length S x.1 (input x) x.2.2)
  have hlen : PolyBounded size (fun x => (encDecInput (truncateDecInput S (input x))).length) := by
    refine (((((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hsk)).add hlimit).add (PolyBounded.const 2)).mono ?_
    intro x
    rcases hin : input x with ⟨lam, sk, word⟩
    simp only [truncateDecInput, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, size, hin]
    have htake := List.length_take_le (decCutoff S lam) word
    omega
  have htimeDec : PolyBounded size (fun x => Td (truncateDecInput S (input x))) := hTd.comp hlen
  have htimeCut : PolyBounded size (fun x => Tc (size x)) := hTc'.comp PolyBounded.self
  have htime := (PolyBounded.const C).mul
    ((((PolyBounded.self.add hsk).add htimeCut).add htimeDec).add (PolyBounded.const 1))
  obtain ⟨c, d, hb⟩ := htime.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, _, _, hmachine, fun L a ha => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, encUnary_apply, List.length_replicate] using
      hb (⟨L, ⟨a, ha⟩⟩ : Supported)

end LevelledHE.Lib.Efficiency

end
