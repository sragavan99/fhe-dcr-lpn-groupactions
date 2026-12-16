module

public import LevelledHE.Lib.GSetupAlt.BundleMachine
public import LevelledHE.Lib.GSetupAlt.ParameterMachine
import LevelledHE.Lib.GSetup.DescriptionBounds
import LevelledHE.Lib.GLevelled.KeySupport
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G
open Cslib.Encoding (length_encProd)

private abbrev DecInput := ℕ × List Bool × List Bool

private abbrev encDec : DecInput ↪ List Bool := encProd encUnary (encProd encBits encBits)

theorem params_b_unary :
    ComputableInPolyTime (fun lam => (G.params lam).b) encUnary encUnary :=
  Lib.Efficiency.unary_of_polyBounded (params_b_binary.comp unary_to_binary) id'
    (PolyBounded.of_polynomiallyBounded _ GSetup.params_b_polynomiallyBounded)

theorem params_nu_unary :
    ComputableInPolyTime (fun lam => (G.params lam).nu) encUnary encUnary := by
  refine binary_to_unary_bounded (params_nu_binary.comp unary_to_binary)
    (unary_mul' (const 2) (unary_add'
      (unary_mul' (const (2 ^ 16)) (unary_add'
        ((unary_pow 2).comp (unary_add' id' (const 2))) (const 1)))
      (const 1))) ?_
  intro lam
  let p := G.params lam
  change p.nu ≤ 2 * (2 ^ 16 * ((lam + 2) ^ 2 + 1) + 1)
  have hv : p.v ≤ lam + 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hpow : p.v ^ 2 ≤ (lam + 2) ^ 2 := Nat.pow_le_pow_left hv 2
  exact (Nat.two_pow_clog_two_le _).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hpow 1)) 1))

theorem levelledOutputWidth_unary :
    ComputableInPolyTime (fun lam => levelledOutputWidth (G.params lam)) encUnary encUnary :=
  unary_mul' params_nu_unary (laneWidth_unary.comp params_b_unary)

private def decryptWith (b nu : ℕ → ℕ) (x : DecInput) : Bool :=
  levelledDec ⟨b x.1⟩ (nu x.1) x.2.1 x.2.2

private abbrev decryptAt : DecInput → Bool :=
  decryptWith (fun lam => (G.params lam).b) (fun lam => (G.params lam).nu)

private theorem decryptOn_eq (F : ActionFamily) : (levelledScheme F).decryptOn = decryptAt := by
  funext x
  unfold QuantumScheme.decryptOn levelledScheme decryptAt decryptWith Params.grid
  rfl

private theorem decryptWith_polyTime {b nu : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hnu : ComputableInPolyTime nu encUnary encUnary) :
    ComputableInPolyTime (decryptWith b nu) encDec encBool := by
  have hlam := fst encUnary (encProd encBits encBits)
  have ht := snd encUnary (encProd encBits encBits)
  exact levelledDec_polyTime.comp ((hb.comp hlam).prod ((hnu.comp hlam).prod ht))

private theorem decryptAt_polyTime : ComputableInPolyTime decryptAt encDec encBool :=
  decryptWith_polyTime params_b_unary params_nu_unary

theorem levelledDecrypt_polyTime (F : ActionFamily) :
    ComputableInPolyTime (levelledScheme F).decryptOn
      (encProd encUnary (encProd encBits encBits)) encBool := by
  rw [decryptOn_eq]
  exact decryptAt_polyTime

private def decCutoff (lam : ℕ) : ℕ := levelledOutputWidth (G.params lam) + 1

private def truncateDecInput (limit : ℕ → ℕ) (x : DecInput) : DecInput :=
  (x.1, x.2.1, x.2.2.take (limit x.1))

private theorem decCutoff_unary :
    ComputableInPolyTime decCutoff encUnary encUnary :=
  unary_add' levelledOutputWidth_unary (const 1)

private theorem levelledDec_take (p : Grid) (count : ℕ) (sk word : List Bool) :
    levelledDec p count sk (word.take (count * laneWidth p + 1)) =
      levelledDec p count sk word := by
  by_cases h : word.length ≤ count * laneWidth p + 1
  · rw [List.take_of_length_le h]
  · have hlen : word.length ≠ count * laneWidth p := by omega
    have hmin : min (count * laneWidth p + 1) word.length = count * laneWidth p + 1 :=
      Nat.min_eq_left (by omega)
    simp [levelledDec, decodeBundle, decodeBundleWith, hlen, hmin]

private theorem decryptWith_take (b nu : ℕ → ℕ) (x : DecInput) :
    decryptWith b nu (x.1, x.2.1, x.2.2.take (nu x.1 * laneWidth ⟨b x.1⟩ + 1)) =
      decryptWith b nu x := by
  exact levelledDec_take ⟨b x.1⟩ (nu x.1) x.2.1 x.2.2

private theorem decrypt_take (x : DecInput) :
    decryptAt (truncateDecInput decCutoff x) = decryptAt x :=
  decryptWith_take (fun lam => (G.params lam).b) (fun lam => (G.params lam).nu) x

private theorem dec_detTimedOn_of_prefix {dec : DecInput → Bool} {limit skWidth : ℕ → ℕ}
    (hdec : ComputableInPolyTime dec encDec encBool)
    (hlimit : ComputableInPolyTime limit encUnary encUnary)
    (hskWidth : PolynomiallyBounded skWidth)
    (htruncate : ∀ x, dec (truncateDecInput limit x) = dec x) :
    ∃ P : Polynomial ℕ,
      DetTimedOn encDec encBool dec
        (fun _ : ℕ => {x | x.2.1.length = skWidth x.1}) (fun _ x => P.eval x.1) := by
  obtain ⟨Tc, Sc, hTc, _, hcut⟩ := hlimit.exists_computableInO
  obtain ⟨Td, _, hTd, _, hdec⟩ := hdec.exists_computableInO
  have hTc' : PolyBounded (fun lam : ℕ => lam) Tc := by
    simpa only [encUnary_apply, List.length_replicate] using hTc
  have hprefix : ComputableInO (truncateDecInput limit) encDec encDec
      (fun x => (encUnary x.1).length + (encBits x.2.1).length + Tc x.1)
      (fun x => (encUnary x.1).length + (encBits x.2.1).length + Sc x.1) :=
    Lib.EfficiencyAlt.takeAfterTwoFrames encBits hcut
  have hmachine := (hdec.comp hprefix).of_enc_eq
    (encC := encBool) (g := dec) (fun x => congrArg encBool (htruncate x).symm)
  obtain ⟨C, hmachine, _⟩ := hmachine
  let Supported := {x : DecInput // x.2.1.length = skWidth x.1}
  let size (x : Supported) := x.1.1
  have hb := PolyBounded.of_polynomiallyBounded size hskWidth
  have hlimit' : PolyBounded size (fun x => limit (size x)) := by
    have hc : PolyBounded (fun lam : ℕ => lam) limit := by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_apply]
        using hlimit.polyBounded_length
    exact hc.comp PolyBounded.self
  have hsk : PolyBounded size (fun x => (encBits x.1.2.1).length) :=
    hb.mono (fun x => x.2.le)
  have hlen : PolyBounded size (fun x => (encDec (truncateDecInput limit x.1)).length) := by
    refine (((((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hsk)).add hlimit').add (PolyBounded.const 2)).mono ?_
    intro x
    simp only [truncateDecInput, encDec, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate, size]
    have htake := List.length_take_le (limit x.1.1) x.1.2.2
    omega
  have htimeDec : PolyBounded size (fun x => Td (truncateDecInput limit x.1)) := hTd.comp hlen
  have htimeCut : PolyBounded size (fun x => Tc (size x)) := hTc'.comp PolyBounded.self
  have htime := (PolyBounded.const C).mul
    ((((PolyBounded.self.add hsk).add htimeCut).add htimeDec).add (PolyBounded.const 1))
  obtain ⟨c, d, hbnd⟩ := htime.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, _, _, hmachine, fun _ x hx => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, encUnary_apply, List.length_replicate] using
      hbnd (⟨x, hx⟩ : Supported)

/-- The machine reads at most one bit beyond the prescribed ciphertext width. Its polynomial
clock depends only on the security parameter for secret words of the prescribed length. -/
theorem levelledDec_detTimedOn_width (F : ActionFamily) :
    ∃ P : Polynomial ℕ,
      DetTimedOn (encProd encUnary (encProd encBits encBits)) encBool (levelledScheme F).decryptOn
        (fun _ : ℕ => {x | x.2.1.length = (G.params x.1).b}) (fun _ x => P.eval x.1) := by
  rw [decryptOn_eq]
  exact dec_detTimedOn_of_prefix decryptAt_polyTime decCutoff_unary
    GSetup.params_b_polynomiallyBounded decrypt_take

/-- The sharp decryption clock from the levelled efficiency statement. -/
theorem levelledDec_detTimedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ,
      DetTimedOn (encProd encUnary (encProd encBits encBits)) encBool (levelledScheme F).decryptOn
        (fun L : ℕ => {x | (levelledScheme F).SupportedKey x.1 L
          P2.QuantumKeys.secretKey x.2.1}) (fun _ x => P.eval x.1) := by
  obtain ⟨P, T, S, hmachine, hbound⟩ := levelledDec_detTimedOn_width F
  refine ⟨P, T, S, hmachine, fun L x hx => hbound L x ?_⟩
  obtain ⟨keys, hkeys, hsecret⟩ := hx
  change x.2.1.length = (G.params x.1).b
  rw [← hsecret]
  exact GLevelled.levelledKeyLaw_secret_width F (G.params x.1) L keys hkeys

/-- The sharp clock also certifies the stated bound in the length of the whole encoding. -/
theorem levelledDec_wholeInput_detTimedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ,
      DetTimedOn (encProd encUnary (encProd encBits encBits)) encBool (levelledScheme F).decryptOn
        (fun index : ℕ × ℕ => {x | x.1 = index.1 ∧ (levelledScheme F).SupportedKey index.1 index.2
          P2.QuantumKeys.secretKey x.2.1})
        (fun _ x => P.eval ((encProd encUnary (encProd encBits encBits)) x).length) := by
  obtain ⟨P, T, S, hmachine, hbound⟩ := levelledDec_detTimedOn F
  refine ⟨P, T, S, hmachine, fun index x hx => ?_⟩
  have hkey : (levelledScheme F).SupportedKey x.1 index.2 P2.QuantumKeys.secretKey x.2.1 := by
    rw [hx.1]
    exact hx.2
  apply (hbound index.2 x hkey).trans (Polynomial.eval_mono P ?_)
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  omega

end LevelledHE.Lib.GSetupAlt
end
