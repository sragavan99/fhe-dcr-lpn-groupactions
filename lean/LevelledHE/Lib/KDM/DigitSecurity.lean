module

public import LevelledHE.Lib.KDM.DigitPostprocess
public import LevelledHE.Lib.Security.PaillierStepPrimes
public import LevelledHE.Lib.Lanes.KeyEncryption
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- Grouping independent bit encryptions gives the exact digit view, with its original challenge. -/
theorem exbGame_map_digitPostprocess (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) {α θ δ' : ℚ} {lam width : ℕ}
    (htests : SetupTests α θ δ' lam) (hw : 0 < width)
    (hwidth : ∀ N, IsModulus (params α θ δ' lam).t N → 2 ^ width ≤ N) (b : Bool) :
    let P := params α θ δ' lam
    (exbGame α θ δ' lam b).map (fun word => digitPostprocess ((P.t, width), word)) =
      exbDigitGame α θ δ' lam width b := by
  classical
  let P := params α θ δ' lam
  let π := P.toTransitionParams
  let n := 4 * P.t
  let m := n ⌈/⌉ width
  have ht : 64 ≤ P.t := htests.t_ge
  have ht₀ : 0 < P.t := by omega
  have ht₃ : 3 ≤ P.t := by omega
  simp only [exbGame, exbDigitGame, ite_eq_left htests, exponentCiphertextView,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, _root_.PMF.map_bind, _root_.PMF.pure_map]
  apply PMF.bind_congr_on_support
  intro d hd
  let N := d.modulus
  have hN : IsModulus P.t N := Security.isModulus_of_mem_dcrModulusLaw hs ht hd
  have hpos := Lanes.modulus_pos hN
  let _ : NeZero N := ⟨hpos.ne'⟩
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hpos.ne'⟩
  have hN₂ : N ^ 2 < 2 ^ n := (hp P.t N ht₃ hN).2.2.2.2.1
  have hN₁ : N < 2 ^ n := (show N ≤ N ^ 2 by nlinarith).trans_lt hN₂
  let U := (ZMod (N ^ 2))ˣ
  let f (r : Fin n → U) (j : Fin m) : U := exbDigitProduct width j r
  let bits (r : Fin n → U) (i : Fin n) :=
    encrypt N ((exponentBits π N i).toNat : ℤ) (r i)
  let digits (s : Fin m → U) (j : Fin m) :=
    encrypt N (exponentDigit (decExp N π.Q) width j) (s j)
  have hgroup (r : Fin n → U) (j : Fin m) :
      exbDigitProduct width j (bits r) = digits (f r) j :=
    (exbDigit_plaintext hp (π := π) ht₃ hN hw (hwidth N hN) r j).2.2.2
  let output (s : Fin m → U) (c : ℕ) :=
    encExponentCiphertextView P.t ⟨N, fun j => (digits s j).val, c⟩
  have hencode (r : Fin n → U) (c : ℕ) :
      digitPostprocess ((P.t, width), encExponentCiphertextView P.t
        ⟨N, fun i => (bits r i).val, c⟩) = output (f r) c := by
    rw [digitPostprocess_encode ht₀ hN₁ hN₂ (bits r) c]
    simp only [hgroup, output]
    rfl
  let challenge := (drawCleanBit P.t N b).exactEval
  change (PMF.uniformOfFintype (Fin n → U)).bind
      (fun r => challenge.bind (fun c => PMF.pure
        (digitPostprocess ((P.t, width), encExponentCiphertextView P.t
          ⟨N, fun i => (bits r i).val, c⟩)))) =
    (PMF.uniformOfFintype (Fin m → U)).bind (fun s => challenge.bind
      (fun c => PMF.pure (output s c)))
  simp only [hencode]
  rw [← show ((PMF.uniformOfFintype (Fin n → U)).map f) =
       PMF.uniformOfFintype (Fin m → U) from exbDigit_uniform hw, _root_.PMF.bind_map]
  rfl

private theorem nonuniformlyIndistinguishable_map_with_advice {γ : Type}
    {X Y : ℕ → PMF (List Bool)} {enc : γ ↪ List Bool} {parameter : ℕ → γ}
    (hXY : NonuniformlyIndistinguishable X Y)
    (hparameter : PolynomiallyBounded fun n => (enc (parameter n)).length)
    {f : γ × List Bool → List Bool} (hf : ComputableInPolyTime f (encProd enc encBits) encBits) :
    NonuniformlyIndistinguishable (fun n => (X n).map (fun word => f (parameter n, word)))
      (fun n => (Y n).map (fun word => f (parameter n, word))) := by
  intro advice hadv A hA
  let advEnc := encProd enc encBits
  let adv : ℕ → γ × List Bool := fun n => (parameter n, advice n)
  have hAdv : PolynomiallyBounded fun n => (advEnc (adv n)).length := by
    have hs := (((PolynomiallyBounded.const 2).mul hparameter).add (PolynomiallyBounded.const 1))
      |>.add hadv
    simpa only [advEnc, adv, length_encProd, encBits_apply] using hs
  let input := encAdvisedInputWith advEnc
  let h := id' (encIn := input)
  have hf' : ComputableInPolyTime
      (fun a : (ℕ × (γ × List Bool)) × List Bool => f (a.1.2.1, a.2)) input encBits := by
    exact hf.comp (h.fst'.snd'.fst'.prod h.snd')
  have hg : ComputableInPolyTime (fun a : (ℕ × (γ × List Bool)) × List Bool =>
      ((a.1.1, a.1.2.2), f (a.1.2.1, a.2))) input encAdvisedInput :=
    (h.fst'.fst'.prod h.fst'.snd'.snd').prod hf'
  have htest := (hXY (fun n => advEnc (adv n)) hAdv).negligible_encoded
    (test := fun a : (ℕ × (γ × List Bool)) × List Bool =>
      A ((a.1.1, a.1.2.2), f (a.1.2.1, a.2))) (hA.preprocess hg)
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, _root_.PMF.bind_map,
    Function.comp_def, adv] using htest

/-- A positive, admissible digit width may vary nonuniformly with the security parameter. -/
theorem digit_indistinguishable (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) {α θ δ' : ℚ} (hθ : 1 ≤ θ)
    (hbits : NonuniformlyIndistinguishable (fun lam => exbGame α θ δ' lam false)
      (fun lam => exbGame α θ δ' lam true))
    (width : ℕ → ℕ)
    (hwidth : ∀ lam, SetupTests α θ δ' lam → 0 < width lam ∧
      ∀ N, IsModulus (params α θ δ' lam).t N → 2 ^ width lam ≤ N) :
    NonuniformlyIndistinguishable (fun lam => exbDigitGame α θ δ' lam (width lam) false)
      (fun lam => exbDigitGame α θ δ' lam (width lam) true) := by
  classical
  let S : LevelledSetup := ⟨α, θ, δ', fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
  let par (lam : ℕ) : DigitParameters :=
    if SetupTests α θ δ' lam then ((params α θ δ' lam).t, width lam) else (0, 0)
  have hwide : ∀ lam, SetupTests α θ δ' lam → width lam ≤ 4 * (params α θ δ' lam).t := by
    intro lam ht
    let t := (params α θ δ' lam).t
    have ht₆₄ : 64 ≤ t := ht.t_ge
    obtain ⟨d, hd⟩ := (dcrModulusLaw t).support_nonempty
    have hN := Security.isModulus_of_mem_dcrModulusLaw hs ht₆₄ hd
    have hb := (hp t d.modulus (by omega) hN).2.2.2.2.1
    have hN₂ : d.modulus ≤ d.modulus ^ 2 := by
      have hpos := Lanes.modulus_pos hN
      nlinarith
    have hlt := ((hwidth lam ht).2 _ hN).trans_lt (hN₂.trans_lt hb)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt |>.le
  have htBound : PolynomiallyBounded (Main.freshWidth S) :=
    (Main.ciphertextWidth_polyBounded S hθ).mono_of_le (Main.freshWidth_le_ciphertextWidth S)
  have hpar : PolynomiallyBounded fun lam => (encDigitParameters (par lam)).length := by
    apply ((PolynomiallyBounded.const 3).mul htBound |>.add (PolynomiallyBounded.const 1)).mono_of_le
    intro lam
    simp only [encDigitParameters, length_encProd, encUnary_apply, List.length_replicate]
    by_cases ht : SetupTests α θ δ' lam
    · have h := hwide lam ht
      have ht' : S.Tests lam := ht
      simp only [par, ite_eq_left ht, Main.freshWidth, ite_eq_left ht', LevelledSetup.prm, S]
      omega
    · have ht' : ¬S.Tests lam := ht
      simp [par, Main.freshWidth, ht, ht']
  have hmap (b : Bool) (lam : ℕ) :
      (exbGame α θ δ' lam b).map (fun w => digitPostprocess (par lam, w)) =
        exbDigitGame α θ δ' lam (width lam) b := by
    by_cases ht : SetupTests α θ δ' lam
    · simpa only [par, ite_eq_left ht] using
        exbGame_map_digitPostprocess hs hp ht (hwidth lam ht).1 (hwidth lam ht).2 b
    · simp [exbGame, exbDigitGame, ht, par, digitPostprocess_zero]
  simpa only [hmap] using
    nonuniformlyIndistinguishable_map_with_advice hbits hpar digitPostprocess_polyTime

end LevelledHE.Lib.KDM

end
