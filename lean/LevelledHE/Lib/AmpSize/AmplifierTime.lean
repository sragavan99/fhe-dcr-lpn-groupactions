module

public import LevelledHE.Lib.AmpSize.AssemblyWords
public import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTimeTyped
import LevelledHE.Lib.AmpSizeAlt.TrialTime
import LevelledHE.Lib.AmpSizeAlt.MainClockBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-! Combine the closed preparation, trial loop and input conversion clocks. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Encoding (length_encProd undelimit undelimit_delimit_append)
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSizeAlt

private theorem length_encNat_eq_size (x : ℕ) : (encNat x).length = x.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem length_encAdvContext_le {k s : ℕ} {a : List Bool}
    (hk : k ≤ s) (ha : a.length ≤ s) :
    (encAdvContext (k, a)).length ≤ 3 * (s + 1) := by
  simp only [encAdvContext, length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
  omega

set_option maxHeartbeats 800000 in
/-- Compose the tidy input parser, pre-trial preparation and trial loop. The typed clock
counts the shared preparation and all trials with one linear factor for retained advice and
the fixed adversary's call time. -/
theorem exists_tidy_amplifierWords (D : AdvisedTest) :
    ∃ (t : ((ℕ × List Bool) × List Bool) → ℕ) (C d : ℕ),
      ComputesTidilyInTimeOn (Operation := Empty) encAdvisedInput encBool t
        (fun p => ProbOracleComp.sample (amplifierWords D p)) ∧
      ∀ (r n reps trials threshold cutoff k : ℕ) [Fact r.Prime],
        r ≤ n → reps.size ≤ 4 * n + 20 → trials.size ≤ n + 5 →
        threshold.size ≤ 4 * n + 20 → cutoff < 2 ^ n →
        ∀ (a : List Bool) (A : Matrix (Fin (ampSamples n)) (Fin n) (ZMod r))
          (o : Fin (ampSamples n) → ZMod r) (s : ℕ),
        k ≤ s → a.length ≤ s →
        (∀ x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)), D.time ((k, a), x) ≤ s) →
        t ((n, encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a),
          encLPNInput r (ampSamples n) n (A, o)) ≤
          C * (n + 1) ^ d * (reps + 1) * (trials + 1) * (s + 1) := by
  obtain ⟨tTrial, cTrial, dTrial, hTidyTrial, hTrialTime⟩ := exists_tidy_trialWords D
  obtain ⟨q, cLoop, hqPoly, hTidyLoop⟩ := exists_tidy_trialLoopWords D hTidyTrial
  obtain ⟨cQ, dQ, hqBound⟩ := hqPoly.exists_le
  obtain ⟨tPrep, cPrep, dPrep, hTidyPrep, hPrepTime⟩ := exists_tidy_prepareAmplifierWords D
  obtain ⟨cDecode, dDecode, hDecode⟩ := computableInO_decodeAmplifierInput
  let tLoop (p : PreparedAmplifierInput) := cLoop * (q p.1 + (encAdvContext p.2).length +
    ((trialNumber p.1 + 1) * (tTrial p + 2 * (encNat (trialNumber p.1)).length +
      (encPreparedAmplifierInput p).length + 5)) + 1)
  have hLoop : ComputesTidilyInTimeOn (Operation := Empty) encPreparedAmplifierInput encBool tLoop
      (fun p => ProbOracleComp.sample (trialLoopWords D p)) := hTidyLoop
  obtain ⟨cOuter, hTidyOuter⟩ := exists_tidy_preprocess_inO
    (tidy_bind_closed hTidyPrep hLoop) hDecode
  let cLocal := cQ * 10101 ^ dQ + cTrial + 20223
  let d := dTrial + 10 * dQ + dPrep + 10 * dDecode + 10
  let C := cOuter * (cDecode * 5000 ^ dDecode + 20006 + 5 * cPrep + cLoop * cLocal + 10)
  refine ⟨_, C, d, hTidyOuter, ?_⟩
  intro r n reps trials threshold cutoff k hPrime hr hreps htrials hthreshold hcutoff a A o s hk ha hcall
  let data (y : Fin (ampSamples n) → ZMod r) := amplifierDataWords r n reps trials threshold cutoff A y
  let W := (n + 1) ^ d * (reps + 1) * (s + 1)
  let V := (trials + 1) * W
  have hd (e : ℕ) (he : e ≤ d) : (n + 1) ^ e ≤ (n + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  have hDim : (n + 1) ^ d ≤ W :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos reps)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s))
  have hWV : W ≤ V := Nat.le_mul_of_pos_left _ (Nat.succ_pos trials)
  have hsW : s + 1 ≤ W :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _))
  have h1 : 1 ≤ W := (Nat.succ_pos s).trans_le hsW
  have hDim10 : (n + 1) ^ 10 ≤ W := (hd 10 (by dsimp [d]; omega)).trans hDim
  have hn1 : n + 1 ≤ W := by
    simpa only [pow_one] using (hd 1 (by dsimp [d]; omega)).trans hDim
  have hLoopTime : supportClock (prepareAmplifierWords D (data o, (k, a))) tLoop ≤
      cLoop * cLocal * V := by
    apply supportClock_le
    intro p hp
    obtain ⟨ref, oTop, href, rfl⟩ := support_prepareAmplifierWords D reps trials threshold cutoff k a A o hp
    let small : TrialSmall := (ref, data oTop)
    let p : PreparedAmplifierInput := (small, (k, a))
    have hsmall := length_encTrialSmall_words_le hr hreps htrials hthreshold hcutoff href A oTop
    have hBase : (encTrialSmall small).length + 1 ≤ 10101 * (n + 1) ^ 10 := by
      have hpos : 1 ≤ (n + 1) ^ 10 := Nat.pow_pos (Nat.succ_pos _)
      change (encTrialSmall small).length ≤ _ at hsmall
      omega
    have hq : q small ≤ (cQ * 10101 ^ dQ) * W := calc
      _ ≤ cQ * ((encTrialSmall small).length + 1) ^ dQ := hqBound small
      _ ≤ cQ * (10101 * (n + 1) ^ 10) ^ dQ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBase _)
      _ = (cQ * 10101 ^ dQ) * (n + 1) ^ (10 * dQ) := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ ((hd _ (by dsimp [d]; omega)).trans hDim)
    have hsmallW : (encTrialSmall small).length ≤ 10100 * W :=
      hsmall.trans (Nat.mul_le_mul_left _ hDim10)
    have hAdv : (encAdvContext (k, a)).length ≤ 3 * W :=
      (length_encAdvContext_le hk ha).trans (Nat.mul_le_mul_left _ hsW)
    have hPrepared : (encPreparedAmplifierInput p).length ≤ 20204 * W := by
      change ((encProd encTrialSmall encAdvContext) (small, (k, a))).length ≤ _
      rw [length_encProd]
      change 2 * (encTrialSmall small).length + 1 + (encAdvContext (k, a)).length ≤ _
      omega
    have hTrialLen : (encNat trials).length ≤ 5 * W := by
      rw [length_encNat_eq_size]
      omega
    have hTime : tTrial p ≤ cTrial * W := calc
      _ ≤ cTrial * (n + 1) ^ dTrial * (reps + 1) * (s + 1) :=
        hTrialTime r n reps trials threshold cutoff ref k a s A oTop hr hreps htrials hthreshold
          hcutoff href hk ha hcall
      _ ≤ cTrial * (n + 1) ^ d * (reps + 1) * (s + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (hd _ (by dsimp [d]; omega))))
      _ = _ := by dsimp only [W]; ring
    change cLoop * (q small + (encAdvContext (k, a)).length +
      ((trials + 1) * (tTrial p + 2 * (encNat trials).length +
        (encPreparedAmplifierInput p).length + 5)) + 1) ≤ _
    have hIter : tTrial p + 2 * (encNat trials).length +
        (encPreparedAmplifierInput p).length + 5 ≤ (cTrial + 20219) * W := by
      rw [Nat.add_mul]
      omega
    have hInit : q small + (encAdvContext (k, a)).length + 1 ≤ (cQ * 10101 ^ dQ + 4) * W := by
      rw [Nat.add_mul]
      omega
    calc
      _ = cLoop * ((q small + (encAdvContext (k, a)).length + 1) +
          ((trials + 1) * (tTrial p + 2 * (encNat trials).length +
            (encPreparedAmplifierInput p).length + 5))) := by ring
      _ ≤ cLoop * (((cQ * 10101 ^ dQ + 4) * W) + (trials + 1) * ((cTrial + 20219) * W)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hInit (Nat.mul_le_mul_left _ hIter))
      _ ≤ cLoop * (((cQ * 10101 ^ dQ + 4) * V) + (trials + 1) * ((cTrial + 20219) * W)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWV) _)
      _ = _ := by dsimp only [cLocal, V]; ring
  let inp := ((n, encodeAmplifierAdvice r (ampSamples n) reps trials threshold cutoff k a),
    encLPNInput r (ampSamples n) n (A, o))
  have hInput : decodeAmplifierInput inp = (data o, (k, a)) :=
    decodeAmplifierInput_encode r (ampSamples n) n reps trials threshold cutoff k a A o
  let header := encList encNat [r, ampSamples n, reps, trials, threshold, cutoff]
  let L := n + header.length + inp.2.length + 1
  have hL : L ≤ 5000 * (n + 1) ^ 10 :=
    length_ampInputArithmetic_le hr hreps htrials hthreshold hcutoff A o
  have hHeader : undelimit inp.1.2 = header := by
    simp only [inp, header, encodeAmplifierAdvice, encProd_apply, undelimit_delimit_append]
  have hEnc : (encAdvisedInput inp).length ≤ 20006 * V := by
    have hWV' := hDim10.trans hWV
    have hsV := hsW.trans hWV
    change ((encProd (encProd encUnary encBits) encBits) inp).length ≤ _
    rw [length_encProd, length_encProd, encUnary_apply, List.length_replicate, encBits_apply, encBits_apply]
    have hAdvice : inp.1.2.length = 2 * header.length + 1 + (2 * k + 1 + a.length) := by
      simp only [inp, header, encodeAmplifierAdvice, length_encProd, encUnary_apply,
        List.length_replicate, encBits_apply]
    rw [hAdvice]
    dsimp only [L] at hL
    change 2 * (2 * n + 1 + (2 * header.length + 1 + (2 * k + 1 + a.length))) + 1 +
      inp.2.length ≤ _
    omega
  have hDecodeTime : cDecode * (inp.1.1 + (undelimit inp.1.2).length + inp.2.length + 1) ^ dDecode ≤
      (cDecode * 5000 ^ dDecode) * V := by
    rw [hHeader]
    change cDecode * L ^ dDecode ≤ _
    calc
      _ ≤ cDecode * (5000 * (n + 1) ^ 10) ^ dDecode :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ = (cDecode * 5000 ^ dDecode) * (n + 1) ^ (10 * dDecode) := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ ((hd _ (by dsimp [d]; omega)).trans (hDim.trans hWV))
  have hPrepBound : tPrep (data o, (k, a)) ≤ cPrep * V := calc
    _ ≤ cPrep * (n + 1) ^ dPrep * (reps + 1) * (s + 1) :=
      hPrepTime r n reps trials threshold cutoff k hr hreps htrials hthreshold hcutoff a A o s hk ha hcall
    _ ≤ cPrep * (n + 1) ^ d * (reps + 1) * (s + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (hd _ (by dsimp [d]; omega))))
    _ = cPrep * W := by dsimp only [W]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hWV
  change cOuter * (cDecode * (inp.1.1 + (undelimit inp.1.2).length + inp.2.length + 1) ^ dDecode +
    (encAdvisedInput inp).length + (5 * tPrep (decodeAmplifierInput inp) +
      supportClock (prepareAmplifierWords D (decodeAmplifierInput inp)) tLoop + 9) + 1) ≤ _
  rw [hInput]
  calc
    _ ≤ cOuter * ((cDecode * 5000 ^ dDecode) * V + 20006 * V +
        (5 * (cPrep * V) + (cLoop * cLocal) * V + 9 * V) + V) := by
      have hV := h1.trans hWV
      gcongr
      exact Nat.le_mul_of_pos_right _ hV
    _ = C * (n + 1) ^ d * (reps + 1) * (trials + 1) * (s + 1) := by
      dsimp only [C, V, W]
      ring

end LevelledHE.Lib.AmpSize

end
