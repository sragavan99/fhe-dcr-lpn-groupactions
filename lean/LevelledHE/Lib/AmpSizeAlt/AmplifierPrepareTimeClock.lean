module

public import LevelledHE.Lib.AmpSizeAlt.AmplifierPrepareTime
public import LevelledHE.Lib.AmpSize.CountPhases
import CslibFrontier.Tactic.PolyTime

/-! The two pre-trial phases, with a linear charge for the retained advice and the reference calls. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSize

private abbrev encReferenceCountParameters : (ℕ × ReferenceParameters) ↪ List Bool :=
  encProd encNat encReferenceParameters

private theorem computableInPolyTime_amplifierReferenceParameters :
    ComputableInPolyTime amplifierReferenceParameters encAmplifierPreparationData
      encReferenceCountParameters := by
  polytime [amplifierReferenceParameters, encAmplifierPreparationData, encReferenceCountParameters,
    encReferenceParameters]

private def amplifierCountInput (a : DecodedAmplifierInput) : ℕ × (ReferenceParameters × AdvContext) :=
  let p := amplifierReferenceParameters a.1
  (p.1, p.2, a.2)

private noncomputable def retainAmplifierReference (D : AdvisedTest) (a : DecodedAmplifierInput) :
    ProbComp PreparedAmplifierInput :=
  (fun ref => ((ref, a.1), a.2)) <$> experimentCount D cappedReferenceWords (amplifierCountInput a)

private theorem polyBounded_output_length {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolyTime f ei eo) :
    PolyBounded (fun a => (ei a).length) (fun a => (eo (f a)).length) := by
  obtain ⟨_, _, _, hs, hM⟩ := h.exists_computableInO
  obtain ⟨c, hLen⟩ := hM.length_le
  exact (PolyBounded.mul (.const c) (hs.add (.const 1))).mono hLen

/-- The largest scheduled adversary call among the reference draws for this state. -/
noncomputable def amplifierReferenceTime (D : AdvisedTest) (a : DecodedAmplifierInput) : ℕ :=
  supportClock (cappedReferenceWords (amplifierReferenceParameters a.1).2)
    (fun x => D.time (advisedPrefixInput (x, a.2)))

private theorem exists_tidy_retainAmplifierReference (D : AdvisedTest) :
    ∃ (q : AmplifierPreparationData → ℕ) (C : ℕ),
      PolyBounded (fun a => (encAmplifierPreparationData a).length) q ∧
      ComputesTidilyInTimeOn (Operation := Empty) encDecodedAmplifierInput encPreparedAmplifierInput
        (fun a => C * ((amplifierReferenceParameters a.1).1 + 1) *
          (q a.1 + 3 * (encAdvContext a.2).length + amplifierReferenceTime D a + 1))
        (fun a => ProbOracleComp.sample (retainAmplifierReference D a)) := by
  obtain ⟨p, C, hPoly, hCount⟩ := exists_tidy_experimentCount D isPPTOn_cappedReferenceWords
  obtain ⟨q, hq, hPre⟩ := exists_inO_map_left (ec := encAdvContext)
    computableInPolyTime_amplifierReferenceParameters
  let stage := encProd encReferenceCountParameters encAdvContext
  let regroup (a : (ℕ × ReferenceParameters) × AdvContext) : ℕ × (ReferenceParameters × AdvContext) :=
    (a.1.1, a.1.2, a.2)
  have hRegroup : ComputableInDegree regroup stage (encExperimentCountInput encReferenceParameters) 1 1 :=
    (ComputableInDegree.fst encReferenceCountParameters encAdvContext).fst'.prod
      ((ComputableInDegree.fst encReferenceCountParameters encAdvContext).snd'.prod
        (ComputableInDegree.snd encReferenceCountParameters encAdvContext))
  let read (a : DecodedAmplifierInput) := q a.1 + (encDecodedAmplifierInput a).length
  have hprepare : ComputableInO amplifierCountInput encDecodedAmplifierInput
      (encExperimentCountInput encReferenceParameters) read read := by
    apply ((ComputableInO.of_linear hRegroup).comp_linear hPre).mono_le
    all_goals
      intro a
      dsimp only [read]
      change q a.1 + (encAdvContext a.2).length ≤ q a.1 + (encDecodedAmplifierInput a).length
      change _ ≤ q a.1 + ((encProd encAmplifierPreparationData encAdvContext) a).length
      rw [Cslib.Encoding.length_encProd encAmplifierPreparationData encAdvContext a]
      omega
  let ret (a : DecodedAmplifierInput × ℕ) : PreparedAmplifierInput := ((a.2, a.1.1), a.1.2)
  let retLength (a : DecodedAmplifierInput × ℕ) := ((encProd encDecodedAmplifierInput encNat) a).length
  have hpost : ComputableInO ret (encProd encDecodedAmplifierInput encNat) encPreparedAmplifierInput
      retLength retLength :=
    ComputableInO.of_linear (((ComputableInDegree.snd encDecodedAmplifierInput encNat).prod
      (ComputableInDegree.fst encDecodedAmplifierInput encNat).fst').prod
      (ComputableInDegree.fst encDecodedAmplifierInput encNat).snd')
  have hkeep : ComputableInO (fun a => delimit (encDecodedAmplifierInput a))
      encDecodedAmplifierInput encBits read read := by
    apply (ComputableInO.of_linear (ComputableInDegree.of_delimit (fun _ => rfl))).mono_le
    all_goals
      intro a
      exact Nat.le_add_left _ _
  let finish (a : DecodedAmplifierInput) := 2 * (encDecodedAmplifierInput a).length + 1 +
    (encNat (amplifierReferenceParameters a.1).1).length
  obtain ⟨Cret, hRetain⟩ := exists_computesTidily_map_with_retained (keep := id)
    (finish := finish) hCount hprepare hkeep hpost (fun a State oracle s z hz => by
      have hsupp := mem_eval_support_of_runWith_sample
        (experimentCount D cappedReferenceWords (amplifierCountInput a)) oracle s z hz
      have hb : z.1 ≤ (amplifierReferenceParameters a.1).1 := countSuccesses_support_le _ _ hsupp
      dsimp only [retLength, finish, id_eq]
      rw [Cslib.Encoding.length_encProd]
      exact Nat.add_le_add_left (length_encNat_mono hb) _)
  have hEncoded := polyBounded_output_length computableInPolyTime_amplifierReferenceParameters
  have href : PolyBounded (fun a => (encAmplifierPreparationData a).length)
      (fun a => (encReferenceParameters (amplifierReferenceParameters a).2).length) :=
    hEncoded.mono (fun a => by
      change _ ≤ ((encProd encNat encReferenceParameters) (amplifierReferenceParameters a)).length
      rw [Cslib.Encoding.length_encProd encNat encReferenceParameters (amplifierReferenceParameters a)]
      omega)
  have hreps : PolyBounded (fun a => (encAmplifierPreparationData a).length)
      (fun a => (encNat (amplifierReferenceParameters a).1).length) :=
    hEncoded.mono (fun a => by
      change _ ≤ ((encProd encNat encReferenceParameters) (amplifierReferenceParameters a)).length
      rw [Cslib.Encoding.length_encProd encNat encReferenceParameters (amplifierReferenceParameters a)]
      omega)
  let qTotal (a : AmplifierPreparationData) :=
    q a + 6 * (encAmplifierPreparationData a).length + p (amplifierReferenceParameters a).2 +
      2 * (encNat (amplifierReferenceParameters a).1).length + 5
  refine ⟨qTotal, Cret * (C + 1),
    (((hq.add ((PolyBounded.const 6).mul .self)).add (hPoly.comp href)).add
      ((PolyBounded.const 2).mul hreps)).add (.const 5), ?_⟩
  simp only [ret, id_eq, ← ProbOracleComp.sample_map] at hRetain
  apply hRetain.mono
  intro a
  let K := (amplifierReferenceParameters a.1).1
  let B := (encNat K).length
  let V := (encAdvContext a.2).length
  let T := amplifierReferenceTime D a
  let W := qTotal a.1 + 3 * V + T + 1
  have hSmall : read a + finish a + 1 ≤ W := by
    have hLen : (encDecodedAmplifierInput a).length =
        2 * (encAmplifierPreparationData a.1).length + 1 + V :=
      Cslib.Encoding.length_encProd encAmplifierPreparationData encAdvContext a
    dsimp only [W, qTotal, read, finish]
    rw [hLen]
    omega
  have hCall : p (amplifierReferenceParameters a.1).2 + B + V + T + 1 ≤ W := by
    dsimp only [W, qTotal, B, K]
    omega
  have hWide := Nat.le_mul_of_pos_left W (Nat.succ_pos K)
  have hCall' := Nat.mul_le_mul_left C (Nat.mul_le_mul_left (K + 1) hCall)
  change Cret * (read a + C * ((K + 1) *
    (p (amplifierReferenceParameters a.1).2 + B + V + T + 1)) + finish a + 1) ≤
      (Cret * (C + 1)) * (K + 1) * W
  rw [Nat.mul_assoc Cret, Nat.mul_assoc Cret, Nat.mul_assoc (C + 1)]
  apply Nat.mul_le_mul_left
  calc
    _ = (read a + finish a + 1) + C * ((K + 1) *
        (p (amplifierReferenceParameters a.1).2 + B + V + T + 1)) := by ring
    _ ≤ (K + 1) * W + C * ((K + 1) * W) := Nat.add_le_add (hSmall.trans hWide) hCall'
    _ = _ := by ring

private noncomputable def retainAmplifierTopUp (a : DecodedAmplifierInput) :
    ProbComp DecodedAmplifierInput :=
  (fun topped => (topped, a.2)) <$> topUpAmplifierData a.1

private theorem exists_tidy_retainAmplifierTopUp :
    ∃ (q : AmplifierPreparationData → ℕ) (C : ℕ),
      PolyBounded (fun a => (encAmplifierPreparationData a).length) q ∧
      ComputesTidilyInTimeOn (Operation := Empty) encDecodedAmplifierInput encDecodedAmplifierInput
        (fun a => C * (q a.1 + (encAdvContext a.2).length + 1))
        (fun a => ProbOracleComp.sample (retainAmplifierTopUp a)) := by
  obtain ⟨c, d, hTop⟩ := exists_tidy_sample_of_ppt (Op := Empty) isPPTOn_topUpAmplifierData
  obtain ⟨cw, dw, hW⟩ := (isPPTOn_topUpAmplifierData.isOraclePPTOn (Operation := Empty)).length_le
  let width (a : AmplifierPreparationData) := cw * ((encAmplifierPreparationData a).length + 1) ^ dw
  obtain ⟨C, hCopy⟩ := exists_tidy_with_context (ec := encAdvContext) (width := width) hTop
    (fun a State oracle s z hz => hW a State oracle s z.2 z.1 hz)
  let q (a : AmplifierPreparationData) := c * ((encAmplifierPreparationData a).length + 1) ^ d +
    width a + 2 * (encAmplifierPreparationData a).length + 1
  refine ⟨q, C, ?_, ?_⟩
  · dsimp only [q, width]
    exact (((PolyBounded.const c).mul ((PolyBounded.self.add (.const 1)).pow d)).add
      ((PolyBounded.const cw).mul ((PolyBounded.self.add (.const 1)).pow dw))).add
        ((PolyBounded.const 2).mul .self) |>.add (.const 1)
  simp only [← ProbOracleComp.sample_map] at hCopy
  refine hCopy.mono (fun a => ?_)
  apply Nat.mul_le_mul_left
  dsimp only [q]
  rw [Cslib.Encoding.length_encProd encAmplifierPreparationData encAdvContext a]
  omega

/-- The explicit clock charges the top-up phase once and the reference count on supported
intermediate states. Each of the two phases has a separate linear advice-length charge. -/
theorem exists_tidy_prepareAmplifierWords_clock (D : AdvisedTest) :
    ∃ (t : DecodedAmplifierInput → ℕ) (qTop qRef : AmplifierPreparationData → ℕ) (Ctop Cref : ℕ),
      PolyBounded (fun a => (encAmplifierPreparationData a).length) qTop ∧
      PolyBounded (fun a => (encAmplifierPreparationData a).length) qRef ∧
      ComputesTidilyInTimeOn (Operation := Empty) encDecodedAmplifierInput encPreparedAmplifierInput t
        (fun a => ProbOracleComp.sample (prepareAmplifierWords D a)) ∧
      ∀ (a : DecodedAmplifierInput) (B : ℕ),
        (∀ b ∈ (topUpAmplifierData a.1).eval.support,
          Cref * ((amplifierReferenceParameters b).1 + 1) *
            (qRef b + 3 * (encAdvContext a.2).length + amplifierReferenceTime D (b, a.2) + 1) ≤ B) →
        t a ≤ 5 * (Ctop * (qTop a.1 + (encAdvContext a.2).length + 1)) + B + 9 := by
  obtain ⟨qTop, Ctop, hqTop, hTop⟩ := exists_tidy_retainAmplifierTopUp
  obtain ⟨qRef, Cref, hqRef, hRef⟩ := exists_tidy_retainAmplifierReference D
  have h := tidy_bind_closed hTop hRef
  have hLaw (a : DecodedAmplifierInput) :
      retainAmplifierTopUp a >>= retainAmplifierReference D = prepareAmplifierWords D a := by
    simp only [retainAmplifierTopUp, retainAmplifierReference, prepareAmplifierWords,
      bind_map_left, bind_pure_comp, amplifierCountInput, experimentCount]
  simp only [hLaw] at h
  refine ⟨_, qTop, qRef, Ctop, Cref, hqTop, hqRef, h, fun a B hB => ?_⟩
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply supportClock_le
  intro y hy
  rw [retainAmplifierTopUp, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  exact hB b hb

end LevelledHE.Lib.AmpSizeAlt

end
