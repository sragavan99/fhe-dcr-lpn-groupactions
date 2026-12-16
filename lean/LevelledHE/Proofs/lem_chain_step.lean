module

public import LevelledHE.Statements.lem_chain_step
public import LevelledHE.Lib.SecurityFill.ChainBounds
public import LevelledHE.Lib.SecurityFill.Adjacent
public import LevelledHE.Lib.SecurityFill.MaskSimulator
import CslibFrontier.Crypto.Negligible.Dyadic

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.Security Lib.SecurityFill Lib.Secure Lib.SecurityAlt
open scoped NNReal ENNReal

set_option maxHeartbeats 2000000 in
theorem lem_chain_step : Statements.lem_chain_step := by
  classical
  intro εD δ εL α θ δ' hT L hL
  let S₀ : LevelledSetup := ⟨α, θ, δ', fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
  obtain ⟨simP, hSimP, hLawP⟩ := exists_chainPaillierSimulator
  obtain ⟨simM, advM, boundM, lossM, hSimM, hBoundM, hLossM, hLawM⟩ :=
    exists_chainMaskSimulator S₀ hT L hL
  obtain ⟨fmtP, hFmtP, hReplayP⟩ := exists_paillierFormatter
  obtain ⟨fmtM, hFmtM, hReplayM⟩ := exists_maskFormatter
  obtain ⟨timeP, hTimeP, hMachineP⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hSimP
  obtain ⟨timeM, hTimeM, hMachineM⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hSimM
  obtain ⟨cP, dP, hClockP⟩ := hTimeP.exists_le
  obtain ⟨cM, dM, hClockM⟩ := hTimeM.exists_le
  obtain ⟨boundP, hBoundP, hAdviceP⟩ := exists_polynomiallyBounded_paillierAdvice_uniform S₀ hT L hL
  let budget lam := chainDrawBudget (S₀.prm lam) (L lam)
  have hBudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S₀ hT L hL
  let loss lam := (budget lam : ℝ≥0) * chainRequestError lam + lossM lam
  have hLoss : Negligible loss :=
    ((negligible_chainRequestError.mul_polynomiallyBounded hBudget).congr
      (fun lam => mul_comm _ _)).add hLossM
  have hLossPaillier lam :
      (budget lam : ℝ≥0∞) * chainRequestError lam ≤ (loss lam : ℝ≥0∞) := by
    rw [show (loss lam : ℝ≥0∞) =
        (budget lam : ℝ≥0∞) * chainRequestError lam + (lossM lam : ℝ≥0∞) from by
      simp only [loss, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]]
    exact le_self_add
  have hLossMask lam : (lossM lam : ℝ≥0∞) ≤ (loss lam : ℝ≥0∞) := by
    simp only [loss, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact le_add_self
  let size lam := 4 * lam + 2 * (boundP lam + boundM lam) + 2 * (S₀.prm lam).t + 3
  have htSize := Lib.Efficiency.polynomiallyBounded_t S₀
  have hSize : PolynomiallyBounded size := by dsimp only [size]; fun_prop
  let bound lam := boundP lam + boundM lam + cP * (size lam + 1) ^ dP + cM * (size lam + 1) ^ dM
  have hBound : PolynomiallyBounded bound := by dsimp only [bound]; fun_prop
  obtain ⟨p, hp⟩ := hBound.exists_polynomial_le
  let advice lam h b :=
    if h - 1 < chainSlots (S₀.prm lam) (L lam) ∧ S₀.Tests lam then
      match slotAt (S₀.prm lam) (h - 1) with
      | .inl s => paillierAdvice (S₀.prm lam) (logLam lam) (L lam) b s
      | .inr s => encMaskTestAdvice ((s.layer, s.transition, s.primeIndex), advM lam s b)
    else []
  have hAdvice lam h b : (advice lam h b).length ≤ boundP lam + boundM lam := by
    unfold advice
    split
    · rename_i hv
      have hs := slotAt_valid (S₀.prm lam) (L lam) (h - 1) hv.1
      cases he : slotAt (S₀.prm lam) (h - 1) with
      | inl s =>
        rw [he] at hs
        exact (hAdviceP lam b s hs.1).trans (Nat.le_add_right _ _)
      | inr s =>
        rw [he] at hs
        exact (hLawM lam s b hv.2 hs.1).1.trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  have hInputM lam h b : (encAdvisedInput ((lam, advice lam h b), [])).length ≤ size lam := by
    rw [length_chainInput]
    have ha := hAdvice lam h b
    simp only [size, List.length_nil, add_zero]
    omega
  have hInputP lam h b N (hN : IsModulus (S₀.prm lam).t N) :
      (encAdvisedInput ((lam, advice lam h b), encNat N)).length ≤ size lam := by
    rw [length_chainInput]
    have ha := hAdvice lam h b
    have hn := length_modulusEncoding hN
    dsimp only [size]
    omega
  have htimeP lam h b N (hN : IsModulus (S₀.prm lam).t N) :
      timeP ((lam, advice lam h b), encNat N) ≤ p.eval lam := by
    apply (hClockP _).trans
    apply le_trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (Nat.add_le_add_right
      (hInputP lam h b N hN) 1) dP))
    exact (show cP * (size lam + 1) ^ dP ≤ bound lam from by dsimp only [bound]; omega).trans (hp lam).2
  have htimeM lam h b : timeM ((lam, advice lam h b), []) ≤ p.eval lam := by
    apply (hClockM _).trans
    apply le_trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (Nat.add_le_add_right
      (hInputM lam h b) 1) dM))
    exact (show cM * (size lam + 1) ^ dM ≤ bound lam from by dsimp only [bound]; omega).trans (hp lam).2
  refine ⟨p, loss, hLoss, ?_⟩
  intro nandGen identGen S Input
  refine ⟨simP, simM, timeP, timeM, fmtP, fmtM, advice, hMachineP, hMachineM, hTimeP, hTimeM,
    hFmtP, hFmtM, fun lam h b => (hAdvice lam h b).trans ?_, ?_⟩
  · exact (show boundP lam + boundM lam ≤ bound lam from by dsimp only [bound]; omega).trans (hp lam).2
  intro lam hTests h b P π ps hh₁ hh₂ s game input
  have hTests₀ : S₀.Tests lam := hTests
  have hlen : ps.length = chainSlots P (L lam) := length_positions P (L lam)
  have hh₂' : h ≤ chainSlots P (L lam) := hlen ▸ hh₂
  have hh : h - 1 < chainSlots P (L lam) := by omega
  have hslot := slotAt_valid P (L lam) (h - 1) hh
  have hs : s = (slotAt P (h - 1)).elim paillierPosition (maskPosition P) :=
    getD_positions_slotAt P (L lam) (h - 1) hh
  have hgame cut (hc : cut ≤ chainSlots P (L lam)) :
      game cut = chainHybridWord S₀ lam (L lam) b cut := by
    change ((chainSuffixLaw P.t (positions P (L lam)) cut (S₀.chainView lam (L lam) b).exactEval).map
      encChainView) = _
    exact congrArg (PMF.map encChainView) (chainSuffixLaw_eq_chainHybrid S₀ lam (L lam) b hTests₀ cut hc)
  have hhprev : h - 1 ≤ chainSlots P (L lam) := hh.le
  cases hloc : slotAt P (h - 1) with
  | inl loc =>
    rw [hloc] at hslot
    have ha : advice lam h b = paillierAdvice P (logLam lam) (L lam) b loc := by
      have hx : h - 1 < chainSlots (S₀.prm lam) (L lam) ∧ S₀.Tests lam := ⟨hh, hTests₀⟩
      have hl : slotAt (S₀.prm lam) (h - 1) = .inl loc := hloc
      dsimp only [advice]
      rw [ite_eq_left hx, hl]
      rfl
    let sim := fun N => (simP ((lam, advice lam h b), encNat N)).eval
    let format := fmtP ∘ input
    have hSimLaw N : sim N =
        (drawPaillierTemplate P (logLam lam) (L lam) b loc N).run.eval.map
          (paillierOutput P.t loc N b) := by
      simpa only [sim, ha] using hLawP lam P (L lam) b loc N
    have hFormat N v c :
        format (encPaillierInput (N, encChainView v, c)) =
          encChainView (v.setChainCiphertext P.t (paillierPosition loc) c) :=
      congrArg (fun av => fmtP ((lam, av), encPaillierInput (N, encChainView v, c))) ha |>.trans
        (hReplayP lam P.t loc (encPaillierMachineAdvice
          (paillierMachineAdvice P (logLam lam) (L lam) b loc)) N v c)
    have hBound m (hm : m ∈ (dcrModulusLaw P.t).support) : IsModulus P.t m.modulus :=
      isModulus_of_mem_dcrModulusLaw lem_samplers hTests.t_ge hm
    have hSupport m (hm : m ∈ (dcrModulusLaw P.t).support) :
        timeP (input (encNat m.modulus)) ≤ p.eval lam ∧
          ∀ out ∈ (sim m.modulus).support, out.2 < m.modulus ∧
            ∃ aux : View, out.1 = encChainView (aux.setChainCiphertext P.t (paillierPosition loc) 0) ∧
              ∀ c < m.modulus ^ 2, format (encPaillierInput (m.modulus, out.1, c)) =
                encChainView (aux.setChainCiphertext P.t (paillierPosition loc) c) := by
      refine ⟨htimeP lam h b m.modulus (hBound m hm), ?_⟩
      intro out ho
      rw [hSimLaw] at ho
      obtain ⟨hout, aux, he⟩ :=
        paillierOutput_supported P (logLam lam) (L lam) b loc (hBound m hm) ho
      refine ⟨hout, aux, he, fun c _ => ?_⟩
      rw [he, hFormat, setChainCiphertext_replace]
    have hCloseReal : CloseTo (game h) ((paillierRealWord P.t sim).map format) (loss lam : ℝ≥0∞) := by
      have hc := closeTo_paillierFormatter S₀ hT.one_le_theta lam (L lam) b loc hTests₀
        hslot.1 true sim format hSimLaw hFormat
      simp only [ite_true] at hc
      rw [hgame h hh₂', show h = loc.index P + 1 by omega]
      exact hc.mono (hLossPaillier lam)
    have hCloseRandom : CloseTo (game (h - 1)) ((paillierRandomWord P.t sim).map format) (loss lam : ℝ≥0∞) := by
      have hc := closeTo_paillierFormatter S₀ hT.one_le_theta lam (L lam) b loc hTests₀
        hslot.1 false sim format hSimLaw hFormat
      simp only [Bool.false_eq_true, ite_false, add_zero] at hc
      rw [hgame (h - 1) hhprev, ← hslot.2]
      exact hc.mono (hLossPaillier lam)
    -- All three Paillier constructors use the same witness and law.
    dsimp only [s]
    rw [show ps.getD (h - 1) .challenge = paillierPosition loc from by simpa only [hloc, Sum.elim_inl] using hs]
    cases loc <;> exact ⟨hSupport, hCloseReal, hCloseRandom⟩
  | inr loc =>
    rw [hloc] at hslot
    let r := loc.prime P
    have hr : r.Prime := prime_of_mem_transition_rList S₀ lam r (MaskSlot.prime_mem_rList hslot.1)
    let rInst : NeZero r := ⟨hr.ne_zero⟩
    let _ : NeZero (loc.prime (S₀.prm lam)) := rInst
    have ha : advice lam h b =
        encMaskTestAdvice ((loc.layer, loc.transition, loc.primeIndex), advM lam loc b) := by
      have hx : h - 1 < chainSlots (S₀.prm lam) (L lam) ∧ S₀.Tests lam := ⟨hh, hTests₀⟩
      have hl : slotAt (S₀.prm lam) (h - 1) = .inr loc := hloc
      dsimp only [advice]
      rw [ite_eq_left hx, hl]
    let sim := (simM (input [])).eval
    let format := fmtM ∘ input
    have hFormat v (A : Matrix (Fin (4 * P.t)) (Fin (P.d r)) (ZMod r))
        (y : Fin (4 * P.t) → ZMod r) :
        format (encMaskInput r (4 * P.t) (P.d r) (encChainView v, A, y)) =
          encChainView (v.setChainMask loc.layer loc.transition loc.primeIndex
            (List.ofFn fun i => List.ofFn fun j => (A i j).val) (List.ofFn fun i => (y i).val)) :=
      congrArg (fun av => fmtM ((lam, av), encMaskInput r (4 * P.t) (P.d r) (encChainView v, A, y)))
        ha |>.trans (hReplayM lam loc (advM lam loc b) v r (4 * P.t) (P.d r) A y)
    obtain ⟨-, hSupport, hLaw⟩ := hLawM lam loc b hTests₀ hslot.1
    have hSimLaw : CloseTo ((drawMaskAux S₀ lam (L lam) b loc).exactEval.map (maskOutput loc))
        sim (lossM lam : ℝ≥0∞) := by
      simpa only [sim, input, ha] using hLaw
    have hCloseReal : CloseTo (game h) ((maskRealWord r (4 * P.t) (P.d r) (P.tau r) (P.w r) sim).map format)
        (loss lam : ℝ≥0∞) := by
      have hc := closeTo_maskFormatter S₀ lam (L lam) b loc hTests₀ hslot.1 true format sim hSimLaw hFormat
      simp only [ite_true, MaskSlot.stepCut, Bool.toNat_true] at hc
      rw [hgame h hh₂', show h = loc.index P + 1 by omega]
      exact hc.mono (hLossMask lam)
    have hCloseRandom : CloseTo (game (h - 1)) ((maskRandomWord r (4 * P.t) (P.d r) sim).map format)
        (loss lam : ℝ≥0∞) := by
      have hc := closeTo_maskFormatter S₀ lam (L lam) b loc hTests₀ hslot.1 false format sim hSimLaw hFormat
      simp only [Bool.false_eq_true, ite_false, MaskSlot.stepCut, Bool.toNat_false, add_zero] at hc
      rw [hgame (h - 1) hhprev, ← hslot.2]
      exact hc.mono (hLossMask lam)
    have hsl : s = maskPosition P loc := by simpa only [hloc, Sum.elim_inr] using hs
    dsimp only [s]
    rw [show ps.getD (h - 1) .challenge = maskPosition P loc from hsl]
    refine ⟨rInst, htimeM lam h b, ?_, hCloseReal, hCloseRandom⟩
    intro out ho
    have ho' : out ∈ (simM ((lam, encMaskTestAdvice
        ((loc.layer, loc.transition, loc.primeIndex), advM lam loc b)), [])).eval.support := by
      simpa only [sim, input, ha] using ho
    obtain ⟨hlen, hbits, aux, he⟩ := hSupport out ho'
    refine ⟨hlen, hbits, aux, he, fun A y => ?_⟩
    rw [he]
    exact (hFormat _ A y).trans (congrArg encChainView (setChainMask_replace aux _ _ _ _ _ _ _))

end LevelledHE

end
