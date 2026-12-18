module

public import LevelledHE.Lib.SEInfraAlt.ReadKernel
public import LevelledHE.Lib.SECircuit.ParamPrimes
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Polynomial Turing.MultiTapeTM ComputableInPolyTime
open SE
open SECircuit

abbrev encGivenRead : ReadInput × List ℕ ↪ List Bool := encProd encSEReadInput encSECoins

theorem readParamsEll_unary :
    ComputableInPolyTime (fun lam => (SE.params lam).ell) encUnary encUnary :=
  paramEll_unary.comp Efficiency.unary_logLam

theorem readParamsT_unary :
    ComputableInPolyTime (fun lam => (SE.params lam).t) encUnary encUnary :=
  paramT_unary.comp Efficiency.unary_logLam

private abbrev ReadKernelInput := (ReadInput × List ℕ) × ℕ
private abbrev encReadKernelInput : ReadKernelInput ↪ List Bool := encProd encGivenRead encUnary

private def readWeight (p : ReadKernelInput) (j : ℕ) : ℕ :=
  let a := p.1.1
  let q := SE.params a.lam
  seChecksumWeightNat q.Plist q.Q a.N a.pair (min p.2 a.P) j

private theorem readWeight_polyTime :
    ComputableInPolyTime (fun p : ReadKernelInput × ℕ => readWeight p.1 p.2)
      (encProd encReadKernelInput encUnary) encNat := by
  have hp := id' (encIn := encProd encReadKernelInput encUnary)
  have ha := hp.fst'.fst'.fst'
  have hlam := Efficiency.unary_logLam.comp (encSEReadInput_lam_polyTime ha)
  have hPs := reencodeList (paramPlist_unary.comp hlam) unary_to_binary
  have hQ := paramQ_binary.comp hlam
  have hN := encSEReadInput_N_polyTime ha
  have hc := encSEReadInput_pair_polyTime ha
  have hP := binary_min_unary' hp.fst'.snd' (encSEReadInput_P_polyTime ha)
  refine (seChecksumWeightNat_polyTime.comp
    (hPs.prod (hQ.prod (hN.prod (hc.prod (hP.prod hp.snd')))))).of_enc_eq fun p => ?_
  simp only [readWeight, SE.params, Function.comp_apply]

private def readKernel (p : ReadKernelInput) : List ℤ :=
  let r := p.1.1.r
  centeredReadCoeff r (readWeight p 0) ::
    (List.range (SE.params p.1.1.lam).ell).map fun i =>
      linearReadCoeff r (readWeight p (i + 1)) (p.1.2.getD i 0)

private theorem readKernel_polyTime :
    ComputableInPolyTime readKernel encReadKernelInput (encList encIntBin) := by
  have hp := id' (encIn := encReadKernelInput)
  have hr := encSEReadInput_r_polyTime hp.fst'.fst'
  have he := readParamsEll_unary.comp (encSEReadInput_lam_polyTime hp.fst'.fst')
  have hconst := centeredReadCoeff_polyTime.comp
    (hr.prod (readWeight_polyTime.comp (hp.prod (const 0))))
  have hi := id' (encIn := encProd encReadKernelInput encUnary)
  have hw := readWeight_polyTime.comp (hi.fst'.prod (unary_add' hi.snd' (const 1)))
  have hu := (listGetD (encA := encNat) 0).comp (hi.fst'.fst'.snd'.prod hi.snd')
  have hlinear := linearReadCoeff_polyTime.comp ((hr.comp hi.fst').prod (hw.prod hu))
  exact (cons encIntBin).comp (hconst.prod (mapWithInput (range.comp he) hlinear))

private theorem readKernel_eq (a : ReadInput × List ℕ) :
    readKernel (a, a.1.P) = readComputation a := by
  let π := (SE.params a.1.lam).toTransitionParams
  have hweight (j : Fin (π.ell + 1)) :
      readWeight (a, a.1.P) j.val = SE.checksumWeights π a.1.N a.1.pair a.1.P j := by
    unfold readWeight
    dsimp only
    rw [min_self]
    exact seChecksumWeightNat_eq π a.1.N a.1.pair a.1.P j
      ((SEParams.canonical_lists_sorted (logLam a.1.lam)).1.imp ne_of_lt) rfl
  change _ = readCoefficients π a.1 (SE.readCoinsOf π a.1.r a.2)
  rw [readCoefficients_eq]
  change centeredReadCoeff a.1.r (readWeight (a, a.1.P) 0) :: _ = _
  congr 1
  · exact congrArg (centeredReadCoeff a.1.r) (hweight 0)
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
      rfl
    · intro i hi hj
      have hi' : i < π.ell := by simpa only [List.length_ofFn] using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact congrArg (fun w => linearReadCoeff a.1.r w (a.2.getD i 0))
        (hweight (Fin.succ ⟨i, hi'⟩))

private def readWidth (lam : ℕ) : ℕ :=
  let p := SE.params lam
  4 * p.t + p.ell + p.Plist.sum + p.Rlist.sum

private theorem readWidth_unary : ComputableInPolyTime readWidth encUnary encUnary := by
  have hP := unary_sum.comp (paramPlist_unary.comp Efficiency.unary_logLam)
  have hR := unary_sum.comp (paramRlist_unary.comp Efficiency.unary_logLam)
  refine (unary_add'
    (unary_add' (unary_add' (unary_mul' (const 4) readParamsT_unary) readParamsEll_unary) hP) hR).of_enc_eq fun lam => ?_
  simp only [readWidth, SE.params, Function.comp_apply]

theorem exists_readWidthBounds :
    ∃ B : Polynomial ℕ, ∀ lam, 4 * (SE.params lam).t ≤ B.eval lam ∧
      (SE.params lam).ell ≤ B.eval lam ∧
      (∀ P ∈ (SE.params lam).toTransitionParams.P, P ≤ B.eval lam) ∧
      (∀ r ∈ (SE.params lam).toTransitionParams.R, r ≤ B.eval lam) := by
  obtain ⟨B, h⟩ := readWidth_unary.exists_polynomial_eval_length_le X
  refine ⟨B, fun lam => ?_⟩
  have hl := h lam
  simp only [eval_X, encUnary_apply, List.length_replicate, readWidth] at hl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro P hP
    have hp := List.le_sum_of_mem (List.mem_toFinset.mp hP)
    omega
  · intro r hr
    have hp := List.le_sum_of_mem (List.mem_toFinset.mp hr)
    omega

private theorem length_encNat_le_value (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le_self n

theorem seKeyResidue_length_le {π : SE.TransitionParams} {N c : ℕ}
    (hN : IsKeyModulus π N) (hc : c < N ^ 2) :
    (encNat c).length ≤ 4 * π.t := by
  have hs : N ^ 2 < 2 ^ (4 * π.t) := by
    rw [show 4 * π.t = (2 * π.t) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hN.2.2.1 (by decide)
  exact length_encNat_le_of_lt_two_pow (hc.trans hs)

private theorem readDrawn_length_le (B : ℕ) (a : ReadInput)
    (h : ReadDrawnSupported a) (ht : 4 * (SE.params a.lam).t ≤ B) (hP : a.P ≤ B) (hr : a.r ≤ B) :
    (encSEReadInput a).length ≤ 2 * a.lam + 16 * B + 8 := by
  obtain ⟨_, hN, hc, _, _⟩ := h
  have hNlen := (length_encNat_le_of_lt_two_pow hN.2.2.1).trans (show 2 * (SE.params a.lam).t ≤ B by omega)
  have hleft := (seKeyResidue_length_le hN hc.1).trans ht
  have hright := (seKeyResidue_length_le hN hc.2).trans ht
  have hPlen := (length_encNat_le_value a.P).trans hP
  have hrlen := (length_encNat_le_value a.r).trans hr
  simp only [encSEReadInput_apply, encSEReadInputFields, encSEPair, length_encProd, encUnary_apply,
    List.length_replicate]
  omega

/-- Input length bound for the read coin-sampling step. -/
theorem exists_readDrawn_length_le :
    ∃ p : Polynomial ℕ, ∀ a : ReadInput, ReadDrawnSupported a →
      (encSEReadInput a).length ≤ p.eval a.lam := by
  obtain ⟨B, hB⟩ := exists_readWidthBounds
  refine ⟨2 * X + 16 * B + 8, fun a ha => ?_⟩
  obtain ⟨ht, _, hP, hr⟩ := hB a.lam
  simp only [eval_add, eval_mul, eval_X, eval_ofNat]
  exact readDrawn_length_le _ a ha ht (hP _ ha.2.2.2.1) (hr _ ha.2.2.2.2)

/-- The given-coin read is computed on every typed input. Only the clock bound uses the
read support, because the binary discrete-log argument becomes a unary loop budget. -/
theorem readComputation_timed :
    ∃ p : Polynomial ℕ, DetTimedOn encGivenRead (encList encIntBin) readComputation
      (fun _ : Unit => {a | ReadSupported a}) (fun _ a => p.eval a.1.lam) := by
  obtain ⟨B, hB⟩ := exists_readWidthBounds
  obtain ⟨L, hL⟩ := exists_readDrawn_length_le
  refine EfficiencyAlt.detTimedOn_with_unary_budget (fun a => a.1.lam)
    (encSEReadInput_P_polyTime (fst encSEReadInput encSECoins))
    readKernel_polyTime [] readKernel_eq (2 * L + 1 + B * (2 * B + 1) + B) ?_
  intro _ a ha
  obtain ⟨hd, hl, hu⟩ := ha
  obtain ⟨_, he, hp, hr⟩ := hB a.1.lam
  have hlen := hL a.1 hd
  have hP := hp _ hd.2.2.2.1
  have hcoin : (encSECoins a.2).length ≤ B.eval a.1.lam * (2 * B.eval a.1.lam + 1) :=
    (length_encList_le encNat a.2 fun c hc =>
      (length_encNat_le_value c).trans ((hu c hc).le.trans (hr _ hd.2.2.2.2))).trans
      (Nat.mul_le_mul_right _ (hl.trans_le he))
  simp only [length_encProd, eval_add, eval_mul, eval_ofNat, eval_one]
  omega

end LevelledHE.Lib.SEInfraAlt

end
