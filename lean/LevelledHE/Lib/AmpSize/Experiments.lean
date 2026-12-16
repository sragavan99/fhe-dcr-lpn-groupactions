module

public import LevelledHE.Lib.AmpSize.PrefixCall
public import LevelledHE.Lib.AmpSize.ClosedTime
public import LevelledHE.Lib.AmpSizeAlt.DrawTimeRank
public import LevelledHE.Lib.AmpSizeAlt.WordOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-! Prepare and execute the amplifier's reference and coordinate experiments. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open LevelledHE.Lib.AmpSizeAlt
open scoped Matrix

/-- Perform one experiment by drawing a small encoded prefix request and then invoking the advised
test. -/
noncomputable def drawAndCall {α : Type} (D : AdvisedTest) (draw : α → ProbComp PrefixWords)
    (a : α × AdvContext) : ProbComp Bool :=
  draw a.1 >>= fun x => callPrefixWords D (x, a.2)

/-- Charge the polynomial sampling and request preparation on the small input only. The
adversary's input is copied linearly and the call is charged on supported requests. -/
theorem exists_tidy_drawAndCall {α : Type} {enc : α ↪ List Bool}
    (D : AdvisedTest) {draw : α → ProbComp PrefixWords}
    (hdraw : IsPPTOn enc encPrefixWords draw) :
    ∃ (t : α × AdvContext → ℕ) (p : α → ℕ) (c : ℕ),
      PolyBounded (fun x => (enc x).length) p ∧
      ComputesTidilyInTimeOn (Operation := Empty) (encProd enc encAdvContext) encBool t
        (fun a => ProbOracleComp.sample (drawAndCall D draw a)) ∧
      ∀ a, t a ≤ p a.1 + c * ((encAdvContext a.2).length +
        supportClock (draw a.1) (fun x => D.time (advisedPrefixInput (x, a.2))) + 1) := by
  obtain ⟨cD, dD, hD⟩ := exists_tidy_sample_of_ppt (Op := Empty) hdraw
  obtain ⟨cL, dL, hL⟩ := (hdraw.isOraclePPTOn (Operation := Empty)).length_le
  let width (a : α) := cL * ((enc a).length + 1) ^ dL
  have hw (a : α) (x : PrefixWords) (hx : x ∈ (draw a).eval.support) :
      (encPrefixWords x).length ≤ width a := by
    apply hL a Unit (fun op => op.1.elim) () () x
    rw [ProbOracleComp.runWith_sample, PMF.mem_support_map_iff]
    exact ⟨x, hx, rfl⟩
  obtain ⟨cC, dC, hC⟩ := exists_tidy_callPrefixWords D
  obtain ⟨cF, hF⟩ := exists_tidy_with_context (ec := encAdvContext) (width := width) hD
    (fun a State oracle s z hz => hL a State oracle s z.2 z.1 hz)
  simp only [← ProbOracleComp.sample_map] at hF
  have hb := tidy_bind_closed hF hC
  simp only [bind_map_left] at hb
  let p (a : α) :=
    5 * cF * (cD * ((enc a).length + 1) ^ dD + width a + 2 * (enc a).length + 2) +
      cC * (width a + 1) ^ dC + 9
  refine ⟨_, p, 5 * cF + cC, ?_, hb, fun a => ?_⟩
  · dsimp only [p, width]
    exact .add (.add (.mul (.const _) (.add (.add (.add
      (.mul (.const _) (.pow (.add .self (.const _)) _))
      (.mul (.const _) (.pow (.add .self (.const _)) _)))
      (.mul (.const _) .self)) (.const _)))
      (.mul (.const _) (.pow (.add (.mul (.const _) (.pow (.add .self (.const _)) _))
        (.const _)) _))) (.const _)
  · let V := (encAdvContext a.2).length
    let T := supportClock (draw a.1) (fun x => D.time (advisedPrefixInput (x, a.2)))
    have hmax : supportClock ((fun b => (b, a.2)) <$> draw a.1)
        (fun q => cC * (D.time (advisedPrefixInput q) + ((encPrefixWords q.1).length + 1) ^ dC +
          (encAdvContext q.2).length + 1)) ≤ cC * (T + (width a.1 + 1) ^ dC + V + 1) := by
      apply supportClock_le
      intro z hz
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      apply Nat.mul_le_mul_left
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right (hw a.1 x hx) 1) dC
      have hcall : D.time (advisedPrefixInput (x, a.2)) ≤ T := le_supportClock (cost := fun x => D.time (advisedPrefixInput (x, a.2))) hx
      change D.time (advisedPrefixInput (x, a.2)) + ((encPrefixWords x).length + 1) ^ dC + V + 1 ≤ _
      omega
    refine (Nat.add_le_add_right (Nat.add_le_add_left hmax _) _).trans ?_
    rw [Cslib.Encoding.length_encProd]
    dsimp only [p]
    change 5 * (cF * (cD * ((enc a.1).length + 1) ^ dD + width a.1 +
        (2 * (enc a.1).length + 1 + V) + 1)) +
      cC * (T + (width a.1 + 1) ^ dC + V + 1) + 9 ≤ _
    have hnonneg : 0 ≤ 5 * cF * T + 5 * cF := Nat.zero_le _
    nlinarith only [hnonneg]

/-- Modulus in binary and dimension in unary. -/
abbrev ReferenceParameters := ℕ × ℕ
abbrev encReferenceParameters : ReferenceParameters ↪ List Bool := encProd encNat encUnary

/-- Draw the matrix and vector of one reference experiment as binary residue words. -/
noncomputable def cappedReferenceWords (p : ReferenceParameters) : ProbComp PrefixWords := do
  let B ← cappedMatrixWords p.1 (2 * p.2 + 1) (4 * p.2 + 1) (4 * p.2)
  let y ← cappedVectorWords p.1 (2 * p.2 + 1) (4 * p.2)
  pure (B, y)

theorem isPPTOn_cappedReferenceWords : IsPPTOn encReferenceParameters encPrefixWords cappedReferenceWords := by
  let enc := encReferenceParameters
  have hr := ComputableInPolyTime.fst encNat encUnary
  have hp := ComputableInPolyTime.snd encNat encUnary
  have ha := (ComputableInPolyTime.const 4).unary_mul' hp
  have hrows := ((ComputableInPolyTime.const 2).unary_mul' hp).unary_add' (.const 1)
  have hcols := ha.unary_add' (.const 1)
  have hB := isPPTOn_cappedMatrixWords hr hrows hcols ha
  have hy := isPPTOn_cappedVectorWords hr hrows ha
  unfold cappedReferenceWords
  refine hB.bind_with ?_
  let src := encProd enc encKernelRows
  have hy' := hy.preprocess (ComputableInPolyTime.fst enc encKernelRows)
  have hp : ComputableInPolyTime (fun a : (ReferenceParameters × KernelRows) × List ℕ => (a.1.2, a.2))
      (encProd src encKernelRow) encPrefixWords := by polytime
  simpa only [bind_pure_comp] using hy'.map_with hp

theorem eval_referenceWords (r n : ℕ) [NeZero r] (D : AdvisedTest) (k : ℕ) (a : List Bool) :
    (drawAndCall D cappedReferenceWords ((r, n), (k, a))).eval =
      (cappedReferenceRun r n (prefixProgram D r n k a)).eval := by
  simp only [drawAndCall, cappedReferenceWords, cappedReferenceRun, bind_assoc, pure_bind,
    ProbComp.eval_bind, eval_cappedMatrixWords, eval_cappedVectorWords, PMF.bind_map,
    Function.comp_def]
  congr 1
  funext B
  congr 1
  funext y
  change (callPrefixWords D ((kernelMatrixWords B, kernelRowWord y), (k, a))).eval = _
  rw [callPrefixWords_eq D a B y]

/-- A support experiment uses a coordinate in binary, along with the modulus, dimension, kernel
basis, and syndrome. -/
abbrev SupportParameters := (ℕ × (ℕ × ℕ)) × PrefixWords
abbrev encSupportParameters : SupportParameters ↪ List Bool :=
  encProd (encProd encNat (encProd encUnary encNat)) encPrefixWords

/-- Draw and form the prefix request for one support experiment. -/
noncomputable def cappedSupportWords (p : SupportParameters) : ProbComp PrefixWords := do
  let (r, n, i) := p.1
  let M ← cappedRankMatrixWords r (2 * n + 1) (3 * n + 1) (4 * n) (4 * n)
  let col ← cappedVectorWords r (2 * n + 1) (4 * n)
  pure (updateColumnWords i col (mulModMatrix r (4 * n + 1) M p.2.1), mulModVector r M p.2.2)

theorem isPPTOn_cappedSupportWords : IsPPTOn encSupportParameters encPrefixWords cappedSupportWords := by
  let enc := encSupportParameters
  have hr : ComputableInPolyTime (fun p : SupportParameters => p.1.1) enc encNat := by polytime
  have hn : ComputableInPolyTime (fun p : SupportParameters => p.1.2.1) enc encUnary := by polytime
  have ha := (ComputableInPolyTime.const 4).unary_mul' hn
  have hrows := ((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)
  have hcols := ((ComputableInPolyTime.const 3).unary_mul' hn).unary_add' (.const 1)
  have hM := isPPTOn_cappedRankMatrixWords hr hrows hcols ha ha
  have hcol := isPPTOn_cappedVectorWords hr hrows ha
  let src := encProd enc encKernelRows
  let next := encProd src encKernelRow
  have hcol' := hcol.preprocess (ComputableInPolyTime.fst enc encKernelRows)
  have hM' : ComputableInPolyTime
      (fun p : (SupportParameters × KernelRows) × List ℕ =>
        mulModMatrix p.1.1.1.1 (4 * p.1.1.1.2.1 + 1) p.1.2 p.1.1.2.1) next encKernelRows :=
    computableInPolyTime_mulModMatrix.comp
      (g := fun p : (SupportParameters × KernelRows) × List ℕ =>
        ((p.1.1.1.1, 4 * p.1.1.1.2.1 + 1), p.1.2, p.1.1.2.1)) (by polytime)
  have hMcol : ComputableInPolyTime
      (fun p : (SupportParameters × KernelRows) × List ℕ =>
        updateColumnWords p.1.1.1.2.2 p.2
          (mulModMatrix p.1.1.1.1 (4 * p.1.1.1.2.1 + 1) p.1.2 p.1.1.2.1)) next encKernelRows := by
    exact computableInPolyTime_updateColumnWords.comp ((by polytime : ComputableInPolyTime
      (fun p : (SupportParameters × KernelRows) × List ℕ => (p.1.1.1.2.2, p.2))
      next (encProd encNat encKernelRow)).prod hM')
  have hy : ComputableInPolyTime (fun p : (SupportParameters × KernelRows) × List ℕ =>
      mulModVector p.1.1.1.1 p.1.2 p.1.1.2.2) next encKernelRow :=
    computableInPolyTime_mulModVector.comp
      (g := fun p : (SupportParameters × KernelRows) × List ℕ =>
        ((p.1.1.1.1, p.1.2), p.1.1.2.2)) (by polytime)
  unfold cappedSupportWords
  refine hM.bind_with ?_
  simpa only [bind_pure_comp] using hcol'.map_with (hMcol.prod hy)

theorem eval_supportWords (r n : ℕ) [Fact r.Prime] (D : AdvisedTest) (k : ℕ) (a : List Bool)
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) :
    (drawAndCall D cappedSupportWords (((r, n, i.val), (kernelMatrixWords G, kernelRowWord y)),
      (k, a))).eval = (cappedSupportRun r n (prefixProgram D r n k a) G y i).eval := by
  simp only [drawAndCall, cappedSupportWords, cappedSupportRun, bind_assoc, pure_bind, ProbComp.eval_bind,
    eval_cappedRankMatrixWords, eval_cappedVectorWords, PMF.bind_map, Function.comp_def]
  congr 1
  funext M
  congr 1
  funext col
  change (callPrefixWords D ((updateColumnWords i.val (kernelRowWord col)
    (mulModMatrix r (4 * n + 1) (kernelMatrixWords M) (kernelMatrixWords G)),
      mulModVector r (kernelMatrixWords M) (kernelRowWord y)), (k, a))).eval = _
  rw [mulModMatrix_words, mulModVector_words, updateColumnWords_words, callPrefixWords_eq D a]

/-- The reference sampler produces only typed prefix requests. -/
theorem mem_range_of_referenceWords (r n : ℕ) [NeZero r] {x : PrefixWords}
    (hx : x ∈ (cappedReferenceWords (r, n)).eval.support) :
    prefixWord x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)) := by
  simp only [cappedReferenceWords, ProbComp.eval_bind, eval_cappedMatrixWords,
    eval_cappedVectorWords, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨B, _, y, _, rfl⟩ := hx
  exact ⟨(B, y), (prefixWord_eq_encPrefixInput B y).symm⟩

/-- The support sampler produces only typed prefix requests. -/
theorem mem_range_of_supportWords (r n : ℕ) [Fact r.Prime]
    (G : Matrix (Fin (3 * n + 1)) (Fin (4 * n + 1)) (ZMod r))
    (y : Fin (3 * n + 1) → ZMod r) (i : Fin (4 * n + 1)) {x : PrefixWords}
    (hx : x ∈ (cappedSupportWords ((r, n, i.val), (kernelMatrixWords G, kernelRowWord y))).eval.support) :
    prefixWord x ∈ Set.range (encPrefixInput r (2 * n + 1) (4 * n + 1)) := by
  simp only [cappedSupportWords, ProbComp.eval_bind, eval_cappedRankMatrixWords, eval_cappedVectorWords,
    PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hx
  obtain ⟨M, _, col, _, rfl⟩ := hx
  change prefixWord (updateColumnWords i.val (kernelRowWord col)
    (mulModMatrix r (4 * n + 1) (kernelMatrixWords M) (kernelMatrixWords G)),
      mulModVector r (kernelMatrixWords M) (kernelRowWord y)) ∈ _
  rw [mulModMatrix_words, mulModVector_words, updateColumnWords_words, prefixWord_eq_encPrefixInput]
  exact Set.mem_range_self _

end LevelledHE.Lib.AmpSize

end
