module

public import LevelledHE.Lib.Lanes.NodeSupport

/-! The error bound for the relevant nodes of the layer recursion. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits Cslib.Probability

variable (S : LevelledSetup) (lam L : ℕ) (ek : EvalKey)
variable {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (μ : Fin ℓ → Bool) (cs : List (List Bool))

/-- There is a bad bundle among the relevant nodes at this layer. -/
private def badBundles (k : ℕ) : Set (Wire ℓ C.size → List ℕ) :=
  ⋃ w : (relevantWires C L (L - k)), {bs | ¬ GoodBundle (ek.boundary.getD k 0) (bs w) (wireValue C μ w)}

/-- The operands of a relevant node are in the preceding relevant layer. -/
private theorem mem_relevant_of_operand {k : ℕ} (hk : k < L)
    {w u : Wire ℓ C.size} (hw : w ∈ relevantWires C L (L - (k + 1)))
    (hu : u ∈ operandWires C w (k + 1)) : u ∈ relevantWires C L (L - k) := by
  have hd : L - k = L - (k + 1) + 1 := by omega
  rw [hd, relevantWires]
  exact Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr (by rwa [show L - (L - (k + 1)) = k + 1 by omega])⟩

private theorem good_operand_of_notMem_badBundles {k : ℕ} (hk : k < L)
    {w : Wire ℓ C.size} (hw : w ∈ relevantWires C L (L - (k + 1)))
    {prev : Wire ℓ C.size → List ℕ} (hp : prev ∉ badBundles L ek C μ k) :
    ∀ u ∈ operandWires C w (k + 1),
      GoodBundle (ek.boundary.getD k 0) (prev u) (wireValue C μ u) := by
  intro u hu
  by_contra hg
  exact hp (Set.mem_iUnion.mpr ⟨⟨u, mem_relevant_of_operand L C hk hw hu⟩, hg⟩)

private theorem relevant_isNode_atLayer (hdepth : C.depth ≤ L) {k : ℕ} (hk : k ≤ L)
    {w : Wire ℓ C.size} (hw : w ∈ relevantWires C L (L - k)) : IsNode C L w k := by
  have hi := relevant_isNode C hdepth (Nat.sub_le L k) hw
  rwa [show L - (L - k) = k by omega] at hi

/-- Conditional bundle and majority tails at each node of the layer recursion. -/
def NodeTails : Prop :=
  ∀ k < L,
    ∀ prev ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))).support,
    ∀ w : Wire ℓ C.size, IsNode C L w (k + 1) →
    (∀ u ∈ operandWires C w (k + 1),
      GoodBundle (ek.boundary.getD k 0) (prev u) (wireValue C μ u)) →
    Pr[ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C k prev w)),
      {B | ¬ GoodBundle (ek.boundary.getD (k + 1) 0) B (wireValue C μ w)}] ≤
      Real.exp (-(S.laneCount lam L C w (k + 1) : ℝ) / 50) ∧
    Pr[ProbComp.eval (DrawComp.run (S.nodeBundle lam ek L C k prev w)),
      {B | majorityBit (B.map (decodedBit (ek.boundary.getD (k + 1) 0))) ≠ wireValue C μ w}] ≤
      Real.exp (-(S.laneCount lam L C w (k + 1) : ℝ) / 4)

private theorem badBundles_probability_le (hdepth : C.depth ≤ L)
    (hinit : ∀ i : Fin ℓ, GoodBundle (ek.boundary.getD 0 0)
      [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])] (μ i))
    (hstep : NodeTails S lam L ek C μ cs) {k : ℕ} (hk : k < L) :
    Pr[ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k)), badBundles L ek C μ k] ≤
      ((2 : ℝ) ^ L - 2 ^ (L - k)) * Real.exp (-(nuL lam L : ℝ) / 50) := by
  classical
  let δ := Real.exp (-(nuL lam L : ℝ) / 50)
  have hδ : 0 ≤ δ := Real.exp_nonneg _
  induction k with
  | zero =>
    rw [eval_run_evalLayers_zero, PMF.toOuterMeasure_pure_apply]
    have hgood : (fun (w : Wire ℓ C.size) => match w with
        | .input i => [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])]
        | .gate _ => []) ∉ badBundles L ek C μ 0 := by
      intro h
      obtain ⟨⟨w, hw⟩, hf⟩ := Set.mem_iUnion.mp h
      have hn := relevant_isNode_atLayer L C hdepth (Nat.zero_le L) hw
      obtain ⟨i, rfl⟩ := isNode_zero_input C hn
      exact hf (hinit i)
    split
    · contradiction
    · simp only [ENNReal.toReal_zero, Nat.sub_zero, sub_self, zero_mul, le_refl]
  | succ k ih =>
    have hkL : k < L := (Nat.lt_succ_self k).trans hk
    let p := ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs k))
    let q := fun prev => ProbComp.eval (DrawComp.run (S.evalLayer lam ek L C k prev))
    let d := L - (k + 1)
    have hcard : ((relevantWires C L d).card : ℝ) ≤ 2 ^ d := by
      exact_mod_cast card_relevantWires_le C L d
    rw [eval_run_evalLayers_succ]
    have hbind :
        Pr[p.bind q, badBundles L ek C μ (k + 1)] ≤
          Pr[p, badBundles L ek C μ k] + 2 ^ d * δ := by
      apply prob_bind_le_add p q _ _ (mul_nonneg (by positivity) hδ)
      intro prev hprev hp
      let E := fun w : (relevantWires C L d) =>
        {bs : Wire ℓ C.size → List ℕ | ¬ GoodBundle (ek.boundary.getD (k + 1) 0) (bs w) (wireValue C μ w)}
      calc
        Pr[q prev, badBundles L ek C μ (k + 1)] ≤ ∑ w, Pr[q prev, E w] :=
          prob_iUnion_le_sum (q prev) E
        _ ≤ ∑ _w : (relevantWires C L d), δ := by
          apply Finset.sum_le_sum
          intro w _
          have hw := relevant_isNode_atLayer L C hdepth (Nat.le_of_lt hk) w.property
          have hgood := good_operand_of_notMem_badBundles L ek C μ hkL w.property hp
          have htail := (hstep k hkL prev hprev w hw hgood).1
          have hcount : S.laneCount lam L C w (k + 1) = nuL lam L := by
            unfold LevelledSetup.laneCount
            rw [ite_eq_right (fun h => hk.ne h.2)]
          rw [hcount, ← evalLayer_map_node S C lam L ek k prev w hw, PMF.toOuterMeasure_map_apply] at htail
          exact htail
        _ = ((relevantWires C L d).card : ℝ) * δ := by simp [nsmul_eq_mul]
        _ ≤ 2 ^ d * δ := mul_le_mul_of_nonneg_right hcard hδ
    refine hbind.trans ?_
    have hi := ih hkL
    change Pr[p, badBundles L ek C μ k] ≤ ((2 : ℝ) ^ L - 2 ^ (L - k)) * δ at hi
    have hd : L - k = d + 1 := by dsimp only [d]; omega
    rw [hd, pow_succ] at hi
    change Pr[p, badBundles L ek C μ k] + 2 ^ d * δ ≤ ((2 : ℝ) ^ L - 2 ^ d) * δ
    linarith only [hi]

/-- The majority of the final bundle fails only after a bad relevant bundle or a failed vote. -/
theorem final_majority_error_le (hdepth : C.depth ≤ L) (hL : 0 < L)
    (hinit : ∀ i : Fin ℓ, GoodBundle (ek.boundary.getD 0 0)
      [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])] (μ i))
    (hstep : NodeTails S lam L ek C μ cs) :
    Pr[ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs L)),
      {bs | majorityBit ((bs (outWire C)).map (decodedBit (ek.boundary.getD L 0))) ≠
        C.eval nandInterpretation μ 0}] ≤
      2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let A := badBundles (k + 1) ek C μ k
  let δ := Real.exp (-(nuL lam (k + 1) : ℝ) / 50)
  let ε := Real.exp (-((S.prm lam).nu : ℝ) / 4)
  let p := ProbComp.eval (DrawComp.run (S.evalLayers lam ek (k + 1) C cs k))
  let q := fun prev => ProbComp.eval (DrawComp.run (S.evalLayer lam ek (k + 1) C k prev))
  have hk := Nat.lt_succ_self k
  have hp : Pr[p, A] ≤ 2 ^ (k + 1) * δ := by
    refine (badBundles_probability_le S lam (k + 1) ek C μ cs hdepth hinit hstep hk).trans ?_
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Real.exp_nonneg _)
  rw [eval_run_evalLayers_succ]
  refine (prob_bind_le_add p q A _ (show 0 ≤ ε from Real.exp_nonneg _) ?_).trans (add_le_add_left hp ε)
  intro prev hprev hA
  have hw := outWire_isNode C hdepth
  have hr : outWire C ∈ relevantWires C (k + 1) (k + 1 - (k + 1)) := by simp [relevantWires]
  have hgood := good_operand_of_notMem_badBundles (k + 1) ek C μ hk hr hA
  have ht := (hstep k hk prev hprev (outWire C) hw hgood).2
  rw [LevelledSetup.laneCount, ite_eq_left ⟨rfl, rfl⟩,
    ← evalLayer_map_node S C lam (k + 1) ek k prev (outWire C) hw, PMF.toOuterMeasure_map_apply,
    wireValue_outWire] at ht
  exact ht

end LevelledHE.Lib.Lanes

end
