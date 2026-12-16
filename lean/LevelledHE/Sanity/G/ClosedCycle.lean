module

public import LevelledHE.Defs.G.ClosedCycle
public import LevelledHE.Sanity.P2.Transition

/-! The exact self-cycle sampler, rewiring of its view, and the DDH projection. -/

@[expose] public section

namespace LevelledHE.Sanity.G.ClosedCycle

open LevelledHE.G Cslib Cslib.Crypto Cslib.Encoding Cslib.Probability Filter
open scoped NNReal

abbrev three : G.GroupAction 2 := ⟨LevelledHE.Sanity.P2.Transition.three, by decide⟩

def dictionary : Fin 2 → Finset (Fin 2) := ![∅, {0}]

def pairs : Fin 2 → P2.PointPair three.Point := ![(2, 2), (2, 1)]

def view : List Bool := closedCycleWord three 1 0 pairs (1, 1)

/-- The encoding keeps the dictionary pairs in order. The projection removes both of
them while retaining the challenge. -/
theorem cycle_layout :
    view = three.pp ++ [true, false, false, false] ++ [false, true, false, true] ++
      [false, true, true, false] ++ [true, false, true, false] ∧
    closedAcyclicView three.pp.length 2 2 view = encodeDDH three 1 0 1 1 := by
  decide +kernel

/-- The view with a nonbase origin, self-encrypted empty and low-bit monomials, and a
fresh bit-one challenge occurs in the actual exact sampler. The dictionary draws may
repeat without merging entries. -/
theorem exact_sampler_support : view ∈ (ProbComp.eval (closedCycleAt three dictionary true)).support := by
  simp only [closedCycleAt, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff]
  refine ⟨1, by simp, 2, by simp, pairs, ?_, 0, by simp, ?_⟩
  · rw [sampleActionPairsInOrder, ProbComp.eval_pi, PMF.mem_support_pi_iff]
    intro i
    rw [ProbComp.eval_map, PMF.mem_support_map_iff]
    refine ⟨1, by simp, ?_⟩
    fin_cases i <;> decide +kernel
  · decide +kernel

/-- The same origin and translate force the secret to be two. A bit-zero challenge
then has shift two, which excludes the pair `(1, 1)` regardless of the dictionary draws. -/
theorem bit_zero_excludes_view :
    view ∉ (ProbComp.eval (closedCycleAt three dictionary false)).support := by
  simp only [closedCycleAt, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff]
  rintro ⟨x, _, secret, _, sampled, _, actor, _, equalView⟩
  unfold view closedCycleWord at equalView
  obtain ⟨beforeChallenge, challenge⟩ := List.append_inj' equalView (by rfl)
  have points := List.append_inj_left beforeChallenge (by rfl)
  have incompatible : ∀ (x : three.Point) (a actor : three.Group),
      three.pp ++ three.pointWord 1 ++ three.pointWord 0 =
        three.pp ++ three.pointWord x ++ three.pointWord (three.act a x) →
      pointPairWord three (1, 1) ≠
        pointPairWord three (actionPairFromPublic three x (three.act a x) false actor) := by
    decide +kernel
  exact incompatible x secret actor points challenge

/-- `Π` duplicates the description and the two public points. Its tape is placed only
in the public key. `Π'` recovers the original game word and rejects a wrong challenge tag. -/
theorem publication_codec :
    let (pk, evk, ct) := (readClosedCycle three.pp.length 2 2 view).publish [true, false]
    pk = delimit three.pp ++ [true, false, true, false, false, false] ∧
    evk = delimit three.pp ++ [true, false, false, false] ++ [false, true, false, true] ++
      [false, true, true, false] ∧ ct = [false, true, false, true, false] ∧
    closedCycleUnpublish three.pp.length 2 2 2 pk evk ct = some view ∧
    closedCycleUnpublish three.pp.length 2 2 2 pk evk (true :: ct.tail) = none := by
  decide +kernel

/-- Any tape of the prescribed length is available in the publication law, even with
the game view fixed. This exercises both one-bit tapes without evaluating the large dictionary. -/
theorem publication_tape_support (F : ActionFamily) (p : G.Params) (word : List Bool)
    (oneBit : F.tapeBits p.b = 1) (bit : Bool) :
    let fields := readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.dictionaryList.length word
    let (pk, evk, ct) := fields.publish [bit]
    quantumINDCPAWord pk evk ct ∈ (closedCyclePublish F p word).support := by
  simp only [closedCyclePublish, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
  exact ⟨[bit], oneBit.symm, rfl⟩

/-- The inverse maps the fixed failure tuple to its specified all-zero string. The error
budget has one event beyond the `J + 3` draws. -/
theorem failure_word_and_budget (F : ActionFamily) (p : G.Params) :
    closedCycleFromINDCPA F p (quantumINDCPAWord [] [] []) =
      List.replicate (closedCycleWidth F p) false ∧
    closedCycleSamplingError p = ((p.J : ℝ≥0) + 4) * (1 / (2 : ℝ≥0) ^ (p.b ^ 2)) := by
  have restore (ppBits pointBits tapeBits pairCount : ℕ) (fallback : List Bool) :
      (do
        let (pk, rest) ← P2.readFrame (quantumINDCPAWord [] [] [])
        let (evk, ct) ← P2.readFrame rest
        closedCycleUnpublish ppBits pointBits tapeBits pairCount pk evk ct).getD fallback = fallback := by
    rfl
  refine ⟨restore (F.descriptionBits p.b) (F.pointBits p.b) (F.tapeBits p.b)
    p.grid.dictionaryList.length (List.replicate (closedCycleWidth F p) false), ?_⟩
  unfold closedCycleSamplingError
  rw [Nat.cast_add, one_div, div_eq_mul_inv]
  rfl

/-- A fixed challenge point from the toy DDH tuple is shifted only on bit one. -/
theorem acyclic_ddh_action (F : ActionFamily) (pp : F.descriptionBits 2 = three.pp.length)
    (width : F.pointBits 2 = 2)
    (act : F.act (three.pp, [true, false], three.pointWord 1) = pure (three.pointWord 2)) :
    closedAcyclicPreprocess F 2 false (encodeDDH three 1 0 2 1) =
      PMF.pure (encodeDDH three 1 0 2 1) ∧
    closedAcyclicPreprocess F 2 true (encodeDDH three 1 0 2 1) =
      PMF.pure (encodeDDH three 1 0 2 2) := by
  refine ⟨rfl, ?_⟩
  unfold closedAcyclicPreprocess
  rw [ite_eq_left rfl, pp, width]
  simp only [ProbComp.eval_bind, ActionFamily.runAct]
  change (ProbComp.eval (F.act (three.pp, [true, false], three.pointWord 1))).bind _ = _
  rw [act, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- Setup is conditioned out of the exact game. At parameters with certain failure its
totalized advantage is zero and the real conditional wrapper has empty fields. -/
theorem undefined_game (F : ActionFamily) (p : G.Params) (A : P2.QuantumTest)
    (h : F.setup p.b = pure none) :
    closedCycleGame F p false = PMF.pure [] ∧ closedCycleAdvantage F p A = 0 ∧
    closedConditionedINDCPA F p true = PMF.pure (quantumINDCPAWord [] [] []) := by
  have bad : ¬ F.SetupSucceeds p.b := by simp [ActionFamily.SetupSucceeds, ActionFamily.ValidWord, h]
  have condSetup : F.conditionedSetup p.b = PMF.pure none := by
    rw [ActionFamily.conditionedSetup, h]
    apply OracleComp.totalConditionedSome_of_not_exists
    simp
  have condKey : OracleComp.totalConditionedSome (closedKeyGenWitness F p) = PMF.pure none := by
    rw [show closedKeyGenWitness F p = pure none by simp [closedKeyGenWitness, h]]
    apply OracleComp.totalConditionedSome_of_not_exists
    simp
  simp [closedCycleGame, condSetup, closedCycleAdvantage, bad, closedConditionedINDCPA,
    closedConditionedChallenge, condKey, closedKeyWords, closedEnc, readClosedKey, P2.readFrame]

/-- A polynomial test family with an advantage bounded below infinitely often is a
negative control for the quantifiers of the cycle assumption. -/
theorem cycle_assumption_control (F : ActionFamily) (A : P2.QuantumTest.Family)
    (poly : P2.QuantumTest.PolynomialSize A)
    (width : ∀ lam, let p := G.params lam; F.SetupSucceeds p.b →
      (A lam).inputQubits = closedCycleWidth F p)
    (bound : ℝ≥0) (positive : 0 < bound)
    (often : ∃ᶠ lam : ℕ in atTop, bound ≤ closedCycleAdvantage F (G.params lam) (A lam)) :
    ¬ KeyCycleAssumption F := by
  intro assumed
  obtain ⟨cutoff, below⟩ := (negligible_iff _).mp (assumed A poly width) 0 bound positive
  obtain ⟨lam, above, large⟩ := frequently_atTop.mp often cutoff
  have smaller := below lam above
  simp only [pow_zero, one_mul] at smaller
  exact (not_lt_of_ge large) smaller

end LevelledHE.Sanity.G.ClosedCycle
