module

public import LevelledHE.Lib.GCycle.Comparison
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Probability Cslib.Encoding

def cyclePublicWidth (desc tape point : ℕ) : ℕ := 2 * desc + 1 + tape + 2 * point

def cycleEvalWidth (desc point pairs : ℕ) : ℕ := 2 * desc + 1 + 2 * point + pairs * (2 * point)

def cycleINDCPAWidth (F : ActionFamily) (p : Params) : ℕ :=
  (2 * cyclePublicWidth (F.descriptionBits p.b) (F.tapeBits p.b) (F.pointBits p.b) + 1) +
    (2 * cycleEvalWidth (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length + 1) +
    (1 + 2 * F.pointBits p.b)

private theorem cyclePublishFields_width (fields : ClosedCycleFields) (tape : List Bool)
    (d t w k : ℕ) (hd : fields.pp.length = d) (ht : tape.length = t)
    (hx : fields.points.1.length = w) (hy : fields.points.2.length = w)
    (hp : fields.pairWord.length = k * (2 * w)) (hc : fields.challengeWord.length = 2 * w) :
    (quantumINDCPAWord (fields.publish tape).1 (fields.publish tape).2.1
      (fields.publish tape).2.2).length =
      (2 * cyclePublicWidth d t w + 1) + (2 * cycleEvalWidth d w k + 1) + (1 + 2 * w) := by
  simp only [quantumINDCPAWord, length_encProd, encBits_apply, id_eq, ClosedCycleFields.publish,
    closedPublicKeyWord, List.length_append, length_delimit, List.length_cons, hd, ht, hx, hy, hp, hc,
    cyclePublicWidth, cycleEvalWidth]
  ring

/-- Successful real and ideal views have the same field widths, even when the tape is bad. -/
theorem cyclePublishAtTape_width (F : ActionFamily) (p : Params) {tape word : List Bool}
    (ht : tape.length = F.tapeBits p.b) (hw : word.length = closedCycleWidth F p) :
    (cyclePublishAtTape F p tape word).length = cycleINDCPAWidth F p := by
  let fields := readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.grid.dictionaryList.length word
  let d := F.descriptionBits p.b
  let w := F.pointBits p.b
  let k := p.grid.dictionaryList.length
  change word.length = d + (4 + 2 * k) * w at hw
  have hflat : word.length = d + 2 * w + k * (2 * w) + 2 * w := by rw [hw]; ring
  have hd : fields.pp.length = d := by
    change (word.take d).length = d
    rw [List.length_take, Nat.min_eq_left]
    omega
  have hx : fields.points.1.length = w := by
    change ((word.drop d).take w).length = w
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  have hy : fields.points.2.length = w := by
    change ((word.drop (d + w)).take w).length = w
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  have hp : fields.pairWord.length = k * (2 * w) := by
    change ((word.drop (d + 2 * w)).take (k * (2 * w))).length = _
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  have hc : fields.challengeWord.length = 2 * w := by
    change (word.drop (d + 2 * w + k * (2 * w))).length = _
    rw [List.length_drop]
    omega
  exact cyclePublishFields_width fields tape d _ w k hd ht hx hy hp hc

theorem closedCycle_width_polynomial (hp : Statements.lem_g_params) (F : ActionFamily) :
    PolynomiallyBounded (fun lam => closedCycleWidth F (G.params lam)) := by
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  have hd := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have hw := F.pointSize.comp hb
  have hj : PolynomiallyBounded (fun lam => (G.params lam).grid.dictionaryList.length) := by
    simpa only [show ∀ lam, (G.params lam).grid.dictionaryList.length = (G.params lam).J from
      fun lam => (hp.1 lam).2.2.2.2] using Lib.GSecurity.dictionarySize_polynomiallyBounded hp
  unfold closedCycleWidth
  fun_prop

theorem cycleINDCPA_width_polynomial (hp : Statements.lem_g_params) (F : ActionFamily) :
    PolynomiallyBounded (fun lam => cycleINDCPAWidth F (G.params lam)) := by
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  have hd := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have ht := F.tapeSize.comp hb
  have hw := F.pointSize.comp hb
  have hj : PolynomiallyBounded (fun lam => (G.params lam).grid.dictionaryList.length) := by
    simpa only [show ∀ lam, (G.params lam).grid.dictionaryList.length = (G.params lam).J from
      fun lam => (hp.1 lam).2.2.2.2] using Lib.GSecurity.dictionarySize_polynomiallyBounded hp
  unfold cycleINDCPAWidth cyclePublicWidth cycleEvalWidth
  fun_prop

theorem cycleTapeWord_hasShape {F : ActionFamily} {p : Params} {D : GroupAction p.b}
    (hD : F.ValidDescription D) (tape : List Bool) (bit : Bool)
    (actors : ℕ × ℕ × (Fin p.grid.dictionaryList.length → ℕ) × ℕ) :
    ∃ word : List Bool, word.length = closedCycleWidth F p ∧
      cycleTapeWord F p D tape bit actors = cyclePublishAtTape F p tape word := by
  let key := closedKeyFromActors F p D tape actors.1 actors.2.1 actors.2.2.1
  let challenge := closedTapePair p.b (cycleDescriptionHeader F D) (F.coh (D.pp, tape))
    key.points actors.2.2.2 bit
  let pairs := closedPairTableWord id key.pairs
  let word := D.pp ++ key.points.1 ++ key.points.2 ++ pairs ++ (challenge.1 ++ challenge.2)
  have hd : D.pp.length = F.descriptionBits p.b :=
    F.descriptionWidth p.b _ ((F.descriptionSupport ..).mpr ⟨D, hD⟩)
  have hp := F.pointWidth p.b D.pp D hD
  have hx : key.points.1.length = D.pointBits := closedTapeAction_length ..
  have hy : key.points.2.length = D.pointBits := closedTapeAction_length ..
  have hpair (j : Fin p.grid.dictionaryList.length) :
      (key.pairs j).1.length = D.pointBits ∧ (key.pairs j).2.length = D.pointBits :=
    ⟨closedTapeAction_length .., closedTapeAction_length ..⟩
  have hc₀ : challenge.1.length = D.pointBits := closedTapeAction_length ..
  have hc₁ : challenge.2.length = D.pointBits := closedTapeAction_length ..
  have hlen (is : List (Fin p.grid.dictionaryList.length)) :
      (is.flatMap (fun j => (key.pairs j).1 ++ (key.pairs j).2)).length =
        is.length * (2 * D.pointBits) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, (hpair i).1, (hpair i).2,
        List.length_cons, ih, Nat.succ_mul, two_mul]
      omega
  have hps : pairs.length = p.grid.dictionaryList.length * (2 * D.pointBits) := by
    simpa only [pairs, closedPairTableWord, id_eq, List.length_finRange] using hlen (List.finRange _)
  refine ⟨word, ?_, ?_⟩
  · simp only [word, List.length_append, hd, hx, hy, hc₀, hc₁, hps, hp, closedCycleWidth]
    ring
  · have h := readClosedCycle_fields D.pp key.points.1 key.points.2 pairs
      (challenge.1 ++ challenge.2) D.pointBits p.grid.dictionaryList.length hx hy hps
    rw [hd, hp] at h
    change cycleTapeWord F p D tape bit actors = quantumINDCPAWord
      ((readClosedCycle _ _ _ word).publish tape).1
      ((readClosedCycle _ _ _ word).publish tape).2.1
      ((readClosedCycle _ _ _ word).publish tape).2.2
    rw [show readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b)
      p.grid.dictionaryList.length word = _ from h]
    rfl

theorem closedIndCPA_hasShape (F : ActionFamily) (lam : ℕ) (bit : Bool)
    {view : List Bool} (hv : view ∈ ((closedScheme F).indCPALaw lam () bit).support) :
    view = quantumINDCPAWord [] [] [] ∨
      ∃ word tape, word.length = closedCycleWidth F (G.params lam) ∧
        tape.length = F.tapeBits (G.params lam).b ∧
        view = cyclePublishAtTape F (G.params lam) tape word := by
  let p := G.params lam
  rw [closedIndCPALaw_eq, PMF.mem_support_bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none =>
    simp only [closedKeyAfterSetup, Option.bind_none, PMF.pure_bind,
      closedChallengeAfterKey_none, PMF.mem_support_pure_iff] at hv
    exact Or.inl hv
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp ho
    have hpp := F.descriptionWord p.b pp D hD
    subst pp
    dsimp only [p] at hD
    simp only [closedKeyAfterSetup, Option.bind_some, hD, PMF.bind_bind, PMF.bind_map,
      PMF.mem_support_bind_iff] at hv
    obtain ⟨tape, ht, hview⟩ := hv
    have hlen := BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_sampleList] using ht)
    let realLaw := ProbComp.eval (closedKeyAtTape F (G.params lam) D tape)
    let challenge := fun key => closedChallengeAfterKey F (G.params lam) bit (some key)
    have hsupp : view ∈ (realLaw.bind challenge).support :=
      (PMF.mem_support_bind_iff realLaw challenge view).mpr hview
    have hLaw := @closedChallengeAtTape_eq F (G.params lam) D hD tape hlen bit
    change view ∈ (realLaw.bind challenge).support at hsupp
    rw [show realLaw.bind challenge = _ from hLaw, PMF.mem_support_map_iff] at hsupp
    obtain ⟨actors, _, rfl⟩ := hsupp
    obtain ⟨word, hw, hv⟩ := @cycleTapeWord_hasShape F (G.params lam) D hD tape bit actors
    exact Or.inr ⟨word, tape, hw, hlen, hv⟩

theorem closedIndCPA_width_le (F : ActionFamily) (lam : ℕ) (bit : Bool)
    {view : List Bool} (hv : view ∈ ((closedScheme F).indCPALaw lam () bit).support) :
    view.length ≤ cycleINDCPAWidth F (G.params lam) := by
  obtain rfl | ⟨word, tape, hw, ht, rfl⟩ := closedIndCPA_hasShape F lam bit hv
  · simp only [quantumINDCPAWord, length_encProd, encBits_apply, id_eq, List.length_nil,
      cycleINDCPAWidth, cyclePublicWidth, cycleEvalWidth]
    omega
  · rw [cyclePublishAtTape_width F _ ht hw]

end LevelledHE.Lib.GCycle

end
