module

public import LevelledHE.Defs.G.ClosedCycle
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GCycle

open G Cslib Cslib.Encoding Cslib.Probability

theorem readFrame_delimit_append (word rest : List Bool) :
    P2.readFrame (delimit word ++ rest) = some (word, rest) := by
  induction word with
  | nil => rfl
  | cons bit word ih => simp [P2.readFrame, ih]

theorem closedKeyWords_setupFrame {p : Params} (key : Option (ClosedKey p)) :
    (P2.readFrame (closedKeyWords key).publicKey).map Prod.fst = key.map ClosedKey.pp := by
  cases key with
  | none => rfl
  | some key =>
    simp only [closedKeyWords, closedPublicKeyWord, List.append_assoc,
      readFrame_delimit_append, Option.map_some]

theorem closedKeyGen_setupFrame (F : ActionFamily) (p : Params) :
    (ProbComp.eval (closedKeyGen F p)).map
      (fun keys => (P2.readFrame keys.publicKey).map Prod.fst) =
    ProbComp.eval (F.setup p.b) := by
  rw [closedKeyGen, ProbComp.eval_map, PMF.map_comp]
  change (ProbComp.eval (closedKeyGenWitness F p)).map
      (fun key => (P2.readFrame (closedKeyWords key).publicKey).map Prod.fst) = _
  simp only [closedKeyWords_setupFrame]
  conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.setup p.b))]
  rw [closedKeyGenWitness, ProbComp.eval_bind, PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro output hs
  cases output with
  | none => simp [ProbComp.eval_pure]
  | some pp =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport p.b pp).mp hs
    have hconstant {X : Type} (law : PMF X) :
        law.map (fun _ => some pp) = PMF.pure (some pp) := PMF.map_const _ _
    simp [F.inspectSpec p.b pp D hD, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def, hconstant, PMF.bind_const]

theorem closedCycle_unpublish_fields (F : ActionFamily) (p : Params)
    (fields : ClosedCycleFields) (tape : List Bool)
    (hpp : fields.pp.length = F.descriptionBits p.b)
    (hx : fields.points.1.length = F.pointBits p.b)
    (hy : fields.points.2.length = F.pointBits p.b)
    (ht : tape.length = F.tapeBits p.b)
    (hpair : fields.pairWord.length = p.dictionaryList.length * (2 * F.pointBits p.b))
    (hct : fields.challengeWord.length = 2 * F.pointBits p.b) :
    let (pk, evk, ct) := fields.publish tape
    closedCycleFromINDCPA F p (quantumINDCPAWord pk evk ct) =
      fields.pp ++ fields.points.1 ++ fields.points.2 ++ fields.pairWord ++ fields.challengeWord := by
  let xy := fields.points.1 ++ fields.points.2
  have hxy : xy.length = 2 * F.pointBits p.b := by
    simp only [xy, List.length_append, hx, hy, two_mul]
  have hdrop_tape : (tape ++ xy).drop (F.tapeBits p.b) = xy := by
    rw [← ht, List.drop_left]
  have hdrop_points : (xy ++ fields.pairWord).drop (2 * F.pointBits p.b) = fields.pairWord := by
    rw [← hxy, List.drop_left]
  have hp : (tape ++ xy).length = F.tapeBits p.b + 2 * F.pointBits p.b := by
    rw [List.length_append, ht, hxy]
  have he : (xy ++ fields.pairWord).length =
      (p.dictionaryList.length + 1) * (2 * F.pointBits p.b) := by
    rw [List.length_append, hxy, hpair, Nat.add_mul, one_mul, Nat.add_comm]
  have hk : fields.publish tape =
      (delimit fields.pp ++ (tape ++ xy), delimit fields.pp ++ (xy ++ fields.pairWord),
        false :: fields.challengeWord) := by
    simp only [ClosedCycleFields.publish, closedPublicKeyWord, xy, List.append_assoc]
  rw [hk]
  simp only [quantumINDCPAWord, encProd_apply, encBits_apply, id_eq, closedCycleFromINDCPA,
    readFrame_delimit_append, Bind.bind, Option.bind]
  simp only [closedCycleUnpublish, readFrame_delimit_append, Bind.bind, Option.bind,
    hpp, hp, he, hct, and_self, ↓reduceIte, hdrop_tape, hdrop_points, Option.getD_some]
  simp only [xy, List.append_assoc]

theorem closedCycle_unpublish (F : ActionFamily) (p : Params) (word : List Bool)
    (hw : word.length = closedCycleWidth F p) (view : List Bool)
    (hv : view ∈ (closedCyclePublish F p word).support) :
    closedCycleFromINDCPA F p view = word := by
  simp only [closedCyclePublish, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv
  obtain ⟨tape, ht, rfl⟩ := hv
  let fields := readClosedCycle (F.descriptionBits p.b) (F.pointBits p.b) p.dictionaryList.length word
  let n := F.descriptionBits p.b
  let w := F.pointBits p.b
  let J := p.dictionaryList.length
  have hlen : word.length = n + (4 + 2 * J) * w := hw
  have hlen' : word.length = n + 2 * w + J * (2 * w) + 2 * w := by rw [hlen]; ring
  have hpp : fields.pp.length = n := by
    change (word.take n).length = n
    rw [List.length_take, min_eq_left (by omega)]
  have hx : fields.points.1.length = w := by
    change ((word.drop n).take w).length = w
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hy : fields.points.2.length = w := by
    change ((word.drop (n + w)).take w).length = w
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hp : fields.pairWord.length = J * (2 * w) := by
    change ((word.drop (n + 2 * w)).take (J * (2 * w))).length = J * (2 * w)
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hc : fields.challengeWord.length = 2 * w := by
    change (word.drop (n + 2 * w + J * (2 * w))).length = 2 * w
    rw [List.length_drop]
    omega
  have heq := closedCycle_unpublish_fields F p fields tape hpp hx hy ht hp hc
  change closedCycleFromINDCPA F p (quantumINDCPAWord (fields.publish tape).1
    (fields.publish tape).2.1 (fields.publish tape).2.2) = _ at heq
  change closedCycleFromINDCPA F p (quantumINDCPAWord (fields.publish tape).1
    (fields.publish tape).2.1 (fields.publish tape).2.2) = _
  rw [heq]
  change word.take n ++ (word.drop n).take w ++ (word.drop (n + w)).take w ++
    (word.drop (n + 2 * w)).take (J * (2 * w)) ++
    word.drop (n + 2 * w + J * (2 * w)) = word
  simp only [List.append_assoc, List.drop_take_append_drop]
  rw [show n + 2 * w = (n + w) + w by omega, List.drop_take_append_drop,
    List.drop_take_append_drop, List.take_append_drop]

theorem conditionedSetup_support (F : ActionFamily) {b : ℕ} (success : F.SetupSucceeds b)
    {output : Option (List Bool)} (hs : output ∈ (F.conditionedSetup b).support) :
    ∃ (pp : List Bool) (D : GroupAction b), output = some pp ∧
      F.description b pp = some D ∧ pp.length = F.descriptionBits b := by
  rcases success with ⟨pp, hpp⟩
  have hgood : ∃ o ∈ ({o : Option (List Bool) | o.isSome = true} : Set (Option (List Bool))),
      o ∈ (ProbComp.eval (F.setup b)).support := ⟨some pp, rfl, hpp⟩
  rw [ActionFamily.conditionedSetup, OracleComp.totalConditionedSome_of_exists _ hgood,
    OracleComp.conditionedSome, PMF.mem_support_filter_iff] at hs
  cases output with
  | none => exact False.elim (by simpa using hs.1)
  | some w =>
    obtain ⟨D, hD⟩ := (F.descriptionSupport b w).mp hs.2
    exact ⟨w, D, rfl, hD, F.descriptionWidth b w hs.2⟩

theorem length_closedPairTableWord {count : ℕ} {X : Type} (encode : X → List Bool)
    (width : ℕ) (sizes : ∀ x, (encode x).length = width) (pairs : Fin count → P2.PointPair X) :
    (closedPairTableWord encode pairs).length = count * (2 * width) := by
  unfold closedPairTableWord
  generalize ht : List.finRange count = indices
  have hlength : indices.length = count := by rw [← ht, List.length_finRange]
  conv_rhs => rw [← hlength]
  clear ht hlength
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.flatMap_cons, List.length_append, sizes, ih, List.length_cons,
      Nat.succ_mul, two_mul]
    omega

theorem length_closedCycleWord {b count : ℕ} (D : GroupAction b) (x y : D.Point)
    (pairs : Fin count → P2.PointPair D.Point) (challenge : P2.PointPair D.Point) :
    (closedCycleWord D x y pairs challenge).length =
      D.pp.length + (4 + 2 * count) * D.pointBits := by
  have hpoint (z : D.Point) : (D.pointWord z).length = D.pointBits := List.length_ofFn
  simp only [closedCycleWord, P2.pointPairWord, P2.rawPointPairWord, List.length_ofFn, List.length_append,
    length_closedPairTableWord D.pointWord D.pointBits hpoint, hpoint]
  ring

theorem closedCycle_support_width (F : ActionFamily) (p : Params) (success : F.SetupSucceeds p.b)
    (bit : Bool) {word : List Bool} (hw : word ∈ (closedCycleGame F p bit).support) :
    word.length = closedCycleWidth F p := by
  obtain ⟨output, hout, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
  obtain ⟨pp, D, rfl, hD, hpp⟩ := conditionedSetup_support F success hout
  simp only [Option.bind_some, hD, closedCycleAt, ProbComp.eval_bind, PMF.mem_support_bind_iff,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hw
  obtain ⟨x, _, a, _, pairs, _, actor, _, rfl⟩ := hw
  rw [length_closedCycleWord, F.descriptionWord _ _ _ hD, hpp, F.pointWidth _ _ _ hD]
  rfl

end LevelledHE.Lib.GCycle

end
