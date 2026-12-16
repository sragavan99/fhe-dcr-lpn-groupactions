module

public import LevelledHE.Lib.GTransition.Operations
public import LevelledHE.Defs.G.TransitionCost

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G P2 TransitionArithmetic

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β)
    (cap : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm (xs.length * cap) cap]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem reversibleGate_expand_length_le (g : ReversibleGate) : g.expand.length ≤ 34 := by
  cases g <;> norm_num [ReversibleGate.expand]

private theorem swapRegisters_length (b first second : ℕ) :
    (swapRegisters b first second).length ≤ b * 3 := by
  unfold swapRegisters
  simpa only [List.length_range] using flatMap_length_le (List.range b) _ 3 (fun _ _ => le_rfl)

private theorem comparePrefixes_length (b input order work : ℕ) :
    (comparePrefixes b input order work).length ≤ b * 5 := by
  unfold comparePrefixes
  refine (flatMap_length_le (List.range b) _ 5 (fun i _ => ?_)).trans_eq (by simp)
  by_cases h : order.testBit i = true <;> simp [h, orInto]

private theorem xorLessThan_length (b input order work target : ℕ) :
    (xorLessThan b input order work target).length ≤ 10 * b + 1 := by
  unfold xorLessThan
  split
  · simp
  · have h := comparePrefixes_length b input order work
    simp only [List.length_append, List.length_singleton, List.length_reverse]
    omega

private theorem carries_length (b input order work : ℕ) :
    (carries b input order work).length ≤ b * 3 := by
  unfold carries
  refine (flatMap_length_le (List.range b) _ 3 (fun i _ => ?_)).trans_eq (by simp)
  by_cases h : order.testBit i = true <;> simp [h, orInto]

private theorem xorModularAddition_length (b order offset input output work : ℕ) :
    (xorModularAddition b order offset input output work).length ≤ 57 * b + 14 := by
  unfold xorModularAddition
  dsimp only
  let cutoff := order - offset
  let wrapConstant := 2 ^ b - cutoff
  let plusCarry := work + (b + 1)
  let wrapCarry := plusCarry + (b + 1)
  let valid := wrapCarry + (b + 1)
  let below := valid + 1
  let active := below + 1
  let add := active + 1
  let wrap := add + 1
  have hcopy := flatMap_length_le (List.range b) (fun i =>
    let target := output + i
    [ReversibleGate.cnot (input + i) target, ReversibleGate.toffoli add (plusCarry + i) target,
      ReversibleGate.toffoli wrap (wrapCarry + i) target] ++
      (if offset.testBit i then [ReversibleGate.cnot add target] else []) ++
      (if wrapConstant.testBit i then [ReversibleGate.cnot wrap target] else [])) 5
    (fun i _ => by
      by_cases h : offset.testBit i = true <;>
        by_cases hwrap : wrapConstant.testBit i = true <;> simp [h, hwrap])
  have ha := xorLessThan_length b input order work valid
  have hb := xorLessThan_length b input cutoff work below
  have hc := carries_length b input offset plusCarry
  have hd := carries_length b input wrapConstant wrapCarry
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  simp only [List.length_range] at hcopy
  dsimp only [cutoff, wrapConstant, plusCarry, wrapCarry, valid, below, active, add, wrap] at *
  omega

theorem controlledTranslation_length_le (b order constant : ℕ) :
    (controlledTranslation b order constant).gates.length ≤ 117 * b + 28 := by
  unfold controlledTranslation
  have hf := xorModularAddition_length b order ((order - constant % order) % order) 1 (1 + b) (1 + 2 * b)
  have hr := xorModularAddition_length b order (constant % order) 1 (1 + b) (1 + 2 * b)
  have hs := swapRegisters_length b 1 (1 + b)
  simp only [List.length_append]
  omega

private abbrev OpsAtMost {b width n : ℕ} {α : Type} (cap : ℕ) (p : Program b width n α) : Prop :=
  p.maxOperations false ≤ cap

namespace OpsAtMost

variable {b width n m : ℕ} {α β : Type}

private theorem done (a : α) : OpsAtMost 0 (pure a : Program b width n α) := le_rfl

private theorem gate (g : PaperGate) (valid : g.WellFormed n) :
    OpsAtMost 1 (Program.applyGate g valid : Program b width n Unit) := le_rfl

private theorem measure (wire : Fin n) :
    OpsAtMost 1 (Program.measureBit wire : Program b width n Bool) := le_rfl

private theorem action (wires : Fin (b + width + width) ↪ Fin n) :
    OpsAtMost 1 (Program.applyAction wires) := by
  change 1 + Finset.univ.sup (fun _ : QWord 0 => 0) ≤ 1
  simp

private theorem weaken {k l : ℕ} {p : Program b width n α} (hp : OpsAtMost k p) (h : k ≤ l) :
    OpsAtMost l p := hp.trans h

private theorem bind {k l : ℕ} {p : Program b width n α} {f : α → Program b width n β}
    (hp : OpsAtMost k p) (hf : ∀ a, OpsAtMost l (f a)) : OpsAtMost (k + l) (p >>= f) :=
  (GTransition.maxOperations_bind_le false p f l hf).trans (Nat.add_le_add_right hp l)

private theorem after {k : ℕ} {p : Program b width n α} {f : α → Program b width n β}
    (hp : OpsAtMost k p) (hf : ∀ a, OpsAtMost 0 (f a)) : OpsAtMost k (p >>= f) := hp.bind hf

private theorem map {k : ℕ} {p : Program b width n α} (hp : OpsAtMost k p) (f : α → β) :
    OpsAtMost k (f <$> p) := hp.after (fun a => done (f a))

private theorem rewire {k : ℕ} {p : Program b width n α} (hp : OpsAtMost k p) (wires : Fin n ↪ Fin m) :
    OpsAtMost k (p.rewire wires) := by
  rw [OpsAtMost, GTransition.maxOperations_rewire]
  exact hp

private theorem forM {γ : Type} (xs : List γ) (f : γ → Program b width n Unit)
    (k : ℕ) (h : ∀ x ∈ xs, OpsAtMost k (f x)) :
    OpsAtMost (xs.length * k) (xs.forM f) := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact done PUnit.unit
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h x (List.mem_cons_self ..)).bind fun _ => ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem mapM {γ : Type} (xs : List γ) (f : γ → Program b width n α)
    (k : ℕ) (h : ∀ x ∈ xs, OpsAtMost k (f x)) :
    OpsAtMost (xs.length * k) (xs.mapM f) := by
  unfold List.mapM
  suffices hh : ∀ acc, OpsAtMost (xs.length * k) (List.mapM.loop f xs acc) from hh []
  induction xs with
  | nil =>
    intro acc
    rw [List.length_nil, Nat.zero_mul]
    exact done acc.reverse
  | cons x xs ih =>
    intro acc
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h x (List.mem_cons_self ..)).bind fun a =>
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (a :: acc)

private theorem foldlM {γ : Type} (xs : List γ) (f : α → γ → Program b width n α)
    (k : ℕ) (h : ∀ a x, x ∈ xs → OpsAtMost k (f a x)) (a : α) :
    OpsAtMost (xs.length * k) (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact done a
  | cons x xs ih =>
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h a x (List.mem_cons_self ..)).bind (ih fun a y hy => h a y (List.mem_cons_of_mem _ hy))

private theorem flip (wire : Fin n) : OpsAtMost 6 (Program.flip wire : Program b width n Unit) := by
  exact le_rfl

private theorem measureWord {k : ℕ} (wires : Fin k → Fin n) :
    OpsAtMost k (Program.measureWord wires : Program b width n (QWord k)) := by
  induction k with
  | zero => exact done _
  | succ k ih =>
    simp only [Program.measureWord, Nat.add_comm k 1]
    apply bind (measure _)
    intro bit
    simpa only [Nat.add_zero] using (ih _).bind fun bits => done (Fin.cons (α := fun _ => Bool) bit bits)

private theorem reversible (gates : List ReversibleGate) :
    OpsAtMost (gates.length * 34) (applyReversible gates : Program b width n Unit) := by
  unfold applyReversible
  apply forM
  intro g _
  split
  · apply weaken (forM _ _ 1 fun x _ => gate x.val _)
    simpa using reversibleGate_expand_length_le g
  · exact (done ()).weaken (Nat.zero_le _)

end OpsAtMost

private theorem ops_writeControlledPoint {b width : ℕ} (pair : RawPointPair width) :
    OpsAtMost (7 * width) (writeControlledPoint pair : Program b width (phaseRunQubits b width) Unit) := by
  unfold writeControlledPoint
  rw [Nat.mul_comm]
  refine (OpsAtMost.forM _ _ 7 (fun i _ => ?_)).weaken (by simp)
  dsimp only
  split
  case' isTrue =>
    refine (OpsAtMost.flip _).bind (l := 1) ?_
    intro _
  all_goals
    split
    · first | exact OpsAtMost.gate _ _ | exact (OpsAtMost.gate _ _).weaken (by decide)
    · exact (OpsAtMost.done ()).weaken (by decide)

private theorem ops_actorAttempt (b order width : ℕ) :
    OpsAtMost (b + (10 * b + 1) * 34 + 1) (actorAttemptProgram b order width) := by
  unfold actorAttemptProgram
  have hg : OpsAtMost b ((List.finRange b).forM fun i =>
      let wire := (Fin.castAddEmb 1).trans (Fin.castAddEmb (b + 1)) i
      (Program.applyGate (.h wire) wire.isLt : Program b width _ Unit)) := by
    simpa only [List.length_finRange, Nat.mul_one] using
      OpsAtMost.forM (List.finRange b) _ 1 (fun _ _ => OpsAtMost.gate _ _)
  apply (hg.bind (fun _ => (OpsAtMost.reversible _).bind fun _ => OpsAtMost.measure _)).weaken
  have h := xorLessThan_length b 0 order (b + 1) b
  change b + ((xorLessThan b 0 order (b + 1) b).length * 34 + 1) ≤ _
  omega

private theorem ops_prepareActor (b order width : ℕ) :
    OpsAtMost (b ^ 2 * (b + (10 * b + 1) * 34 + 1)) (prepareActor b order width) := by
  unfold prepareActor
  let cap := b + (10 * b + 1) * 34 + 1
  let slots := List.finRange (b ^ 2)
  change OpsAtMost (b ^ 2 * cap) (slots.foldr _ _)
  suffices h : OpsAtMost (slots.length * cap) (slots.foldr _ _) from h.weaken (by simp [slots])
  induction slots with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact OpsAtMost.done _
  | cons slot slots ih =>
    rw [List.foldr_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply ((ops_actorAttempt b order width).rewire _).bind
    intro accepted
    split
    · exact (OpsAtMost.done _).weaken (Nat.zero_le _)
    · exact ih

private theorem ops_trialPoint (b width : ℕ) (pair : RawPointPair width) :
    OpsAtMost (1 + (7 * width + (1 + (7 * width + width)))) (trialPointProgram b width pair) := by
  unfold trialPointProgram
  apply (OpsAtMost.gate _ _).bind
  intro _
  apply (ops_writeControlledPoint pair).bind
  intro _
  apply (OpsAtMost.action _).bind
  intro _
  apply (ops_writeControlledPoint pair).bind
  intro _
  simpa only [Nat.add_zero] using (OpsAtMost.measureWord _).bind (fun _ => OpsAtMost.done ())

def phaseTestOperations (b : ℕ) : ℕ := 1 + ((117 * b + 28) * 34 + (6 + (1 + (1 + 6))))

private theorem ops_hadamardTest (b order width constant : ℕ) (sine : Bool) :
    OpsAtMost (phaseTestOperations b) (hadamardTest b order width constant sine) := by
  unfold hadamardTest phaseTestOperations
  apply (OpsAtMost.gate _ _).bind
  intro _
  apply OpsAtMost.bind ((OpsAtMost.reversible _).weaken
    (Nat.mul_le_mul_right 34 (controlledTranslation_length_le b order constant)))
  intro _
  split
  case' isTrue =>
    have hp : OpsAtMost 6 ((List.range 6).forM fun _ =>
        Program.applyGate (.t (0 : ℕ)) (by unfold PaperGate.WellFormed trialTestQubits; omega) :
        Program b width (trialTestQubits b) Unit) := by
      simpa only [List.length_range, Nat.mul_one] using
        OpsAtMost.forM (List.range 6) _ 1 (fun _ _ => OpsAtMost.gate _ _)
    apply hp.bind
    intro _
  case' isFalse =>
    apply OpsAtMost.weaken (k := 1 + (1 + 6)) (h := Nat.le_add_left _ _)
  all_goals
    apply (OpsAtMost.gate _ _).bind
    intro _
    apply (OpsAtMost.measure _).bind
    intro outcome
    split
    · simpa only [Nat.add_zero] using (OpsAtMost.flip _).bind (fun _ => OpsAtMost.done outcome)
    · exact (OpsAtMost.done _).weaken (by decide)

private theorem ops_trialMean_of_test {b width n k : ℕ}
    (test : Program b width n Bool) (htest : OpsAtMost k test) (repetitions : ℕ) :
    OpsAtMost (repetitions * k) (do
      let total ← (List.range repetitions).foldlM (fun (total : ℤ) _ => do
        let outcome ← test
        pure (total + hadamardScore outcome)) 0
      pure ((total : ℚ) / repetitions) : Program b width n ℚ) := by
  apply OpsAtMost.after
  · have h := OpsAtMost.foldlM (List.range repetitions)
      (fun (total : ℤ) (_ : ℕ) => do
        let outcome ← test
        pure (total + hadamardScore outcome)) k
      (fun total _ _ => htest.after
        (fun outcome => OpsAtMost.done (total + hadamardScore outcome))) 0
    simpa only [List.length_range] using h
  · intro _
    exact OpsAtMost.done _

private theorem ops_trialMean (b order width constant : ℕ) (sine : Bool) :
    OpsAtMost (trialRepetitions b * phaseTestOperations b) (trialMean b order width constant sine) :=
  ops_trialMean_of_test _ (ops_hadamardTest b order width constant sine) (trialRepetitions b)

def phaseEstimateOperations (b : ℕ) : ℕ :=
  (b + 1) * (trialRepetitions b * phaseTestOperations b + trialRepetitions b * phaseTestOperations b)

private theorem ops_estimate_of_means {b width n k : ℕ} {α : Type} (count : ℕ)
    (mean : Fin count → Bool → Program b width n ℚ) (hm : ∀ i s, OpsAtMost k (mean i s))
    (estimate : List (ℚ × ℚ) → α) :
    OpsAtMost (count * (k + k)) (do
      let means ← (List.finRange count).mapM fun i => do
        let cosine ← mean i false
        let sine ← mean i true
        pure (cosine, sine)
      pure (estimate means) : Program b width n α) := by
  apply OpsAtMost.after
  · have h := OpsAtMost.mapM (List.finRange count) (fun i => do
      let cosine ← mean i false
      let sine ← mean i true
      pure (cosine, sine))
      (k + k) (fun i _ => (hm i false).bind fun cosine =>
        (hm i true).after fun sine => OpsAtMost.done (cosine, sine))
    simpa only [List.length_finRange] using h
  · intro _
    exact OpsAtMost.done _

private theorem ops_trialEstimate (b order width : ℕ) :
    OpsAtMost (phaseEstimateOperations b) (trialEstimateProgram b order width) :=
  ops_estimate_of_means (b + 1) (fun i s => trialMean b order width (2 ^ i.val % order) s)
    (fun i s => ops_trialMean b order width (2 ^ i.val % order) s)
    (fun means => estimateLabel b order fun i => means[i.val]?.getD (0, 0))

/-- A polynomial accounting for every ordinary gate, measurement, and action in one trial. -/
def phaseTrialOperations (b width : ℕ) : ℕ :=
  b ^ 2 * (b + (10 * b + 1) * 34 + 1) +
    (b * 3 * 34 + (1 + (7 * width + (1 + (7 * width + width))) +
      (b * 3 * 34 + phaseEstimateOperations b)))

theorem phaseTrialOperations_bound (b order width : ℕ) (pair : RawPointPair width) :
    (rawTrialProgram b order width pair).maxOperations false ≤ phaseTrialOperations b width := by
  unfold rawTrialProgram phaseTrialOperations
  apply ((ops_prepareActor b order width).rewire _).bind
  intro accepted
  cases accepted with
  | none => exact (OpsAtMost.done _).weaken (Nat.zero_le _)
  | some slot =>
    apply OpsAtMost.bind ((OpsAtMost.reversible _).weaken
      (Nat.mul_le_mul_right 34 (swapRegisters_length _ _ _)))
    intro _
    apply ((ops_trialPoint b width pair).rewire _).bind
    intro _
    apply OpsAtMost.bind ((OpsAtMost.reversible _).weaken
      (Nat.mul_le_mul_right 34 (swapRegisters_length _ _ _)))
    intro _
    exact ((ops_trialEstimate b order width).rewire _).map some

private theorem ops_runPhaseTerm {b order width n : ℕ} (J : ℕ) (q : ℚ) (acc : Fin n)
    (attempts : List (Program b width n (Option (ZMod order)) × {wire : Fin n // acc ≠ wire})) (cap : ℕ)
    (h : ∀ x ∈ attempts, OpsAtMost cap x.1) (header running : ZMod order) :
    OpsAtMost (attempts.length * (cap + 2)) (runPhaseTerm J q acc attempts header running) := by
  unfold runPhaseTerm
  induction attempts generalizing header running with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact OpsAtMost.done _
  | cons x xs ih =>
    rcases x with ⟨trial, target⟩
    rw [List.length_cons, Nat.succ_mul, List.foldr_cons,
      Nat.add_comm (xs.length * (cap + 2)) (cap + 2), Nat.add_assoc]
    apply (h _ (List.mem_cons_self ..)).bind
    intro result
    cases result with
    | none => exact (OpsAtMost.done _).weaken (Nat.zero_le _)
    | some value =>
      dsimp only
      have hrec := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      split
      · have hf : OpsAtMost 2 (fusionStep acc target.val target.property : Program b width n Bool) :=
          (OpsAtMost.gate _ _).bind fun _ => OpsAtMost.measure _
        apply hf.bind
        intro z
        split
        · exact hrec _ _
        · exact (OpsAtMost.done _).weaken (Nat.zero_le _)
      · exact (hrec header running).weaken (Nat.le_add_left _ _)

/-- An ordinary-operation bound for Phase, including its initialization and fusion gates. -/
def phaseOperations (b width J v m : ℕ) : ℕ :=
  1 + m * (phaseTermCap J v * (phaseTrialOperations b width + 2))

private theorem ops_foldr {b width n : ℕ} {γ δ τ : Type} (xs : List γ)
    (step : γ → (δ → Program b width n τ) → δ → Program b width n τ)
    (start : δ → Program b width n τ) (cap : ℕ)
    (hstart : ∀ d, OpsAtMost 0 (start d))
    (hstep : ∀ x ∈ xs, ∀ (next : δ → Program b width n τ) (k : ℕ),
      (∀ d, OpsAtMost k (next d)) → ∀ d, OpsAtMost (cap + k) (step x next d))
    (d : δ) : OpsAtMost (xs.length * cap) (xs.foldr step start d) := by
  induction xs generalizing d with
  | nil => simpa only [List.length_nil, Nat.zero_mul, List.foldr_nil] using hstart d
  | cons x xs ih =>
    have hb := hstep x (List.mem_cons_self ..) (xs.foldr step start) (xs.length * cap)
      (ih (fun x hx => hstep x (List.mem_cons_of_mem _ hx))) d
    simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * cap) cap, List.foldr_cons]
      using hb

set_option backward.isDefEq.respectTransparency false in
theorem phaseOperations_bound (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    (phaseProgramRaw b order width J v terms).maxOperations false ≤
      phaseOperations b width J v terms.length := by
  unfold phaseProgramRaw phaseOperations
  apply (OpsAtMost.gate _ _).bind
  intro _
  dsimp only
  refine (ops_foldr (List.finRange terms.length) _ _
    (phaseTermCap J v * (phaseTrialOperations b width + 2))
    (fun _ => OpsAtMost.done _) (fun i _ next k hnext header => ?_) 0).weaken (by simp)
  split
  · exact (hnext _).weaken (Nat.le_add_left _ _)
  · apply OpsAtMost.bind
    · refine OpsAtMost.weaken (ops_runPhaseTerm _ _ _ _ (phaseTrialOperations b width) ?_ _ _) ?_
      · intro t ht
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        exact OpsAtMost.rewire (phaseTrialOperations_bound _ _ _ _) _
      · rw [List.length_map, List.length_finRange]
    · intro result
      cases result with
      | none => exact (OpsAtMost.done _).weaken (Nat.zero_le _)
      | some header' => exact hnext header'

end LevelledHE.Lib.GSetupAlt
end
