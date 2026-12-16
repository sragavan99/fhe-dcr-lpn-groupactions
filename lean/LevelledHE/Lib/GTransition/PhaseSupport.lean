module

public import LevelledHE.Lib.GTransition.TrialSupport
public import LevelledHE.Defs.G.Transition

@[expose] public section

namespace LevelledHE.Lib.GTransition

open G P2 Cslib.Quantum

private def LeavesFresh {b n : ℕ} {α : Type} (D : G.GroupAction b)
    (p : Program b D.pointBits n α) (ρ : Density (QWord n))
    (Q : Density (QWord n) → Prop) : Prop :=
  p.SupportedCalls D.toGroupAction ρ ∧
    ∀ h r out, out ∈ (G.Program.runJointFrom D.coherentGate .exact p ρ h r).support → Q out.2.2.2

private theorem leavesFresh_pure {b n : ℕ} {α : Type} (D : G.GroupAction b) (a : α)
    (ρ : Density (QWord n)) (Q : Density (QWord n) → Prop) (hq : Q ρ) :
    LeavesFresh D (pure a) ρ Q := by
  refine ⟨trivial, fun h r out ho => ?_⟩
  rw [(PMF.mem_support_pure_iff (h, r, a, ρ) out).mp ho]
  exact hq

private theorem leavesFresh_bind {b n : ℕ} {α β : Type} (D : G.GroupAction b)
    (p : Program b D.pointBits n α) (next : α → Program b D.pointBits n β)
    (ρ : Density (QWord n)) (Q : Density (QWord n) → Prop)
    (honly : G.Program.OnlyAction p) (hp : p.SupportedCalls D.toGroupAction ρ)
    (hnext : ∀ h r out, out ∈ (G.Program.runJointFrom D.coherentGate .exact p ρ h r).support →
      LeavesFresh D (next out.2.2.1) out.2.2.2 Q) :
    LeavesFresh D (p.bind next) ρ Q := by
  refine ⟨supportedCalls_bind_of_run D p next ρ hp honly [] [] (fun out ho => (hnext [] [] out ho).1), ?_⟩
  intro h r out ho
  rw [GInfra.runJointFrom_bind] at ho
  obtain ⟨mid, hm, hpost⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  exact (hnext h r mid hm).2 mid.1 mid.2.1 out hpost

private theorem leavesFresh_fusion {b n m : ℕ} (D : G.GroupAction b)
    (control target : Fin n) (hne : control ≠ target) (ρ : Density (QWord n))
    (wires : Fin m ↪ Fin n) (hρ : FreshOn wires ρ)
    (hc : ∀ i, control ≠ wires i) (ht : ∀ i, target ≠ wires i)
    (history record : List Bool) (out : List Bool × List Bool × Bool × Density (QWord n))
    (ho : out ∈ (G.Program.runJointFrom D.coherentGate .exact
      (fusionStep control target hne) ρ history record).support) :
    FreshOn wires out.2.2.2 := by
  classical
  let gate := (PaperGate.cnot control.val target.val).matrix
    ⟨control.isLt, target.isLt, fun h => hne (Fin.ext h)⟩
  change out ∈ (((ρ.applyUnitary gate).measure (fun x => x target)).bind (fun (bit, post) =>
    PMF.pure (history ++ [bit], record ++ [bit], bit, post))).support at ho
  obtain ⟨⟨bit, post⟩, hm, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  rw [(PMF.mem_support_pure_iff _ _).mp hp]
  apply supportedOn_measure_of_mem _ _ _ (bit, post) hm
  change FreshOn wires (ρ.applyUnitary gate)
  simp only [gate, PaperGate.matrix]
  apply FreshOn.place ρ hρ _ _
  intro i j
  fin_cases i
  · exact hc j
  · exact ht j

def phaseWires (b width J v m : ℕ) (i : Fin m) (j : Fin (phaseTermCap J v)) :
    Fin (rawTrialQubits b width) ↪ Fin (phaseQubits b width J v m) :=
  ((blockWires j).trans (blockWires i)).trans (Fin.natAddEmb 1)

theorem phaseWires_ne_acc (b width J v m : ℕ) (i : Fin m) (j : Fin (phaseTermCap J v))
    (k : Fin (rawTrialQubits b width)) :
    phaseAccumulator b width J v m ≠ phaseWires b width J v m i j k := by
  intro heq
  have h := congrArg Fin.val heq
  change 0 = 1 + _ at h
  omega

theorem phaseWires_disjoint {b width J v m : ℕ}
    (left right : Fin m × Fin (phaseTermCap J v)) (hne : left ≠ right)
    (u v' : Fin (rawTrialQubits b width)) :
    phaseWires b width J v m left.1 left.2 u ≠ phaseWires b width J v m right.1 right.2 v' := by
  intro h
  apply hne
  have ho : (left.1, blockWires left.2 u) = (right.1, blockWires right.2 v') :=
    finProdFinEquiv.injective ((Fin.natAddEmb 1).injective h)
  have hi := congrArg (fun p : Fin m × Fin (phaseTermCap J v * rawTrialQubits b width) => p.1) ho
  have hj := congrArg (fun p : Fin (phaseTermCap J v) × Fin (rawTrialQubits b width) => p.1)
    (finProdFinEquiv.injective (congrArg Prod.snd ho))
  exact Prod.ext hi hj

private def phaseJob {b : ℕ} (D : G.GroupAction b) (J v m : ℕ) (pair : PointPair D.Point)
    (s : Fin m × Fin (phaseTermCap J v)) :
    Program b D.pointBits (phaseQubits b D.pointBits J v m) (Option D.Group) ×
      {wire : Fin (phaseQubits b D.pointBits J v m) // phaseAccumulator b D.pointBits J v m ≠ wire} :=
  let wires := phaseWires b D.pointBits J v m s.1 s.2
  ((rawTrialProcedure D pair).program.rewire wires,
    ⟨wires (rawTrialWire b D.pointBits), phaseWires_ne_acc b D.pointBits J v m s.1 s.2 _⟩)

private theorem phaseJob_onlyAction {b : ℕ} (D : G.GroupAction b) (J v m : ℕ)
    (pair : PointPair D.Point) (s : Fin m × Fin (phaseTermCap J v)) :
    G.Program.OnlyAction (phaseJob D J v m pair s).1 :=
  onlyAction_rewire _ _ (rawTrial_action_calls b D.order D.pointBits (G.encodePointPair D pair)).1

private theorem phaseJob_supported {b : ℕ} (D : G.GroupAction b) (J v m : ℕ)
    (pair : PointPair D.Point) (s : Fin m × Fin (phaseTermCap J v))
    (ρ : Density (QWord (phaseQubits b D.pointBits J v m)))
    (hρ : FreshOn (phaseWires b D.pointBits J v m s.1 s.2) ρ) :
    (phaseJob D J v m pair s).1.SupportedCalls D.toGroupAction ρ := by
  obtain ⟨outside, rfl⟩ := hρ.split_zero
  exact (GInfra.supportedCalls_rewire D.toGroupAction (rawTrialProcedure D pair).program _
    (rawTrialProcedure D pair).initialState outside).mpr (rawTrial_supported D pair)

private def termOnJobs {b : ℕ} (D : G.GroupAction b) (J v m : ℕ)
    (pair : PointPair D.Point) (coefficient : ℚ) (slots : List (Fin m × Fin (phaseTermCap J v)))
    (header running : D.Group) : Program b D.pointBits (phaseQubits b D.pointBits J v m) (Option D.Group) :=
  runPhaseTerm J coefficient (phaseAccumulator b D.pointBits J v m)
    (slots.map (phaseJob D J v m pair)) header running

private theorem termOnJobs_onlyAction {b : ℕ} (D : G.GroupAction b) (J v m : ℕ)
    (pair : PointPair D.Point) (coefficient : ℚ) (slots : List (Fin m × Fin (phaseTermCap J v)))
    (header running : D.Group) :
    G.Program.OnlyAction (termOnJobs D J v m pair coefficient slots header running) := by
  induction slots generalizing header running with
  | nil => trivial
  | cons slot slots ih =>
    unfold termOnJobs
    simp only [List.map_cons, runPhaseTerm, List.foldr_cons]
    apply onlyAction_bind _ _ (phaseJob_onlyAction D J v m pair slot)
    intro value
    cases value with
    | none => trivial
    | some estimate =>
      dsimp only
      split
      · apply onlyAction_bind _ _ (by exact fun _ => trivial)
        intro sign
        cases sign
        · trivial
        · exact ih _ _
      · exact ih _ _

private theorem termOnJobs_preserves {b : ℕ} (D : G.GroupAction b) (J v m : ℕ)
    (pair : PointPair D.Point) (coefficient : ℚ) (slots remaining : List (Fin m × Fin (phaseTermCap J v)))
    (distinct : (slots ++ remaining).Nodup)
    (header running : D.Group) (ρ : Density (QWord (phaseQubits b D.pointBits J v m)))
    (hρ : ∀ s ∈ slots ++ remaining, FreshOn (phaseWires b D.pointBits J v m s.1 s.2) ρ) :
    LeavesFresh D (termOnJobs D J v m pair coefficient slots header running) ρ
      (fun post => ∀ s ∈ remaining, FreshOn (phaseWires b D.pointBits J v m s.1 s.2) post) := by
  let wires := fun (s : Fin m × Fin (phaseTermCap J v)) => phaseWires b D.pointBits J v m s.1 s.2
  let acc := phaseAccumulator b D.pointBits J v m
  induction slots generalizing header running ρ with
  | nil => exact leavesFresh_pure D none ρ _ hρ
  | cons slot slots ih =>
    let p := (phaseJob D J v m pair slot).1
    let target := (phaseJob D J v m pair slot).2
    have ht : target.val = wires slot (rawTrialWire b D.pointBits) := rfl
    have hslot : FreshOn (wires slot) ρ := hρ slot (List.mem_cons_self ..)
    have hnd := List.nodup_cons.mp distinct
    unfold termOnJobs
    simp only [List.map_cons, runPhaseTerm, List.foldr_cons]
    apply leavesFresh_bind D p _ ρ _ (phaseJob_onlyAction D J v m pair slot)
      (phaseJob_supported D J v m pair slot ρ hslot)
    intro his rec mid hmid
    let post := mid.2.2.2
    have hf (s : Fin m × Fin (phaseTermCap J v)) (hs : s ∈ slots ++ remaining) :
        FreshOn (wires s) post := by
      have hne : slot ≠ s := fun heq => hnd.1 (heq ▸ hs)
      exact FreshOn.rewire_support D.coherentGate .exact (rawTrialProcedure D pair).program
        (wires slot) (wires s) (phaseWires_disjoint slot s hne)
        ρ hslot (hρ s (List.mem_cons_of_mem _ hs)) his rec mid hmid
    cases hmidOpt : mid.2.2.1 with
    | none => exact leavesFresh_pure D none post _ (fun s hs => hf s (List.mem_append_right _ hs))
    | some estimate =>
      dsimp only
      by_cases hfilter : phaseFilter J (running + estimate) coefficient = true
      · rw [ite_eq_left hfilter]
        apply leavesFresh_bind D (fusionStep acc target.val target.property) _ post _
          (by exact fun _ => trivial) (by exact fun _ _ => trivial)
        intro hi re fused hFused
        have hF (s : Fin m × Fin (phaseTermCap J v)) (hs : s ∈ slots ++ remaining) :
            FreshOn (wires s) fused.2.2.2 := by
          have hne : slot ≠ s := fun heq => hnd.1 (heq ▸ hs)
          have hd (j : Fin (rawTrialQubits b D.pointBits)) : target.val ≠ wires s j :=
            ht ▸ phaseWires_disjoint slot s hne (rawTrialWire _ _) j
          exact leavesFresh_fusion D acc target.val target.property post (wires s)
            (hf s hs) (phaseWires_ne_acc b D.pointBits J v m s.1 s.2) hd hi re fused hFused
        cases hSign : fused.2.2.1 with
        | false =>
          exact leavesFresh_pure D _ _ _ (fun s hs => hF s (List.mem_append_right _ hs))
        | true => exact ih hnd.2 _ _ _ hF
      · rw [ite_eq_right hfilter]
        exact ih hnd.2 _ _ _ hf

def termSlots {m : ℕ} (J v : ℕ) (i : Fin m) : List (Fin m × Fin (phaseTermCap J v)) :=
  (List.finRange (phaseTermCap J v)).map (Prod.mk i)

def remainingSlots {m : ℕ} (J v : ℕ) (indices : List (Fin m)) :
    List (Fin m × Fin (phaseTermCap J v)) :=
  indices.flatMap (termSlots J v)

theorem termSlots_nodup {m : ℕ} (J v : ℕ) (indices : List (Fin m)) (hn : indices.Nodup) :
    (remainingSlots J v indices).Nodup := by
  unfold remainingSlots
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply hn.imp
  intro i j hij t hi hj
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
  obtain ⟨w, _, h⟩ := List.mem_map.mp hj
  exact hij (congrArg Prod.fst h).symm

def phaseRawTerm {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (terms : List (RawPointPair D.pointBits × ℚ)) (i : Fin terms.length) (header : D.Group) :
    Program b D.pointBits (phaseQubits b D.pointBits J v terms.length) (Option D.Group) :=
  let (pair, coefficient) := terms.get i
  let acc := phaseAccumulator b D.pointBits J v terms.length
  let attempts := (List.finRange (phaseTermCap J v)).map fun j =>
    let wires := phaseWires b D.pointBits J v terms.length i j
    let target := wires (rawTrialWire b D.pointBits)
    ((rawTrialProgram b D.order D.pointBits pair).rewire wires,
      (⟨target, phaseWires_ne_acc b D.pointBits J v terms.length i j _⟩ : {wire // acc ≠ wire}))
  runPhaseTerm J coefficient acc attempts header 0

private theorem phaseRawTerm_canonical {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (terms : List (RawPointPair D.pointBits × ℚ)) (i : Fin terms.length) (header : D.Group)
    (pair : PointPair D.Point) (hp : (terms.get i).1 = G.encodePointPair D pair) :
    phaseRawTerm D J v terms i header =
      termOnJobs D J v terms.length pair (terms.get i).2 (termSlots J v i) header 0 := by
  simp only [phaseRawTerm, termOnJobs, termSlots, List.map_map, phaseJob, Function.comp_def,
    rawTrialProcedure]
  change runPhaseTerm J (terms.get i).2 _ ((List.finRange (phaseTermCap J v)).map (fun j =>
    ((rawTrialProgram b D.order D.pointBits (terms.get i).1).rewire _, _))) header 0 = _
  rw [hp]

def phaseRawTerms {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (terms : List (RawPointPair D.pointBits × ℚ)) (indices : List (Fin terms.length)) :
    D.Group → Program b D.pointBits (phaseQubits b D.pointBits J v terms.length) (Option D.Group) :=
  indices.foldr (fun i later header =>
    if (terms.get i).2 = 0 then later header else
      (phaseRawTerm D J v terms i header).bind (fun value =>
        match value with
        | none => pure none
        | some value => later value)) (fun header => pure (some header))

private theorem phaseRawTerms_supported {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (terms : List (RawPointPair D.pointBits × ℚ))
    (canonical : ∀ i : Fin terms.length, ∃ pair : PointPair D.Point, (terms.get i).1 = G.encodePointPair D pair)
    (indices : List (Fin terms.length)) (hnd : indices.Nodup)
    (header : D.Group) (ρ : Density (QWord (phaseQubits b D.pointBits J v terms.length)))
    (hρ : ∀ s ∈ remainingSlots J v indices,
      FreshOn (phaseWires b D.pointBits J v terms.length s.1 s.2) ρ) :
    (phaseRawTerms D J v terms indices header).SupportedCalls D.toGroupAction ρ := by
  induction indices generalizing header ρ with
  | nil => trivial
  | cons i indices ih =>
    have hTail : indices.Nodup := (List.nodup_cons.mp hnd).2
    unfold phaseRawTerms
    rw [List.foldr_cons]
    by_cases hcoeff : (terms.get i).2 = 0
    · rw [ite_eq_left hcoeff]
      exact ih hTail _ _ (fun s hs => hρ s (List.mem_append_right _ hs))
    · rw [ite_eq_right hcoeff]
      obtain ⟨pair, hpair⟩ := canonical i
      rw [phaseRawTerm_canonical D J v terms i header pair hpair]
      let slots := termSlots J v i
      let remaining := remainingSlots J v indices
      let term := termOnJobs D J v terms.length pair (terms.get i).2 slots header 0
      have hterm := termOnJobs_preserves D J v terms.length pair (terms.get i).2 slots remaining
        (termSlots_nodup J v (i :: indices) hnd) header 0 ρ hρ
      apply supportedCalls_bind_of_run D term _ ρ hterm.1
        (termOnJobs_onlyAction D J v terms.length pair (terms.get i).2 slots header 0) [] []
      intro result hr
      cases h : result.2.2.1 with
      | none => trivial
      | some value => exact ih hTail value result.2.2.2 (hterm.2 [] [] result hr)

theorem phaseProgramRaw_as_fold {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (raw : List (RawPointPair D.pointBits × ℚ)) :
    let acc := phaseAccumulator b D.pointBits J v raw.length
    phaseProgramRaw b D.order D.pointBits J v raw =
      (Program.applyGate (.h acc.val) acc.isLt).bind
        (fun _ => phaseRawTerms D J v raw (List.finRange raw.length) 0) := by
  dsimp only
  unfold phaseProgramRaw
  dsimp only [phaseRawTerms]
  congr 2
  simp only [phaseRawTerm, phaseWires, Bind.bind]
  funext _
  apply congrFun (congrArg (fun f => List.foldr f (fun x : D.Group =>
    (pure (some x) : Program b D.pointBits (phaseQubits b D.pointBits J v raw.length) (Option D.Group)))
    (List.finRange raw.length)) ?_) 0
  funext i later header
  by_cases hc : (raw.get i).2 = 0
  · simp only [hc, ite_true]
  · simp only [hc, ite_false]
    congr 1
    funext value
    cases value <;> rfl

/-- Every Phase trial call is on a fresh register containing a canonically encoded pair. -/
theorem phaseProcedure_supported {b : ℕ} (D : G.GroupAction b) (J v : ℕ)
    (terms : List (PointPair D.Point × ℚ)) :
    (phaseProcedure D J v terms).program.SupportedCalls D.toGroupAction
      (phaseProcedure D J v terms).initialState := by
  let raw := terms.map fun (pair, coefficient) => (G.encodePointPair D pair, coefficient)
  let acc := phaseAccumulator b D.pointBits J v raw.length
  let p := phaseRawTerms D J v raw (List.finRange raw.length) 0
  have hp := phaseProgramRaw_as_fold D J v raw
  change (phaseProgramRaw b D.order D.pointBits J v raw).SupportedCalls D.toGroupAction
    (Density.basis (fun _ => false))
  rw [hp]
  change p.SupportedCalls D.toGroupAction
    ((Density.basis (fun _ => false)).applyUnitary ((PaperGate.h acc.val).matrix acc.isLt))
  have hcanon (i : Fin raw.length) : ∃ pair, (raw.get i).1 = G.encodePointPair D pair := by
    have hi : i.val < terms.length := by simpa [raw] using i.isLt
    refine ⟨(terms.get ⟨i.val, hi⟩).1, ?_⟩
    simp [raw, List.get_eq_getElem]
  apply phaseRawTerms_supported D J v raw hcanon _ (List.nodup_finRange _) 0
  intro s _
  exact FreshOn.place _ (freshOn_basis_zero _) (oneWire acc) Gate.hadamard
    (fun _ j => phaseWires_ne_acc b D.pointBits J v raw.length s.1 s.2 j)

end LevelledHE.Lib.GTransition

end
