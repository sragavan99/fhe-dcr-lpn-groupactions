module

public import LevelledHE.Lib.MajorityAlt.Invocation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Probability Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Turing.MultiTapeMachine.Sequential

/-- The two complete adversary input words and the bit used by the final comparison. -/
abbrev PackedCalls := List Bool × List Bool × Bool

abbrev encPackedCalls : PackedCalls ↪ List Bool := encProd encBits (encProd encBits encBool)

private def packedWord (i : Fin 3) (a : PackedCalls) : List Bool := ![a.1, a.2.1, [a.2.2]] i

private theorem packedWord_linear (i : Fin 3) :
    ComputableInDegree (packedWord i) encPackedCalls encBits 1 1 := by
  have h := ComputableInDegree.snd encBits (encProd encBits encBool)
  fin_cases i
  · exact ComputableInDegree.fst encBits (encProd encBits encBool)
  · exact h.fst'
  · exact h.snd'.of_enc_eq (fun _ => rfl)

private abbrev banks (k : ℕ) := k + 2 + (k + 2)

private def bankWord (k r : ℕ) (i : Fin 3) : Fin (banks k + (1 + r)) :=
  ![⟨k, by dsimp only [banks]; omega⟩,
    ⟨k + 2 + k, by dsimp only [banks]; omega⟩,
    ⟨banks k, by omega⟩] i

private def loadPort (k r : ℕ) : Fin (3 + r) ↪ Fin (banks k + (1 + r)) :=
  ⟨Fin.addCases (bankWord k r) ((fun i => Fin.natAdd (banks k) (Fin.natAdd 1 i))), by
    intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · simp only [Fin.addCases_left] at h
      congr 1
      rename_i i j
      fin_cases i <;> fin_cases j
      all_goals try rfl
      all_goals
        have h' := congrArg Fin.val h
        simp [bankWord, banks] at h'
      all_goals omega
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      rename_i i j
      fin_cases i
      all_goals
        have h' := congrArg Fin.val h
        simp [bankWord, banks] at h'
      all_goals omega
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      rename_i i j
      fin_cases j
      all_goals
        have h' := congrArg Fin.val h
        simp [bankWord, banks] at h'
      all_goals omega
    · simpa only [Fin.addCases_right, Fin.natAdd_inj] using h⟩

private theorem loadPort_left (k r : ℕ) (i : Fin 3) :
    loadPort k r (i.castAdd r) = bankWord k r i := by
  change Fin.addCases (motive := fun _ => Fin (banks k + (1 + r)))
    (bankWord k r) ((fun i => Fin.natAdd (banks k) (Fin.natAdd 1 i))) (i.castAdd r) = _
  rw [Fin.addCases_left]

private theorem loadPort_right (k r : ℕ) (i : Fin r) :
    loadPort k r (Fin.natAdd 3 i) = Fin.natAdd (banks k) (Fin.natAdd 1 i) := by
  change Fin.addCases (motive := fun _ => Fin (banks k + (1 + r)))
    (bankWord k r) ((fun i => Fin.natAdd (banks k) (Fin.natAdd 1 i))) (Fin.natAdd 3 i) = _
  rw [Fin.addCases_right]

private def loadedWord (k r : ℕ) (a : PackedCalls) (i : Fin (banks k + (1 + r))) : List Bool :=
  if i.val = k then a.1 else if i.val = k + 2 + k then a.2.1 else if i.val = banks k then [a.2.2] else []

private theorem run_load_banks {r t s : ℕ} {Q : Type} (load : MultiTapeTM (3 + r) Bool Q)
    (k : ℕ) (a : PackedCalls)
    (hload : TransformsTapes load (fun inp ws => inp = encPackedCalls a ∧ ws = fun _ => [])
      (fun _ _ ws out => ws = Fin.append (fun i => packedWord i a) (fun _ => []) ∧ out = []) t s) :
    (load.extendTapes (loadPort k r)).runFrom ((load.extendTapes (loadPort k r)).initCfg
      (encPackedCalls a)) t = wordsCfg (encPackedCalls a) none (loadedWord k r a) [] := by
  obtain ⟨ws, _, hrun, ⟨⟨hlen, rfl⟩, hblank⟩, _⟩ :=
    transformsTapes_iff_runFrom.mp (hload.extendTapes (loadPort k r))
      (encPackedCalls a) (fun _ => []) [] ⟨rfl, rfl⟩
  have hcontents : ws = loadedWord k r a := by
    funext i
    by_cases h : ∃ j, loadPort k r j = i
    · obtain ⟨j, rfl⟩ := h
      have hj := congrFun hlen j
      rw [hj]
      cases j using Fin.addCases with
      | left j =>
        fin_cases j
        all_goals simp [loadPort_left, bankWord, loadedWord, banks, packedWord]
        omega
      | right j =>
        simp only [loadPort_right, loadedWord, Fin.val_natAdd, Fin.append_right, banks]
        split_ifs <;> first | rfl | omega
    · rw [hblank i h]
      by_cases h₁ : i.val = k
      · exact (h ⟨(0 : Fin 3).castAdd r, Fin.ext (by simpa [loadPort_left, bankWord] using h₁.symm)⟩).elim
      by_cases h₂ : i.val = k + 2 + k
      · exact (h ⟨(1 : Fin 3).castAdd r, Fin.ext (by simpa [loadPort_left, bankWord] using h₂.symm)⟩).elim
      by_cases h₃ : i.val = banks k
      · exact (h ⟨(2 : Fin 3).castAdd r, Fin.ext (by simpa [loadPort_left, bankWord] using h₃.symm)⟩).elim
      simp only [loadedWord, h₁, h₂, h₃, ↓reduceIte]
  simpa only [initCfg_eq_wordsCfg, hcontents, List.nil_append] using hrun

private def flagTape (k r : ℕ) : Fin (banks k + (1 + r)) := ⟨banks k, by omega⟩

private def isMarker (k r : ℕ) (i : Fin (banks k + (1 + r))) : Bool :=
  decide (i.val = k + 1 ∨ i.val = k + 2 + k + 1)

/-- Emit the comparison bit and put the two virtual input boundary flags at cell `-1`. -/
private def markAndEmit (k r : ℕ) : MultiTapeTM (banks k + (1 + r)) Bool Bool :=
  ofTr false (fun state _ read =>
    if state then
      ⟨0, fun i => if isMarker k r i then (some (some true), 1) else (none, 0), none, none⟩
    else
      ⟨0, fun i => if isMarker k r i then (none, -1) else (none, 0), read (flagTape k r), some true⟩)

private def markedTapes (k r : ℕ) (a : PackedCalls)
    (i : Fin (banks k + (1 + r))) : ℤ → Option Bool :=
  let base := tapeOfList (loadedWord k r a i)
  if isMarker k r i then Function.update base (-1) (some true) else base

private theorem run_markAndEmit (k r : ℕ) (outer : List Bool) (a : PackedCalls) :
    (markAndEmit k r).runFrom (wordsCfg outer (some false) (loadedWord k r a) []) 2 =
      ⟨none, 1, markedTapes k r a, fun _ => 0, [a.2.2]⟩ := by
  have hflag : loadedWord k r a (flagTape k r) = [a.2.2] := by
    simp only [loadedWord, flagTape, Fin.val_mk]
    split_ifs <;> first | rfl | (dsimp only [banks] at *; omega)
  have hread : tapeOfList (loadedWord k r a (flagTape k r)) 0 = some a.2.2 := by
    rw [hflag]
    rfl
  have hmid : (markAndEmit k r).step (wordsCfg outer (some false) (loadedWord k r a) []) =
      ⟨some true, 1, (fun i => tapeOfList (loadedWord k r a i)),
        (fun i => if isMarker k r i then -1 else 0), [a.2.2]⟩ := by
    rw [step_of_state rfl]
    tm_step [markAndEmit, hread, Bool.false_eq_true]
  rw [runFrom_succ, runFrom_one, hmid, step_of_state rfl]
  tm_step [markAndEmit, markedTapes, ite_true]

private theorem run_prepare {r t s : ℕ} {Q : Type} (load : MultiTapeTM (3 + r) Bool Q)
    (k : ℕ) (a : PackedCalls)
    (hload : TransformsTapes load (fun inp ws => inp = encPackedCalls a ∧ ws = fun _ => [])
      (fun _ _ ws out => ws = Fin.append (fun i => packedWord i a) (fun _ => []) ∧ out = []) t s) :
    let prep := (load.extendTapes (loadPort k r)).seq (markAndEmit k r)
    prep.runFrom (prep.initCfg (encPackedCalls a)) (t + 2) =
      ⟨none, 1, markedTapes k r a, fun _ => 0, [a.2.2]⟩ := by
  exact MultiTapeTM.runFrom_seq (run_load_banks load k a hload) rfl
    (run_markAndEmit k r (encPackedCalls a) a) rfl

private def virtualBank (k : ℕ) (word : List Bool) : Fin (k + 2) → ℤ → Option Bool :=
  Fin.append (fun _ : Fin k => fun _ => none)
    ![tapeOfList word, Function.update (fun _ => none) (-1) (some true)]

private theorem markedTapes_formula (k r : ℕ) (a : PackedCalls)
    (i : Fin (banks k + (1 + r))) :
    markedTapes k r a i =
      if i.val = k + 1 ∨ i.val = k + 2 + k + 1 then Function.update (fun _ => none) (-1) (some true)
      else tapeOfList (loadedWord k r a i) := by
  simp only [markedTapes, isMarker, decide_eq_true_eq]
  split
  · congr 1
    simp only [loadedWord, banks]
    split_ifs <;> first | exact tapeOfList_nil | omega
  · rfl

private theorem virtualBank_layout (k r : ℕ) (a : PackedCalls) :
    Fin.append (virtualBank k a.1) (virtualBank k a.2.1) =
      fun (i : Fin (banks k)) => markedTapes k r a (i.castAdd (1 + r)) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      have hi := i.isLt
      simp only [Fin.append_left, virtualBank, markedTapes_formula, loadedWord, Fin.val_castAdd, banks]
      split_ifs <;> first | exact tapeOfList_nil.symm | omega
    | right i =>
      simp only [Fin.append_left, Fin.append_right, virtualBank, markedTapes_formula, loadedWord,
        banks, Fin.val_castAdd, Fin.val_natAdd]
      fin_cases i
      all_goals dsimp only
      all_goals split_ifs <;> first | rfl | omega
  | right i =>
    cases i using Fin.addCases with
    | left i =>
      have hi := i.isLt
      simp only [Fin.append_right, Fin.append_left, virtualBank, markedTapes_formula, loadedWord,
        Fin.val_castAdd, Fin.val_natAdd, banks]
      split_ifs <;> first | exact tapeOfList_nil.symm | omega
    | right i =>
      simp only [Fin.append_right, virtualBank, markedTapes_formula, loadedWord, banks,
        Fin.val_castAdd, Fin.val_natAdd]
      fin_cases i
      all_goals dsimp only
      all_goals split_ifs <;> first | rfl | omega

private theorem initial_virtual_tapes {k : ℕ} {Q : Type} (M : MultiTapePTM k Bool Q)
    (word outer out : List Bool) :
    (InputFromTape.config true ((M.initialConfig word).prependOutput out) outer 1).tapes =
      ⟨some M.initial, 1, virtualBank k word, fun _ => 0, out⟩ := by
  have h : ((M.initialConfig word).prependOutput out).tapes =
      wordsCfg word (some M.initial) (fun _ => []) out := by
    simp only [Config.prependOutput, initialConfig, Cfg.init_eq_wordsCfg, Cfg.prependOutput,
      wordsCfg, List.append_nil]
  change { MultiTapeTM.inCfg true ((M.initialConfig word).prependOutput out).tapes outer with
    inputPos := 1 } = _
  rw [h, MultiTapeTM.inCfg_wordsCfg]
  simp only [virtualBank, tapeOfList_nil]

private theorem embedded_twoCallsStart {k : ℕ} {Q : Type} (M : MultiTapePTM k Bool Q)
    (r : ℕ) (a : PackedCalls) :
    ((twoCallsStart M a.1 a.2.1 (encPackedCalls a) 1 [a.2.2]).embed (Fin.castAddEmb (1 + r))
      (markedTapes k r a) (fun _ => 0)).tapes =
      (⟨some (.inl M.initial), 1, markedTapes k r a, fun _ => 0, [a.2.2]⟩ :
        Cfg (banks k + (1 + r)) Bool (Q ⊕ Q) (encPackedCalls a)) := by
  have h₁ := initial_virtual_tapes M a.1 (encPackedCalls a) [a.2.2]
  have h₂ := initial_virtual_tapes M a.2.1 (encPackedCalls a) []
  change (InputFromTape.config true (M.initialConfig a.2.1) (encPackedCalls a) 1).tapes = _ at h₂
  have hl := virtualBank_layout k r a
  simp only [twoCallsStart, left, Config.embed, embed_castAdd, h₁, h₂, Cfg.mapState,
    Fin.append_right, Option.elim_some]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using congrFun hl i
    | right i => simp only [Fin.append_right]
  · funext i
    cases i using Fin.addCases with
    | left i =>
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    | right i => simp only [Fin.append_right]

/-- The two experiment calls run on disjoint work tapes. Preparing the input buffers is linear
in the encoded arguments with a coefficient independent of the test machine. -/
theorem exists_two_exact_calls :
    ∃ c : ℕ, ∀ {α : Type} {enc : α ↪ List Bool} {t : α → ℕ} {test : α → ProbComp Bool},
      ComputesInTimeOn enc encBool t test →
      ComputesInTimeOn (encProd enc (encProd enc encBool)) encBits
        (fun a : α × α × Bool => c * ((encProd enc (encProd enc encBool) a).length + 1) + 2 +
          (t a.1 + t a.2.1))
        (fun a => do
          let answer ← test a.1
          let guess ← test a.2.1
          pure [a.2.2, answer, guess]) := by
  obtain ⟨r, c, S, _, load, hload⟩ := ComputableInO.exists_loadWorkWords
    (fun i => ComputableInO.of_linear (packedWord_linear i))
  refine ⟨c, ?_⟩
  intro α enc t test htest
  obtain ⟨k, Q, _, M, hM⟩ := htest
  let prep := (load.extendTapes (loadPort k r)).seq (markAndEmit k r)
  let e : Fin (banks k) ↪ Fin (banks k + (1 + r)) := Fin.castAddEmb (1 + r)
  let source := (twoCalls M).extendTapes e
  let machine := (MultiTapePTM.ofDeterministic prep).seq source
  refine ⟨banks k + (1 + r), _, inferInstance, machine, fun a => ?_⟩
  let p : PackedCalls := (enc a.1, enc a.2.1, a.2.2)
  let outer := encPackedCalls p
  let preTime := c * (outer.length + 1) + 2
  let callTime := t a.1 + t a.2.1
  let ready : Config (banks k + (1 + r)) Bool (S ⊕ Bool) Empty outer :=
    ⟨⟨none, 1, markedTapes k r p, fun _ => 0, [p.2.2]⟩, Empty.elim⟩
  let call := twoCallsStart M p.1 p.2.1 outer 1 [p.2.2]
  let localLaw := ((twoCalls M).runClosedConfigFrom callTime call).eval
  have hready : ((MultiTapePTM.ofDeterministic prep).runClosedConfigFrom preTime
      ((MultiTapePTM.ofDeterministic prep).initialConfig outer)).eval = PMF.pure ready := by
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic]
    apply congrArg PMF.pure
    apply Config.ext
    · change prep.runFrom (prep.initCfg outer) preTime = _
      exact run_prepare load k p (hload p)
    · funext x
      exact x.elim
  have hstart : start source ready = call.embed e (markedTapes k r p) (fun _ => 0) := by
    apply Config.ext
    · exact (embedded_twoCallsStart M r p).symm
    · funext x
      exact x.elim
  have hc := twoCalls_halted_and_law M p.1 p.2.1 outer 1 [p.2.2] (t a.1) (t a.2.1)
    (hM a.1).2 (hM a.2.1).2
  change (∀ f ∈ localLaw.support, f.tapes.state = none) ∧ _ at hc
  have hsource : (source.runClosedConfigFrom callTime (start source ready)).eval =
      localLaw.map (fun f => f.embed e (markedTapes k r p) (fun _ => 0)) := by
    rw [hstart]
    simp only [source, localLaw, MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed,
      ProbComp.eval_map]
  have hsourceHalt : ∀ f ∈ (source.runClosedConfigFrom callTime (start source ready)).eval.support,
      f.tapes.state = none := by
    rw [hsource, PMF.support_map, Set.forall_mem_image]
    exact hc.1
  have hseq : (machine.runClosedConfigFrom (preTime + callTime) (machine.initialConfig outer)).eval =
      localLaw.map (fun f => right (f.embed e (markedTapes k r p) (fun _ => 0))) := by
    change (((MultiTapePTM.ofDeterministic prep).seq source).runClosedConfigFrom
      (preTime + callTime) (left source ((MultiTapePTM.ofDeterministic prep).initialConfig outer))).eval = _
    rw [MultiTapePTM.eval_runClosedConfigFrom_seq _ _ _ _ _ (by simp only [hready, PMF.support_pure,
      Set.forall_mem_singleton, ready]) (by simpa only [hready, PMF.support_pure,
        Set.forall_mem_singleton] using hsourceHalt), Probability.PMF.monad_bind_eq_bind,
      hready, PMF.pure_bind, hsource, PMF.map_comp]
    rfl
  constructor
  · change PMF.map _ _ = (machine.runClosed (preTime + callTime) outer).eval
    rw [MultiTapePTM.runClosed_eq_map, ProbComp.eval_map, hseq, PMF.map_comp]
    change _ = localLaw.map (fun f => f.tapes.output)
    rw [hc.2, ← (hM a.1).1, ← (hM a.2.1).1]
    rw [show (⇑encBits : List Bool → List Bool) = id from rfl, PMF.map_id, PMF.bind_map]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    apply Probability.PMF.bind_congr_on_support
    intro answer _
    rw [Function.comp_apply, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  · intro f hf
    change Config (banks k + (1 + r)) Bool ((S ⊕ Bool) ⊕ Q ⊕ Q) Empty outer at f
    change f ∈ (machine.runClosedConfigFrom (preTime + callTime) (machine.initialConfig outer)).eval.support at hf
    rw [hseq, PMF.mem_support_map_iff] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    change f.tapes.state.map Sum.inr = none
    rw [hc.1 f hf]
    rfl

private def comparePacked (word : List Bool) : Bool :=
  if word.getD 2 false = word.getD 0 false then word.getD 1 false else !(word.getD 1 false)

private theorem comparePacked_ppt : IsPPTOn encBits encBool (fun word => pure (comparePacked word)) := by
  unfold comparePacked
  realize_ppt

/-- The squared experiment evaluates both tests and the final bit comparison. Its overhead is
linear in the two encoded arguments, with an absolute coefficient. -/
theorem exists_exact_quadratic_call :
    ∃ c : ℕ, ∀ {α : Type} {enc : α ↪ List Bool} {t : α → ℕ} {test : α → ProbComp Bool},
      ComputesInTimeOn enc encBool t test →
      ComputesInTimeOn (encProd enc (encProd enc encBool)) encBool
        (fun a : α × α × Bool => t a.1 + t a.2.1 +
          c * ((encProd enc (encProd enc encBool) a).length + 1))
        (fun a => do
          let answer ← test a.1
          let guess ← test a.2.1
          pure (if guess = a.2.2 then answer else !answer)) := by
  obtain ⟨c, hcalls⟩ := exists_two_exact_calls
  obtain ⟨tCompare, hpoly, hCompare⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    comparePacked_ppt
  obtain ⟨cCompare, dCompare, htime⟩ := hpoly.exists_le
  refine ⟨c + (2 + 3 + 4 + cCompare * 4 ^ dCompare), ?_⟩
  intro α enc t test htest
  let packed (a : α × α × Bool) := do
    let answer ← test a.1
    let guess ← test a.2.1
    pure [a.2.2, answer, guess]
  have hwidth (a : α × α × Bool) {word} (hword : word ∈ (packed a).eval.support) : word.length = 3 := by
    simp only [packed, ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hword
    obtain ⟨_, _, _, _, rfl⟩ := hword
    rfl
  have hc := bind_with_output_bound (hcalls htest) hCompare
    (width := fun _ => 3) (t₂' := fun _ => cCompare * 4 ^ dCompare)
    (fun a w hw => (hwidth a hw).le) (fun a w hw => by
      have h := htime w
      simpa only [encBits_apply, hwidth a hw] using h)
  refine (hc.mono ?_).congr ?_
  · intro a
    let L := (encProd enc (encProd enc encBool) a).length + 1
    have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
    have hmul := Nat.mul_le_mul_left (2 + 3 + 4 + cCompare * 4 ^ dCompare) hL
    rw [Nat.mul_one] at hmul
    change c * L + 2 + (t a.1 + t a.2.1) + (3 + 4 + cCompare * 4 ^ dCompare) ≤
      t a.1 + t a.2.1 + (c + (2 + 3 + 4 + cCompare * 4 ^ dCompare)) * L
    rw [Nat.add_mul]
    omega
  · intro a
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rfl

end LevelledHE.Lib.MajorityAlt

end
