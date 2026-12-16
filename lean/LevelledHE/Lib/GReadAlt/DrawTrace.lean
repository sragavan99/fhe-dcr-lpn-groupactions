module

public import LevelledHE.Lib.GReadAlt.CoinTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 G Lib.GSetupAlt

/-- A first-grid prime and the start of a table entry's block of proposal wires. -/
abbrev DrawTraceArgs := ℕ × ℕ × ℕ

/-- The wire base is binary. The actor width and prime are unary. -/
abbrev encDrawTraceArgs : DrawTraceArgs ↪ List Bool := encProd encNat (encProd encUnary encUnary)

abbrev encDrawResult : Option ℕ ↪ List Bool := encSilentOption encNat
private abbrev encDrawStep := encProd (encProd encDrawTraceArgs encDrawResult) encUnary
private abbrev encAttempt := encProd encDrawTraceArgs encUnary

def attemptBase (a : DrawTraceArgs) (slot : ℕ) : ℕ :=
  a.1 + slot * Nat.clog 2 a.2.2

def drawAttemptTrace (a : DrawTraceArgs) (slot : ℕ) : CommandTrace (Option ℕ) := do
  let draw ← fairNatTrace (attemptBase a slot) (Nat.clog 2 a.2.2)
  pure (if draw < a.2.2 then some draw else none)

private theorem drawAttemptTrace_polyTime :
    TracePolyTime (fun x : DrawTraceArgs × ℕ => drawAttemptTrace x.1 x.2) encAttempt encDrawResult := by
  let encDims := encProd encUnary encUnary
  have ha := fst encDrawTraceArgs encUnary
  have hi := snd encDrawTraceArgs encUnary
  have hp := ((snd encUnary encUnary).comp (snd encNat encDims)).comp ha
  have hn := (unary_clog_const 2).comp hp
  have hoff := unary_mul' hi hn
  have hb := binary_add' ((fst encNat encDims).comp ha) (unary_to_binary.comp hoff)
  have hdraw := fairNatTrace_polyTime.comp (hb.prod hn)
  have hq := unary_to_binary.comp (hp.comp (fst encAttempt encNat))
  have hv := snd encAttempt encNat
  have htest := binary_lt' hv hq
  have hres := ite' htest ((optionSome encNat).comp hv) (const (encOut := encDrawResult) none)
  change TracePolyTime (fun x : DrawTraceArgs × ℕ => (fairNatTrace (attemptBase x.1 x.2)
    (Nat.clog 2 x.1.2.2)).bind (fun draw => pure (if draw < x.1.2.2 then some draw else none)))
    encAttempt encDrawResult
  have hchoose : ComputableInPolyTime (fun x : (DrawTraceArgs × ℕ) × ℕ =>
      if x.2 < x.1.1.2.2 then some x.2 else none) (encProd encAttempt encNat) encDrawResult := by
    refine hres.of_enc_eq ?_
    intro x
    simp only [Function.comp_apply, decide_eq_true_eq]
  exact hdraw.bind (TracePolyTime.pure hchoose)

def drawTraceStep (a : DrawTraceArgs) (accepted : Option ℕ) (slot : ℕ) : CommandTrace (Option ℕ) :=
  if accepted.isSome then pure accepted else drawAttemptTrace a slot

private theorem drawTraceStep_polyTime :
    TracePolyTime (fun x : (DrawTraceArgs × Option ℕ) × ℕ => drawTraceStep x.1.1 x.1.2 x.2)
      encDrawStep encDrawResult := by
  let encState := encProd encDrawTraceArgs encDrawResult
  have hh := fst encState encUnary
  have hx := (fst encDrawTraceArgs encDrawResult).comp hh
  have hv := (snd encDrawTraceArgs encDrawResult).comp hh
  unfold drawTraceStep
  apply TracePolyTime.ite
  · exact optionIsSome hv
  · exact TracePolyTime.pure hv
  · let join (x : (DrawTraceArgs × Option ℕ) × ℕ) : DrawTraceArgs × ℕ := (x.1.1, x.2)
    have hj : ComputableInPolyTime join encDrawStep encAttempt :=
      hx.prod (snd encState encUnary)
    exact TracePolyTime.comp (f := fun x : DrawTraceArgs × ℕ => drawAttemptTrace x.1 x.2)
      (g := join) drawAttemptTrace_polyTime hj

/-- Stop emitting commands as soon as a proposal is below the prime. -/
def laneDrawTrace (a : DrawTraceArgs) : CommandTrace (Option ℕ) :=
  (List.range (a.2.1 ^ 2)).foldlM (drawTraceStep a) none

private def drawGrowth (a : DrawTraceArgs) : ℕ :=
  let size := laneDrawQubits a.2.1 a.2.2
  2 * size * (4 * (encNat (a.1 + size)).length + 25) + (a.2.2 + 1)

private theorem drawGrowth_polyBounded : PolyBounded (fun a => (encDrawTraceArgs a).length) drawGrowth := by
  let dims := encProd encUnary encUnary
  have hbase := fst encNat dims
  have hwidth := (fst encUnary encUnary).comp (snd encNat dims)
  have hprime := (snd encUnary encUnary).comp (snd encNat dims)
  have hsize : ComputableInPolyTime (fun a : DrawTraceArgs => laneDrawQubits a.2.1 a.2.2)
      encDrawTraceArgs encUnary := by
    refine (unary_mul' (unary_mul' hwidth hwidth) ((unary_clog_const 2).comp hprime)).of_enc_eq ?_
    intro a
    simp only [laneDrawQubits, pow_two, Function.comp_apply]
  have hsize' := hsize.polyBounded_length
  have hprime' := hprime.polyBounded_length
  have haddr := (binary_add' hbase (unary_to_binary.comp hsize)).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hsize' hprime'
  exact (((PolyBounded.const 2).mul hsize').mul (((PolyBounded.const 4).mul haddr).add
    (PolyBounded.const 25))).add (hprime'.add (PolyBounded.const 1))

private def attemptGrowth (a : DrawTraceArgs) : ℕ :=
  2 * Nat.clog 2 a.2.2 * (4 * (encNat (a.1 + laneDrawQubits a.2.1 a.2.2)).length + 25)

private theorem drawTraceStep_bounds (a : DrawTraceArgs) (slot : ℕ) (hs : slot < a.2.1 ^ 2)
    (accepted : Option ℕ) (history : List Bool) :
    let t := drawTraceStep a accepted slot history
    (encCommandEvents t.1).length ≤ attemptGrowth a ∧
      ((∀ draw, accepted = some draw → draw < a.2.2) → ∀ draw, t.2.1 = some draw → draw < a.2.2) ∧
      (encDrawResult t.2.1).length ≤ (encDrawResult accepted).length + (a.2.2 + 1) ∧
      t.2.2.length ≤ history.length := by
  cases accepted with
  | some draw => exact ⟨Nat.zero_le _, id, Nat.le_add_right _ _, le_rfl⟩
  | none =>
    let length := Nat.clog 2 a.2.2
    let value := (fairNatTrace (attemptBase a slot) length history).2.1
    have ha : attemptBase a slot + length ≤ a.1 + laneDrawQubits a.2.1 a.2.2 := by
      change a.1 + slot * length + length ≤ a.1 + a.2.1 ^ 2 * length
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
    have hl := length_encNat_mono ha
    change (encCommandEvents (fairWordEvents (attemptBase a slot) length ++ [])).length ≤
      attemptGrowth a ∧ ((∀ d, none = some d → d < a.2.2) →
        ∀ d, (if value < a.2.2 then some value else none) = some d → d < a.2.2) ∧
      (encDrawResult (if value < a.2.2 then some value else none)).length ≤
        (encDrawResult none).length + (a.2.2 + 1) ∧ (history.drop length).length ≤ history.length
    rw [List.append_nil]
    have he : ∀ d, (if value < a.2.2 then some value else none) = some d → d < a.2.2 := by
      intro d hd
      by_cases hv : value < a.2.2
      · rw [ite_eq_left hv, Option.some.injEq] at hd
        subst d
        exact hv
      · rw [ite_eq_right hv] at hd
        cases hd
    refine ⟨(fairWordEvents_encodedLength (attemptBase a slot) length).trans ?_,
      fun _ => he, ?_, by simp only [List.length_drop, Nat.sub_le]⟩
    · exact Nat.mul_le_mul_left _ (by dsimp only [attemptGrowth, length] at *; omega)
    · exact (length_encOption_le encNat (fun d hd => (length_encNat_le_self d).trans (he d hd).le)).trans
        (Nat.le_add_left _ _)

/-- Bounds used when composing row draws into a table of residues. -/
theorem laneDrawTrace_bounds (a : DrawTraceArgs) (history : List Bool) :
    let trace := laneDrawTrace a history
    (encCommandEvents trace.1).length ≤
      2 * laneDrawQubits a.2.1 a.2.2 * (4 * (encNat (a.1 + laneDrawQubits a.2.1 a.2.2)).length + 25) ∧
    (∀ draw, trace.2.1 = some draw → draw < a.2.2) ∧ trace.2.2.length ≤ history.length := by
  have h (xs : List ℕ) (hxs : ∀ slot ∈ xs, slot < a.2.1 ^ 2) (accepted : Option ℕ)
      (ha : ∀ x, accepted = some x → x < a.2.2) (h : List Bool) :
      let trace := xs.foldlM (drawTraceStep a) accepted h
      (encCommandEvents trace.1).length ≤ xs.length * attemptGrowth a ∧
      (∀ draw, trace.2.1 = some draw → draw < a.2.2) ∧ trace.2.2.length ≤ h.length := by
    induction xs generalizing accepted h with
    | nil =>
      simp only [List.foldlM_nil, List.length_nil, Nat.zero_mul]
      exact ⟨Nat.le_refl 0, ha, le_rfl⟩
    | cons slot rest ih =>
      rw [List.foldlM_cons]
      let t := drawTraceStep a accepted slot h
      let u := (rest.foldlM (drawTraceStep a) t.2.1) t.2.2
      have ht := drawTraceStep_bounds a slot (hxs _ (List.mem_cons_self ..)) accepted h
      have hv := ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) t.2.1 (ht.2.1 ha) t.2.2
      change (encCommandEvents (t.1 ++ u.1)).length ≤ _ ∧
        (∀ draw, u.2.1 = some draw → draw < a.2.2) ∧ u.2.2.length ≤ h.length
      rw [Cslib.Encoding.encList_append, List.length_append, List.length_cons, Nat.succ_mul]
      exact ⟨(Nat.add_le_add ht.1 hv.1).trans_eq (Nat.add_comm _ _), hv.2.1, hv.2.2.trans ht.2.2.2⟩
  unfold laneDrawTrace
  have hout := h (List.range (a.2.1 ^ 2)) (fun _ hi => List.mem_range.mp hi) none
    (by intro x hx; cases hx) history
  refine ⟨hout.1.trans_eq ?_, hout.2⟩
  simp only [List.length_range, attemptGrowth, laneDrawQubits]
  ring

theorem laneDrawTrace_polyTime : TracePolyTime laneDrawTrace encDrawTraceArgs encDrawResult := by
  let dims := encProd encUnary encUnary
  have hw := (fst encUnary encUnary).comp (snd encNat dims)
  unfold laneDrawTrace
  simp only [pow_two]
  refine TracePolyTime.foldlM id' (range.comp (unary_mul' hw hw)) (const none)
    drawTraceStep_polyTime drawGrowth_polyBounded ?_
  intro a accepted slot h hs
  have hslot : slot < a.2.1 ^ 2 := by
    simpa only [List.mem_range, pow_two, Function.comp_apply] using hs
  have hn : Nat.clog 2 a.2.2 ≤ laneDrawQubits a.2.1 a.2.2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hle : attemptGrowth a ≤ drawGrowth a := by
    unfold attemptGrowth drawGrowth
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)).trans (Nat.le_add_right _ _)
  have ht := drawTraceStep_bounds a slot hslot accepted h
  exact ⟨ht.1.trans hle, ht.2.2.1.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _), ht.2.2.2⟩

private theorem foldlM_first_accepted {ι : Type} (xs : List ι) (attempt : ι → CommandTrace (Option ℕ)) :
    let step := fun r i => if r.isSome then pure r else attempt i
    xs.foldlM step none =
      xs.foldr (fun i next => do
        let r ← attempt i
        if r.isSome then pure r else next) (pure none) := by
  let step (r : Option ℕ) (i : ι) := if r.isSome then pure r else attempt i
  have halted (x : ℕ) (ys : List ι) : ys.foldlM step (some x) = pure (some x) := by
    induction ys with
    | nil => rfl
    | cons a rest ih =>
      rw [List.foldlM_cons]
      simp only [step, Option.isSome_some, ↓reduceIte, pure_bind, ih]
  change xs.foldlM step none = _
  induction xs with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldlM_cons, List.foldr_cons]
    have he : step none slot = attempt slot := rfl
    rw [he]
    congr 1
    funext r
    cases r with
    | none => exact ih
    | some x => exact halted x rest

private theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem branch_laneDrawProgram (b width prime base : ℕ) :
    ProgramTrace.branch (fun i => base + i.val) (laneDrawProgram b width prime) =
      laneDrawTrace (base, b, prime) := by
  unfold laneDrawTrace drawTraceStep
  rw [foldlM_first_accepted (attempt := drawAttemptTrace (base, b, prime)),
    ← finRange_map_val, List.foldr_map]
  unfold laneDrawProgram
  let slots := List.finRange (b ^ 2)
  change ProgramTrace.branch _ (slots.foldr _ _) = slots.foldr _ _
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldr_cons, List.foldr_cons]
    let wires : Fin (Nat.clog 2 prime) → Fin (laneDrawQubits b prime) :=
      fun i => blockWires slot i
    let choice (draw : ℕ) : Program b width (laneDrawQubits b prime) (Option ℕ) :=
      if draw < prime then pure (some draw) else rest.foldr
        (fun i later => do
          let bits ← fairWord (blockWires (size := Nat.clog 2 prime) i)
          if wordNat bits < prime then pure (some (wordNat bits)) else later) (pure none)
    change ProgramTrace.branch (fun i => base + i.val) (fairWord wires >>= fun bits => choice (wordNat bits)) = _
    have hc : (fairWord (κ := b) (width := width) wires >>= fun bits => choice (wordNat bits)) =
        ((wordNat <$> fairWord wires) >>= choice) := by
      simp only [← bind_pure_comp, bind_assoc, pure_bind]
    rw [hc, ProgramTrace.branch_bind', branch_fairNat _ wires (attemptBase (base, b, prime) slot.val)
      (fun i => by change base + (i.val + Nat.clog 2 prime * slot.val) =
        base + slot.val * Nat.clog 2 prime + i.val; ring)]
    simp only [drawAttemptTrace, bind_assoc, pure_bind]
    congr 1
    funext draw
    by_cases h : draw < prime
    · simp only [choice, ite_eq_left h, ProgramTrace.branch_pure, Option.isSome_some, ↓reduceIte]
    · simp only [choice, ite_eq_right h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      simpa only [drawAttemptTrace, bind_assoc, pure_bind] using ih

end LevelledHE.Lib.GReadAlt

end
