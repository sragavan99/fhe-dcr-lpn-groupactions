/-
The prefix machine and its verification adapt the single-frame reader in cslib-frontier's
SublinearPrefix.lean (Copyright 2026 Edward Lockhart, Apache License 2.0).
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Tactic.Ring

/-! Keep two framed input fields and a bounded prefix of the raw final field. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Turing Turing.MultiTapeTM

private theorem symbol_of_drop {k : ℕ} {State : Type} {w rest : List Bool} {a : Bool} {i : ℕ}
    (hd : w.drop i = a :: rest) (c : Cfg k Bool State w) (hc : c.inputPos.val = i + 1) :
    c.inputSymbol = some a ∧ w.drop (i + 1) = rest := by
  have hi : i < w.length := by by_contra h; simp [List.drop_of_length_le (not_lt.mp h)] at hd
  obtain ⟨ha, hr⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hi).symm.trans hd)
  exact ⟨by rw [inputSymbolInner i (by omega) hi, ha], hr⟩

private inductive DecPrefixState
  | marker (last : Bool)
  | bit (last : Bool)
  | copy
  deriving DecidableEq, Fintype

private noncomputable def copyDecPrefixTM : MultiTapeTM 1 Bool DecPrefixState :=
  MultiTapeTM.ofTr (.marker false) fun q inp work =>
    match q with
    | .marker last =>
      match inp with
      | some true =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := some true, state := some (.bit last) }
      | some false =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := some false, state := some (if last then .copy else .marker true) }
      | none =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }
    | .bit last =>
      match inp with
      | some b =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := some b, state := some (.marker last) }
      | none =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }
    | .copy =>
      match work 0, inp with
      | some true, some b =>
          { inputTape := 1, workTapes := fun _ => (none, 1),
            output := some b, state := some .copy }
      | _, _ =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }

private def copyCfg (input : List Bool) (st : Option DecPrefixState)
    (pos : Fin (input.length + 2)) (w : List Bool) (wp : ℤ) (o : List Bool) :
    Cfg 1 Bool DecPrefixState input :=
  ⟨st, pos, fun _ => tapeOfList w, fun _ => wp, o⟩

private theorem runFrom_copyDecPrefixFrame (u rest w capacity : List Bool) (i : ℕ) (last : Bool)
    (hw : w.drop i = delimit u ++ rest) (hi : i + 2 * u.length + 2 < w.length + 2)
    (o : List Bool) :
    copyDecPrefixTM.runFrom
      (copyCfg w (some (.marker last)) ⟨i + 1, by omega⟩ capacity 0 o) (2 * u.length + 1) =
      copyCfg w (some (if last then .copy else .marker true))
        ⟨i + 2 * u.length + 2, hi⟩ capacity 0 (o ++ delimit u) := by
  induction u generalizing i o with
  | nil =>
    have h := (symbol_of_drop hw (copyCfg w (some (.marker last)) ⟨i + 1, by omega⟩ capacity 0 o)
      rfl).1
    have hs : copyDecPrefixTM.step (copyCfg w (some (.marker last)) ⟨i + 1, by omega⟩ capacity 0 o) =
        copyCfg w (some (if last then .copy else .marker true))
          ⟨i + 2, by simpa using hi⟩ capacity 0 (o ++ [false]) := by
      rw [step_of_state rfl, h]
      tm_step [copyCfg, copyDecPrefixTM]
    simpa only [List.length_nil, Nat.mul_zero, zero_add, add_zero, delimit_nil, runFrom_one] using hs
  | cons b u ih =>
    simp only [List.length_cons] at hi
    rw [delimit_cons] at hw
    have h₀ := symbol_of_drop hw
      (copyCfg w (some (.marker last)) ⟨i + 1, by omega⟩ capacity 0 o) rfl
    have h₁ := symbol_of_drop h₀.2
      (copyCfg w (some (.bit last)) ⟨i + 2, by omega⟩ capacity 0 (o ++ [true])) rfl
    have hs₀ : copyDecPrefixTM.step (copyCfg w (some (.marker last)) ⟨i + 1, by omega⟩ capacity 0 o) =
        copyCfg w (some (.bit last)) ⟨i + 2, by omega⟩ capacity 0 (o ++ [true]) := by
      rw [step_of_state rfl, h₀.1]
      tm_step [copyCfg, copyDecPrefixTM]
    have hs₁ : copyDecPrefixTM.step
        (copyCfg w (some (.bit last)) ⟨i + 2, by omega⟩ capacity 0 (o ++ [true])) =
        copyCfg w (some (.marker last)) ⟨i + 2 + 1, by omega⟩ capacity 0 (o ++ [true] ++ [b]) := by
      rw [step_of_state rfl, h₁.1]
      tm_step [copyCfg, copyDecPrefixTM]
    conv_lhs => rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
      simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hs₀, runFrom_add, runFrom_one, hs₁,
      ih (i + 2) h₁.2 (by omega)]
    simp only [List.append_assoc, List.singleton_append, delimit_cons]
    congr 1
    ext
    simp only [List.length_cons]
    omega

private theorem runFrom_copyDecPrefix_raw (w : List Bool) (L : ℕ) :
    ∀ (rem : ℕ) (p j : ℕ) (hp : p ≤ w.length), j + rem = L → ∀ (o : List Bool),
      ∃ t ≤ rem + 1, ∃ pos wp,
        copyDecPrefixTM.runFrom
          (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) t =
          copyCfg w none pos (List.replicate L true) wp (o ++ (w.drop p).take rem) := by
  intro rem
  induction rem with
  | zero =>
    intro p j hp hj o
    have hjL : j = L := by omega
    rw [hjL]
    have hw : tapeOfList (List.replicate L true) (L : ℤ) = none := by
      simp [tapeOfList]
    have hstep : copyDecPrefixTM.step
        (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) o) =
        copyCfg w none ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) o := by
      rw [step_of_state rfl]
      have hws : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (L : ℤ) o).workTapeSymbols 0 = none := by
        simp [Cfg.workTapeSymbols, copyCfg, hw]
      cases hinp : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (L : ℤ) o).inputSymbol <;>
        tm_step [copyCfg, copyDecPrefixTM, hws, hinp]
    exact ⟨1, le_rfl, ⟨p + 1, by omega⟩, (L : ℤ), by simp [runFrom_one, hstep]⟩
  | succ rem ih =>
    intro p j hp hj o
    have hj_lt : j < L := by omega
    have hw : tapeOfList (List.replicate L true) (j : ℤ) = some true := by
      simp [tapeOfList, hj_lt]
    by_cases hpend : p < w.length
    · have hsym : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (j : ℤ) o).inputSymbol = some w[p] :=
        inputSymbolInner p (by simp [copyCfg]; omega) hpend
      have hstep : copyDecPrefixTM.step
          (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) =
          copyCfg w (some .copy) ⟨p + 2, by omega⟩ (List.replicate L true) ((j + 1 : ℕ) : ℤ)
            (o ++ [w[p]]) := by
        rw [Nat.cast_add, Nat.cast_one, step_of_state rfl, hsym]
        tm_step [copyCfg, copyDecPrefixTM, hw]
      obtain ⟨t, ht, pos, wp, hrec⟩ := ih (p + 1) (j + 1) (by omega) (by omega) (o ++ [w[p]])
      refine ⟨1 + t, by omega, pos, wp, ?_⟩
      rw [runFrom_add, runFrom_one, hstep, hrec, List.drop_eq_getElem_cons hpend,
        List.take_succ_cons, List.append_assoc, List.singleton_append]
    · have hpeq : p = w.length := by omega
      subst hpeq
      have hsym : (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true)
          (j : ℤ) o).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (.inr rfl)
      have hstep : copyDecPrefixTM.step
          (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) =
          copyCfg w none ⟨w.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) o := by
        rw [step_of_state rfl, hsym]
        have hws : (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true)
            (j : ℤ) o).workTapeSymbols 0 = some true := by
          simpa [Cfg.workTapeSymbols, copyCfg] using hw
        tm_step [copyCfg, copyDecPrefixTM, hws]
      exact ⟨1, by omega, ⟨w.length + 1, by omega⟩, (j : ℤ), by
        simp [runFrom_one, hstep]⟩

private theorem exists_runPath_copyDecPrefix (u v c : List Bool) (limit : ℕ) :
    let input := delimit u ++ (delimit v ++ c)
    ∃ p : copyDecPrefixTM.RunPath input,
      p.head = wordsCfg input (some copyDecPrefixTM.q₀) (fun _ => List.replicate limit true) [] ∧
      p.last.Halted ∧ p.last.output = delimit u ++ (delimit v ++ c.take limit) ∧
      p.time ≤ 2 * u.length + 2 * v.length + limit + 3 ∧
      p.space ≤ 2 * u.length + 2 * v.length + limit + 4 := by
  let input := delimit u ++ (delimit v ++ c)
  let a := (delimit u).length
  let b := (delimit v).length
  let capacity := List.replicate limit true
  have ha : a = 2 * u.length + 1 := length_delimit u
  have hb : b = 2 * v.length + 1 := length_delimit v
  have hlen : input.length = a + b + c.length := by simp [input, a, b, Nat.add_assoc]
  have hdrop₁ : input.drop a = delimit v ++ c := by
    simp only [input, a, List.drop_left]
  have hdrop₂ : input.drop (a + b) = c := by
    rw [← List.drop_drop, hdrop₁]
    exact List.drop_left
  have h₁ := runFrom_copyDecPrefixFrame u (delimit v ++ c) input capacity 0 false
    (by simp only [input, List.drop_zero]) (by omega) []
  have h₂ := runFrom_copyDecPrefixFrame v c input capacity a true hdrop₁ (by omega) (delimit u)
  obtain ⟨time, htime, pos, wp, h₃⟩ :=
    runFrom_copyDecPrefix_raw input limit limit (a + b) 0 (by omega) (by omega) (delimit u ++ delimit v)
  have heq : copyDecPrefixTM.runFrom
      (wordsCfg input (some copyDecPrefixTM.q₀) (fun _ => capacity) []) (a + (b + time)) =
      copyCfg input none pos capacity wp (delimit u ++ (delimit v ++ c.take limit)) := by
    have hhead : wordsCfg input (some copyDecPrefixTM.q₀) (fun _ => capacity) [] =
        copyCfg input (some (.marker false)) ⟨0 + 1, by simp⟩ capacity 0 [] := by
      tm_step [copyCfg, copyDecPrefixTM]
    have hpos₁ : 0 + 2 * u.length + 2 = a + 1 := by omega
    have hpos₂ : a + 2 * v.length + 2 = a + b + 1 := by omega
    simp only [← ha, hpos₁, Bool.false_eq_true, ite_false, List.nil_append] at h₁
    simp only [← hb, hpos₂, ite_true] at h₂
    rw [hhead, runFrom_add, h₁, runFrom_add, h₂]
    simpa only [hdrop₂, Nat.cast_zero, capacity, List.append_assoc] using h₃
  let p := MultiTapeNTM.RunPath.ofDeterministic copyDecPrefixTM
    (wordsCfg input (some copyDecPrefixTM.q₀) (fun _ => capacity) []) (a + (b + time))
  refine ⟨p, rfl, ?_, ?_, ?_, ?_⟩
  · change (copyDecPrefixTM.runFrom _ (a + (b + time))).Halted
    rw [heq]
    rfl
  · change (copyDecPrefixTM.runFrom _ (a + (b + time))).output = _
    rw [heq]
    rfl
  · change a + (b + time) ≤ _
    omega
  · have hs := p.space_le_mul_time_add_one
    change p.space ≤ _
    have hp : p.time = a + (b + time) := rfl
    omega

/-- Keep both framed fields and at most `limit a` bits of the final raw word. The count is
computed using the first field alone. Neither resource bound depends on the raw word's length. -/
theorem takeAfterTwoFrames {α β : Type} {encA : α ↪ List Bool} (encB : β ↪ List Bool)
    {limit T S : α → ℕ} (hlimit : ComputableInO limit encA encUnary T S) :
    ComputableInO (fun a : α × β × List Bool => (a.1, a.2.1, a.2.2.take (limit a.1)))
      (encProd encA (encProd encB encBits)) (encProd encA (encProd encB encBits))
      (fun a => (encA a.1).length + (encB a.2.1).length + T a.1)
      (fun a => (encA a.1).length + (encB a.2.1).length + S a.1) := by
  have hcompute := hlimit.comp (ComputableInO.fstAfterFrame encA (encProd encB encBits))
  obtain ⟨d, ⟨k, Q, hfin, tmL, htmL⟩, hlen⟩ := Internal.NormalForm.inO hcompute
  let tm := tmL.outputToWord.seq (copyDecPrefixTM.extendTapes (tapeEmb (Fin.last k)))
  let C : ℕ := 6 * d + 2 * k + 20
  have hC (n : ℕ) : C * n = 6 * (d * n) + 2 * k * n + 20 * n := by
    dsimp only [C]
    ring
  refine ⟨C, ⟨k + 1, _, inferInstance, tm, fun ⟨a, b, c⟩ => ?_⟩, fun ⟨a, b, c⟩ => ?_⟩
  · simp only [encProd_apply, encBits_apply]
    let u := encA a
    let v := encB b
    let input := delimit u ++ (delimit v ++ c)
    have hphase₁ := (htmL (a, b, c)).outputToWord
    obtain ⟨ws₁, em₁, ⟨hws₁, hem₁⟩, p₀, hp₀_head, hp₀_last, hp₀_time, hp₀_space⟩ :=
      hphase₁ input (fun _ => []) [] ⟨rfl, rfl⟩
    subst hws₁
    subst hem₁
    obtain ⟨p₁, hp₁_head, hp₁_halt, hp₁_out, hp₁_time, hp₁_space⟩ :=
      exists_runPath_copyDecPrefix u v c (limit a)
    let p₁_ext := p₁.map (embedHom copyDecPrefixTM (tapeEmb (Fin.last k))
      (fun _ => tapeOfList []) (fun _ => 0))
    have hp₁_ext_head : p₁_ext.head =
        p₀.last.withState (some (copyDecPrefixTM.extendTapes (tapeEmb (Fin.last k))).q₀) := by
      simp only [p₁_ext, RelSeries.head_map, hp₁_head, embedHom_apply, extendTapes_q₀, hp₀_last,
        List.append_nil]
      refine (embed_wordsCfg (tapeEmb (Fin.last k))
        (ws' := Function.update (fun _ => []) (Fin.last k) (List.replicate (limit a) true))
        (fun j => by simp [Fin.eq_zero j])
        (fun l hl => ?_)).trans rfl
      have hne : l ≠ Fin.last k := fun h => hl ⟨0, by simp [h]⟩
      simp [hne]
    have hp₀_halt : p₀.last.Halted := by
      rw [hp₀_last]
      rfl
    obtain ⟨q, hq_head, hq_last, hq_time, hq_space, -⟩ :=
      exists_runPath_seq (p₀ := p₀) (p₁ := p₁_ext) hp₀_halt hp₁_ext_head
    have hq_init : q.head = tm.initCfg input := by
      rw [hq_head, hp₀_head]
      simp only [Cfg.mapState, handOver, wordsCfg, MultiTapeNTM.initCfg, tapeOfList_nil,
        tm, MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.outputToWord]
      rfl
    have hq_halt : q.last.Halted := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState, Cfg.Halted] using hp₁_halt
    have hq_out : q.last.output = delimit u ++ (delimit v ++ c.take (limit a)) := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState] using hp₁_out
    have hlen_u : (encUnary (limit a)).length = limit a := by simp
    have hT_le : q.time ≤ C * (u.length + v.length + T a + 1) := by
      change q.length ≤ _
      change p₀.length ≤ d * (u.length + T a + 1) + (encUnary (limit a)).length + 2 at hp₀_time
      change p₁.length ≤ 2 * u.length + 2 * v.length + limit a + 3 at hp₁_time
      have hp₁_t : p₁_ext.length = p₁.length := rfl
      rw [hlen_u] at hp₀_time
      have hlimit_le := (htmL (a, b, c)).length_output_le
      change (encUnary (limit a)).length ≤ d * (u.length + T a + 1) at hlimit_le
      rw [hlen_u] at hlimit_le
      have hmono := Nat.mul_le_mul_left d
        (show u.length + T a + 1 ≤ u.length + v.length + T a + 1 by omega)
      have hCeq := hC (u.length + v.length + T a + 1)
      omega
    have hS_le : q.space ≤ C * (u.length + v.length + S a + 1) := by
      have hp₁_s : p₁_ext.space ≤ p₁.space + ((k + 1) - 1) := space_map_embedHom_le ..
      change p₀.space ≤ d * (u.length + S a + 1) + 2 * (encUnary (limit a)).length + k + 4
        at hp₀_space
      rw [hlen_u] at hp₀_space
      have hlimit_le := hlen (a, b, c)
      change (encUnary (limit a)).length ≤ d * (u.length + S a + 1) at hlimit_le
      rw [hlen_u] at hlimit_le
      have hmono := Nat.mul_le_mul_left d
        (show u.length + S a + 1 ≤ u.length + v.length + S a + 1 by omega)
      have hmulk : 2 * k ≤ 2 * k * (u.length + v.length + S a + 1) :=
        Nat.le_mul_of_pos_right (2 * k) (by omega)
      have hCeq := hC (u.length + v.length + S a + 1)
      omega
    have hq_run : tm.runFrom (tm.initCfg input) q.time = q.last := by
      rw [← hq_init]
      exact (runPath_last_eq_runFrom q).symm
    refine ⟨⟨q.time, by rw [hq_run]; exact hq_halt, by rw [hq_run]; exact hq_out⟩, ?_, ?_⟩
    · refine runsInTime_iff_halted.mpr ?_
      have hrunT : tm.runFrom (tm.initCfg input)
          (C * (u.length + v.length + T a + 1)) = q.last := by
        rw [← hq_init]
        exact runFrom_eq_of_runPath hq_halt hT_le
      rw [hrunT]
      exact hq_halt
    · exact runsInSpace_of_runPath hq_init hq_halt hS_le
  · let u := encA a
    let v := encB b
    have hlimit_le := hlen (a, b, c)
    rw [encUnary_apply, List.length_replicate] at hlimit_le
    change limit a ≤ d * (u.length + S a + 1) at hlimit_le
    have hmono := Nat.mul_le_mul_left d
      (show u.length + S a + 1 ≤ u.length + v.length + S a + 1 by omega)
    have hCeq := hC (u.length + v.length + S a + 1)
    have htake := List.length_take_le (limit a) c
    simp only [encProd_apply, encBits_apply, List.length_append, length_delimit]
    change 2 * u.length + 1 + (2 * v.length + 1 + (c.take (limit a)).length) ≤
      C * (u.length + v.length + S a + 1)
    omega

end LevelledHE.Lib.EfficiencyAlt

end
