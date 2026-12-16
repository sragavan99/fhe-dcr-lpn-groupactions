module

public import LevelledHE.Lib.GReadAlt.DrawTrace
public import LevelledHE.Lib.GReadAlt.CollectTrace
public import LevelledHE.Lib.GSetupAlt.GridMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 G Lib.GSetupAlt

/-- The number of proposal wires used by one table. -/
def tableCoinCount (b prime : ℕ) : ℕ := prime * laneDrawQubits b prime

theorem tableCoinCount_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ => tableCoinCount x.1 x.2)
      (encProd encUnary encUnary) encUnary := by
  have hb := fst encUnary encUnary
  have hp := snd encUnary encUnary
  refine (unary_mul' hp (unary_mul' (unary_mul' hb hb) ((unary_clog_const 2).comp hp))).of_enc_eq ?_
  intro x
  simp only [tableCoinCount, laneDrawQubits, pow_two, Function.comp_apply]

theorem laneTablesQubits_unary :
    ComputableInPolyTime (fun x : ℕ × List ℕ => laneTablesQubits x.1 x.2)
      (encProd encUnary (encList encUnary)) encUnary := by
  have h := unary_sum.comp (mapWith tableCoinCount_unary (fst encUnary (encList encUnary))
    (snd encUnary (encList encUnary)))
  refine h.of_enc_eq fun x => congrArg encUnary ?_
  change laneTablesQubits x.1 x.2 = (x.2.map (tableCoinCount x.1)).sum
  induction x.2 with
  | nil => rfl
  | cons p rest ih => simp only [laneTablesQubits, List.map_cons, List.sum_cons, tableCoinCount, ih]

/-- One row's block starts after the earlier rows' capped proposals. -/
def rowTraceArgs (a : DrawTraceArgs) (row : ℕ) : DrawTraceArgs :=
  (a.1 + row * laneDrawQubits a.2.1 a.2.2, a.2)

def laneTableTrace (a : DrawTraceArgs) : CommandTrace (Option (List ℕ)) :=
  collectTrace (List.range a.2.2) (fun row => laneDrawTrace (rowTraceArgs a row))

abbrev encTableTraceResult := encSilentOption (encList encNat)

private def rowEventBudget (a : DrawTraceArgs) : ℕ :=
  2 * laneDrawQubits a.2.1 a.2.2 * (4 * (encNat (a.1 + tableCoinCount a.2.1 a.2.2)).length + 25)

private theorem rowEventBudget_polyBounded :
    PolyBounded (fun a => (encDrawTraceArgs a).length) rowEventBudget := by
  let dims := encProd encUnary encUnary
  have hd := snd encNat dims
  have hb := (fst encUnary encUnary).comp hd
  have hp := (snd encUnary encUnary).comp hd
  have hsize : ComputableInPolyTime (fun a : DrawTraceArgs => laneDrawQubits a.2.1 a.2.2)
      encDrawTraceArgs encUnary := by
    refine (unary_mul' (unary_mul' hb hb) ((unary_clog_const 2).comp hp)).of_enc_eq ?_
    intro a
    simp only [laneDrawQubits, pow_two, Function.comp_apply]
  have hs := hsize.polyBounded_length
  have haddr := (binary_add' (fst encNat dims)
    (unary_to_binary.comp (tableCoinCount_unary.comp hd))).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hs
  exact ((PolyBounded.const 2).mul hs).mul (((PolyBounded.const 4).mul haddr).add (PolyBounded.const 25))

private theorem rowTraceArgs_polyTime :
    ComputableInPolyTime (fun x : DrawTraceArgs × ℕ => rowTraceArgs x.1 x.2)
      (encProd encDrawTraceArgs encUnary) encDrawTraceArgs := by
  let dims := encProd encUnary encUnary
  have ha := fst encDrawTraceArgs encUnary
  have hd := (snd encNat dims).comp ha
  have hb := (fst encUnary encUnary).comp hd
  have hp := (snd encUnary encUnary).comp hd
  have hi := snd encDrawTraceArgs encUnary
  have hs := unary_mul' (unary_mul' hb hb) ((unary_clog_const 2).comp hp)
  refine ((binary_add' ((fst encNat dims).comp ha) (unary_to_binary.comp (unary_mul' hi hs))).prod
    hd).of_enc_eq ?_
  intro x
  simp only [rowTraceArgs, laneDrawQubits, pow_two, Function.comp_apply]
  rfl

private theorem rowTrace_bounds (a : DrawTraceArgs) (row : ℕ) (hr : row < a.2.2) (history : List Bool) :
    let t := laneDrawTrace (rowTraceArgs a row) history
    (encCommandEvents t.1).length ≤ rowEventBudget a ∧
    (∀ n, t.2.1 = some n → (encNat n).length ≤ a.2.2) ∧ t.2.2.length ≤ history.length := by
  have h := laneDrawTrace_bounds (rowTraceArgs a row) history
  have hadd : (rowTraceArgs a row).1 + laneDrawQubits a.2.1 a.2.2 ≤ a.1 + tableCoinCount a.2.1 a.2.2 := by
    change a.1 + row * laneDrawQubits a.2.1 a.2.2 + laneDrawQubits a.2.1 a.2.2 ≤
      a.1 + a.2.2 * laneDrawQubits a.2.1 a.2.2
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
  have hlen := length_encNat_mono hadd
  refine ⟨h.1.trans ?_, fun n hn => (length_encNat_le_self n).trans (h.2.1 n hn).le, h.2.2⟩
  unfold rowEventBudget
  exact Nat.mul_le_mul_left _ (by dsimp only [rowTraceArgs] at *; omega)

theorem laneTableTrace_polyTime : TracePolyTime laneTableTrace encDrawTraceArgs encTableTraceResult := by
  let dims := encProd encUnary encUnary
  have hp := (snd encUnary encUnary).comp (snd encNat dims)
  have hsize := hp.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hsize
  have hg := rowEventBudget_polyBounded.add hsize
  exact collectTrace_polyTime id' (range.comp hp)
    (laneDrawTrace_polyTime.comp rowTraceArgs_polyTime) hg fun a row history hrow => by
      have h := rowTrace_bounds a row (List.mem_range.mp hrow) history
      exact ⟨h.1.trans (Nat.le_add_right _ _), fun n hn => (h.2.1 n hn).trans (Nat.le_add_left _ _), h.2.2⟩

theorem laneTableTrace_bounds (a : DrawTraceArgs) (history : List Bool) :
    let t := laneTableTrace a history
    (encCommandEvents t.1).length ≤ 2 * tableCoinCount a.2.1 a.2.2 *
      (4 * (encNat (a.1 + tableCoinCount a.2.1 a.2.2)).length + 25) ∧
    (∀ row, t.2.1 = some row → (encList encNat row).length ≤ a.2.2 * (2 * a.2.2 + 1)) ∧
    t.2.2.length ≤ history.length := by
  have ht := collectTrace_bounds (List.range a.2.2) (fun row => laneDrawTrace (rowTraceArgs a row))
    encNat (rowEventBudget a) a.2.2
    (fun row hrow history => rowTrace_bounds a row (List.mem_range.mp hrow) history) history
  refine ⟨ht.1.trans_eq ?_, ?_, ht.2.2⟩
  · simp only [List.length_range, rowEventBudget, tableCoinCount]
    ring
  · simpa only [laneTableTrace, List.length_range] using ht.2.1

private theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem branch_laneTableProgram (b width prime base : ℕ) :
    ProgramTrace.branch (fun i => base + i.val) (laneTableProgram b width prime) =
      laneTableTrace (base, b, prime) := by
  unfold laneTableTrace laneTableProgram collectTrace
  rw [← finRange_map_val, List.foldr_map]
  let rows := List.finRange prime
  change ProgramTrace.branch (fun i => base + i.val) (rows.foldr _ _) = rows.foldr _ _
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldr_cons, List.foldr_cons, ProgramTrace.branch_bind', ProgramTrace.branch_rewire]
    have hr : (fun i : Fin (laneDrawQubits b prime) => base + (blockWires row i).val) =
        fun i : Fin (laneDrawQubits b prime) => (rowTraceArgs (base, b, prime) row.val).1 + i.val := by
      funext i
      change base + (i.val + laneDrawQubits b prime * row.val) =
        base + row.val * laneDrawQubits b prime + i.val
      ring
    change (ProgramTrace.branch (fun i => base + (blockWires row i).val)
      (laneDrawProgram b width prime) >>= _) = _
    rw [hr, branch_laneDrawProgram]
    congr 1
    funext draw
    cases draw with
    | none => rfl
    | some value =>
      rw [ProgramTrace.branch_map, ih]

end LevelledHE.Lib.GReadAlt

end
