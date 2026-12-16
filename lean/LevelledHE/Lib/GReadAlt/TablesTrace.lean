module

public import LevelledHE.Lib.GReadAlt.TableTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GReadAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open P2 G Lib.GSetupAlt

/-- The base wire, actor width, and ordered primes of the table sequence. -/
abbrev TablesTraceArgs := ℕ × ℕ × List ℕ

abbrev encTablesTraceArgs : TablesTraceArgs ↪ List Bool :=
  encProd encNat (encProd encUnary (encList encUnary))

def tableTraceArgs (a : TablesTraceArgs) (i : ℕ) : DrawTraceArgs :=
  (a.1 + laneTablesQubits a.2.1 (a.2.2.take i), a.2.1, a.2.2.getD i 0)

private theorem tableTraceArgs_polyTime :
    ComputableInPolyTime (fun x : TablesTraceArgs × ℕ => tableTraceArgs x.1 x.2)
      (encProd encTablesTraceArgs encUnary) encDrawTraceArgs := by
  let dims := encProd encUnary (encList encUnary)
  have ha := fst encTablesTraceArgs encUnary
  have hi := snd encTablesTraceArgs encUnary
  have hb := (fst encUnary (encList encUnary)).comp ((snd encNat dims).comp ha)
  have hp := (snd encUnary (encList encUnary)).comp ((snd encNat dims).comp ha)
  have ho := laneTablesQubits_unary.comp (hb.prod (listTakeWithInput hp hi))
  have hbase := binary_add' ((fst encNat dims).comp ha) (unary_to_binary.comp ho)
  exact hbase.prod (hb.prod (listGetDWithInput hp hi 0))

def listedTableArgs (a : TablesTraceArgs) : List DrawTraceArgs :=
  (List.range a.2.2.length).map (tableTraceArgs a)

private theorem listedTableArgs_polyTime :
    ComputableInPolyTime listedTableArgs encTablesTraceArgs (encList encDrawTraceArgs) := by
  let dims := encProd encUnary (encList encUnary)
  have hp := (snd encUnary (encList encUnary)).comp (snd encNat dims)
  exact mapWith tableTraceArgs_polyTime id' (range.comp ((length_list encUnary).comp hp))

private theorem listedTableArgs_cons (base b prime : ℕ) (rest : List ℕ) :
    listedTableArgs (base, b, prime :: rest) =
      (base, b, prime) :: listedTableArgs (base + tableCoinCount b prime, b, rest) := by
  unfold listedTableArgs
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, tableTraceArgs, Nat.succ_eq_add_one, List.take_succ_cons,
    List.getD_cons_succ, laneTablesQubits, Nat.add_assoc, tableCoinCount]

/-- Replay all tables in prime order. A failed row terminates the remaining draws. -/
def laneTablesTrace (a : TablesTraceArgs) : CommandTrace (Option (List (List ℕ))) :=
  collectTrace (listedTableArgs a) laneTableTrace

abbrev encTablesTraceResult := encSilentOption (encList (encList encNat))

private theorem laneTablesQubits_append (b : ℕ) (xs ys : List ℕ) :
    laneTablesQubits b (xs ++ ys) = laneTablesQubits b xs + laneTablesQubits b ys := by
  induction xs with
  | nil => simp only [List.nil_append, laneTablesQubits, Nat.zero_add]
  | cons x rest ih => simp only [List.cons_append, laneTablesQubits, ih, Nat.add_assoc]

private theorem listedTableArgs_bounds (a : TablesTraceArgs) (t : DrawTraceArgs)
    (ht : t ∈ listedTableArgs a) :
    t.2.1 = a.2.1 ∧ t.2.2 ≤ a.2.2.sum ∧
    t.1 + tableCoinCount t.2.1 t.2.2 ≤ a.1 + laneTablesQubits a.2.1 a.2.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have hlt := List.mem_range.mp hi
  let q := a.2.2.getD i 0
  have hq : q = a.2.2[i] := by simp [q, List.getElem?_eq_getElem hlt]
  have hdec : a.2.2.take i ++ q :: a.2.2.drop (i + 1) = a.2.2 := by
    rw [hq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hs : q ≤ a.2.2.sum := calc
    _ ≤ (a.2.2.take i ++ q :: a.2.2.drop (i + 1)).sum := by
      simp only [List.sum_append, List.sum_cons]
      omega
    _ = _ := congrArg List.sum hdec
  refine ⟨rfl, hs, ?_⟩
  change a.1 + laneTablesQubits a.2.1 (a.2.2.take i) + tableCoinCount a.2.1 q ≤
    a.1 + laneTablesQubits a.2.1 a.2.2
  conv_rhs => rw [← hdec, laneTablesQubits_append, laneTablesQubits]
  unfold tableCoinCount
  omega

private def tablesEventBudget (a : TablesTraceArgs) : ℕ :=
  let total := laneTablesQubits a.2.1 a.2.2
  2 * total * (4 * (encNat (a.1 + total)).length + 25)

private def tablesPayloadBudget (a : TablesTraceArgs) : ℕ :=
  a.2.2.sum * (2 * a.2.2.sum + 1)

private theorem tablesBudget_polyBounded :
    PolyBounded (fun a => (encTablesTraceArgs a).length)
      (fun a => tablesEventBudget a + tablesPayloadBudget a) := by
  let dims := encProd encUnary (encList encUnary)
  have hd := snd encNat dims
  have hcount := laneTablesQubits_unary.comp hd
  have hsum := unary_sum.comp ((snd encUnary (encList encUnary)).comp hd)
  have hn := hcount.polyBounded_length
  have hs := hsum.polyBounded_length
  have ha := (binary_add' (fst encNat dims) (unary_to_binary.comp hcount)).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hn hs
  exact (((PolyBounded.const 2).mul hn).mul (((PolyBounded.const 4).mul ha).add (PolyBounded.const 25))).add
    (hs.mul (((PolyBounded.const 2).mul hs).add (PolyBounded.const 1)))

private theorem listedTableTrace_bounds (a : TablesTraceArgs) (t : DrawTraceArgs)
    (ht : t ∈ listedTableArgs a) (history : List Bool) :
    let trace := laneTableTrace t history
    (encCommandEvents trace.1).length ≤ tablesEventBudget a ∧
      (∀ rows, trace.2.1 = some rows → (encList encNat rows).length ≤ tablesPayloadBudget a) ∧
      trace.2.2.length ≤ history.length := by
  obtain ⟨_, hq, haddr⟩ := listedTableArgs_bounds a t ht
  have hlen := length_encNat_mono haddr
  have hsize : tableCoinCount t.2.1 t.2.2 ≤ laneTablesQubits a.2.1 a.2.2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    change a.1 + laneTablesQubits a.2.1 (a.2.2.take i) +
      tableCoinCount a.2.1 (a.2.2.getD i 0) ≤ a.1 + laneTablesQubits a.2.1 a.2.2 at haddr
    change tableCoinCount a.2.1 (a.2.2.getD i 0) ≤ _
    omega
  have h := laneTableTrace_bounds t history
  refine ⟨h.1.trans ?_, fun rows hr => (h.2.1 rows hr).trans ?_, h.2.2⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsize) (by omega)
  · exact Nat.mul_le_mul hq (by omega)

theorem laneTablesTrace_polyTime : TracePolyTime laneTablesTrace encTablesTraceArgs encTablesTraceResult :=
  collectTrace_polyTime id' listedTableArgs_polyTime
    (laneTableTrace_polyTime.comp (snd encTablesTraceArgs encDrawTraceArgs)) tablesBudget_polyBounded
    fun a t history ht => by
      have h := listedTableTrace_bounds a t ht history
      exact ⟨h.1.trans (Nat.le_add_right _ _), fun rows hr =>
        (h.2.1 rows hr).trans (Nat.le_add_left _ _), h.2.2⟩

theorem laneTablesTrace_remaining (a : TablesTraceArgs) (h : List Bool) :
    (laneTablesTrace a h).2.2.length ≤ h.length :=
  (collectTrace_bounds (listedTableArgs a) laneTableTrace (encList encNat)
    (tablesEventBudget a) (tablesPayloadBudget a) (fun t ht history =>
      listedTableTrace_bounds a t ht history) h).2.2

theorem branch_laneTablesProgram (b width base : ℕ) (primes : List ℕ) :
    ProgramTrace.branch (fun i => base + i.val) (laneTablesProgram b width primes) =
      laneTablesTrace (base, b, primes) := by
  induction primes generalizing base with
  | nil => rfl
  | cons prime rest ih =>
    unfold laneTablesTrace
    let q := prime * laneDrawQubits b prime
    let n := q + laneTablesQubits b rest
    let place : Fin n → ℕ := fun i => base + i.val
    let first : Program b width n (Option (List ℕ)) :=
      (laneTableProgram b width prime).rewire (Fin.castAddEmb (laneTablesQubits b rest))
    let next (draws : Option (List ℕ)) : Program b width n (Option (List (List ℕ))) :=
      match draws with
      | none => pure none
      | some rows => Option.map (rows :: ·) <$>
        (laneTablesProgram b width rest).rewire (Fin.natAddEmb q)
    change ProgramTrace.branch place (first >>= next) = _
    rw [listedTableArgs_cons, collectTrace_cons, ProgramTrace.branch_bind']
    unfold first
    rw [ProgramTrace.branch_rewire]
    change (ProgramTrace.branch (fun i => base + i.val) (laneTableProgram b width prime) >>= _) = _
    rw [branch_laneTableProgram]
    congr 1
    funext draws
    cases draws with
    | none => rfl
    | some rows =>
      change ProgramTrace.branch place (Option.map (rows :: ·) <$>
        (laneTablesProgram b width rest).rewire (Fin.natAddEmb q)) = _
      rw [ProgramTrace.branch_map, ProgramTrace.branch_rewire]
      have he : (fun i : Fin (laneTablesQubits b rest) => base + (prime * laneDrawQubits b prime + i.val)) =
          fun i => base + tableCoinCount b prime + i.val := by
        funext i
        exact (Nat.add_assoc _ _ _).symm
      change (Option.map (rows :: ·) <$> ProgramTrace.branch
        (fun i => base + (prime * laneDrawQubits b prime + i.val)) (laneTablesProgram b width rest)) = _
      rw [he, ih]
      rfl

theorem gridLaneTableCoins_unary : ComputableInPolyTime (fun b => laneTablesQubits b (Grid.mk b).primes)
    encUnary encUnary := laneTablesQubits_unary.comp (id'.prod gridPrimes_unary)

theorem laneCoinQubits_unary :
    ComputableInPolyTime (fun b => laneCoinQubits ⟨b⟩) encUnary encUnary :=
  unary_add' gridLaneTableCoins_unary (const 2)

end LevelledHE.Lib.GReadAlt

end
