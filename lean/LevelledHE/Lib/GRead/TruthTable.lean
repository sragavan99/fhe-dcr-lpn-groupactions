module

public import LevelledHE.Lib.GRead.TruthProgram
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open P2 (bitNat)

structure TruthTableArgs where
  header : ExpansionHeader
  modulus : ℕ
  base : ℕ
  size : ℕ

word_enc_structure encTruthTableArgs : TruthTableArgs where
  header : encExpansionHeader,
  modulus : wordWords,
  base : wordWords,
  size : wordWords

instance : WordEncoding TruthTableArgs := ⟨7, encTruthTableArgs⟩

def truthRowArgs (a : TruthTableArgs) (mask : ℕ) : TruthArgs :=
  ⟨a.header, a.modulus, mask⟩

def truthTableStep (a : TruthTableArgs × ℕ) : Memory.Prog ℕ := do
  let row ← expansionTruthProg (truthRowArgs a.1 a.2)
  Memory.write (a.1.base + a.2) row
  pure (a.2 + 1)

def TruthTableStepSafe (w : ℕ) (a : TruthTableArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w (a.1.base + a.2) ∧ Fits w (a.2 + 1) ∧
    ExpansionTruthSafe w (truthRowArgs a.1 a.2) s

private theorem truthTableStep_realizes :
    Realizes .exact truthTableStep WordEncoding.encode wordWords TruthTableStepSafe
      (fun a _ => 2 * a.1.header.votes * (a.1.header.primes + 1)) := by
  unfold truthTableStep truthRowArgs
  realize [expansionTruthProg_realizes]
  all_goals
    obtain ⟨hbase, hnext, hrow⟩ := h
    assumption

/-- Fill the truth table at consecutive addresses, in mask order. -/
def expansionTruthTableProg (a : TruthTableArgs) : Memory.Prog ℕ :=
  iterate truthTableStep a a.size 0

def ExpansionTruthTableSafe (w : ℕ) (a : TruthTableArgs) (s : Memory.State) : Prop :=
  Fits w 0 ∧ iterationSafe truthTableStep TruthTableStepSafe w a a.size 0 s

theorem expansionTruthTableProg_realizes :
    Realizes .exact expansionTruthTableProg WordEncoding.encode wordWords ExpansionTruthTableSafe
      (fun a _ => a.size * (2 * a.header.votes * (a.header.primes + 1) + 1)) := by
  unfold expansionTruthTableProg
  realize [truthTableStep_realizes]
  all_goals
    obtain ⟨hz, hloop⟩ := h
    first | assumption |
      exact (iterationWork_const _ _ _ _ _ _ _ (fun _ _ => rfl)).le

/-- The formal read applied to the Boolean assignment at the given mask. -/
def expansionTruth {p : Grid} (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (mask : ℕ) : Bool :=
  gateFormalRead F left right (fun v => mask.testBit v.index)

theorem expansionTruthTableProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (base size w : ℕ) (s : Memory.State)
    (hmem : ∀ i < (gateExpansionInput p F left right).length + 1,
      s.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i)
    (hbase : (gateExpansionInput p F left right).length + 1 ≤ base)
    (hfrontier : base + size ≤ s.frontier)
    (haddr : Fits w (base + size))
    (hprimes : Fits w (p.r + 1))
    (hindex : Fits w (2 * p.c * p.r * (p.uBits + 1)))
    (hbound : Fits w ((p.r + 2) * p.U)) :
    let a : TruthTableArgs := ⟨gridExpansionHeader p, p.U, base, size⟩
    ExpansionTruthTableSafe w a s ∧
      Memory.FramedTriple w s (expansionTruthTableProg a)
        ((3 * p.c + (3 * p.c + 1) + 1) * size) (Set.Ico base (base + size))
        (fun _ t => t.frontier = s.frontier ∧
          ∀ i < size, t.mem (base + i) = bitNat (expansionTruth F left right i)) := by
  let n := (gateExpansionInput p F left right).length
  let a : TruthTableArgs := ⟨gridExpansionHeader p, p.U, base, size⟩
  let value (i : ℕ) := bitNat (expansionTruth F left right i)
  change ExpansionTruthTableSafe w a s ∧ _
  obtain ⟨hsafe, hspec⟩ := Memory.FramedTriple.iterate (body := truthTableStep)
    (safe := TruthTableStepSafe) (d := a) (n := size) (a₀ := 0)
    (c := 3 * p.c + (3 * p.c + 1) + 1) (S := Set.Ico base (base + size))
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ i < size, t.mem (base + i) = value i)
    (fun k j t => j = k ∧ t.frontier = s.frontier ∧ ∀ i < k, t.mem (base + i) = value i)
    ⟨rfl, rfl, by simp⟩ (fun k hk j t ⟨hj, ht, hprefix⟩ hframe => by
      subst j
      have hmem' (i : ℕ) (hi : i < n + 1) :
          t.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i :=
        (hframe.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico]; omega)).trans (hmem i hi)
      obtain ⟨hs, hrow⟩ := expansionTruthProg_spec p hb F left right k w t hmem'
        (by omega) (haddr.of_le (by omega)) hprimes hindex hbound
      refine ⟨⟨haddr.of_le (show base + k ≤ base + size by omega), haddr.of_le (by omega), hs⟩, ?_⟩
      change Memory.FramedTriple w t (do
        let row ← expansionTruthProg ⟨gridExpansionHeader p, p.U, k⟩
        Memory.write (base + k) row
        pure (k + 1)) _ _ _
      refine Memory.FramedTriple.call_eq hrow (Set.empty_subset _) ?_
      have hfit : Fits w (value k) := by
        apply haddr.of_le
        have : value k ≤ 1 := by
          unfold value
          cases expansionTruth F left right k <;> decide
        omega
      refine Memory.FramedTriple.write_bind_of_mem (c := 0) (by omega) hfit
        (by simp only [Set.mem_Ico]; omega) (Memory.FramedTriple.pure ⟨rfl, ht, ?_⟩)
      intro i hi
      change Function.update t.mem (base + k) (value k) (base + i) = value i
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega), hprefix i hlt])
    (fun _ _ h _ => h.2)
  exact ⟨⟨haddr.of_le (Nat.zero_le _), hsafe⟩, hspec⟩

end LevelledHE.Lib.GRead

end
