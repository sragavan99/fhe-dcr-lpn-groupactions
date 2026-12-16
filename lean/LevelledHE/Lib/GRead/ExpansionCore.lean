module

public import LevelledHE.Lib.GRead.CompactMasks
public import LevelledHE.Lib.GRead.ExpansionMasks
public import LevelledHE.Lib.GRead.ExpansionParity
public import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Yates
open P2 (bitNat)

structure ExpansionCoreArgs where
  table : TruthTableArgs
  bits : ℕ
  output : ℕ

word_enc_structure encExpansionCoreArgs : ExpansionCoreArgs where
  table : encTruthTableArgs,
  bits : wordWords,
  output : wordWords

instance : WordEncoding ExpansionCoreArgs := ⟨9, encExpansionCoreArgs⟩

def expansionZetaArgs (a : ExpansionCoreArgs) : NatZetaAtArgs :=
  ⟨a.table.base, a.bits, a.table.size / 2⟩

def expansionCompactArgs (a : ExpansionCoreArgs) : CompactArgs :=
  ⟨a.table.base, a.output, a.table.size⟩

/-- Tabulate the formal read, perform the in-place subset-zeta transform, and compact the odd
entries into the length-prefixed output. -/
def expansionCoreProg (a : ExpansionCoreArgs) : Memory.Prog ℕ := do
  let _ ← expansionTruthTableProg a.table
  let _ ← natZetaAtProg (expansionZetaArgs a)
  compactMasksProg (expansionCompactArgs a)

def ExpansionCoreSafe (w : ℕ) (a : ExpansionCoreArgs) (s : Memory.State) : Prop :=
  let t₁ := (Memory.spec 0).clientState s (expansionTruthTableProg a.table)
  let t₂ := (Memory.spec 0).clientState t₁ (natZetaAtProg (expansionZetaArgs a))
  Fits w 2 ∧ ExpansionTruthTableSafe w a.table s ∧
    NatZetaAtSafe w (expansionZetaArgs a) t₁ ∧ CompactMasksSafe w (expansionCompactArgs a) t₂

def expansionCoreWork (a : ExpansionCoreArgs) : ℕ :=
  a.table.size * (2 * a.table.header.votes * (a.table.header.primes + 1) + 1) + a.bits + a.table.size

theorem expansionCoreProg_realizes :
    Realizes .exact expansionCoreProg WordEncoding.encode wordWords ExpansionCoreSafe
      (fun a _ => expansionCoreWork a) := by
  unfold expansionCoreProg expansionZetaArgs expansionCompactArgs
  realize [expansionTruthTableProg_realizes, natZetaAtProg_realizes, compactMasksProg_realizes]
  all_goals
    obtain ⟨htwo, htable, hzeta, hcompact⟩ := h
    first | assumption | exact (show 2 ≠ 0 by decide) |
      simp only [expansionCoreWork, Nat.add_assoc, le_refl]

/-- The memory cost of the three expansion passes. -/
def expansionCoreMemory (p : Grid) : ℕ :=
  ((3 * p.c + (3 * p.c + 1) + 1) * 2 ^ p.W + 3 * 2 ^ (p.W - 1) * p.W) + (2 * 2 ^ p.W + 1)

/-- The postcondition for a length-prefixed array of masks. -/
def ExpansionOutput (w : ℕ) (masks : List ℕ) (base : ℕ) (s : Memory.State) : Prop :=
  Fits w (base + masks.length) ∧ s.mem base = masks.length ∧
    ∀ i : Fin masks.length, s.mem (base + 1 + i.val) = masks.get i

theorem expansionCoreProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (base output w : ℕ) (s : Memory.State)
    (hmem : ∀ i < (gateExpansionInput p F left right).length + 1,
      s.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i)
    (hbase : (gateExpansionInput p F left right).length + 1 ≤ base)
    (hdisj : base + 2 ^ p.W ≤ output)
    (hfr : output + 1 + 2 ^ p.W ≤ s.frontier)
    (haddr : Fits w (output + 1 + 2 ^ p.W))
    (hzbound : Fits w (2 * 2 ^ p.W))
    (hprimes : Fits w (p.r + 1))
    (hindex : Fits w (2 * p.c * p.r * (p.uBits + 1)))
    (hbound : Fits w ((p.r + 2) * p.U)) :
    let a : ExpansionCoreArgs := ⟨⟨gridExpansionHeader p, p.U, base, 2 ^ p.W⟩, p.W, output⟩
    ExpansionCoreSafe w a s ∧
      Memory.FramedTriple w s (expansionCoreProg a) (expansionCoreMemory p)
        (Set.Ico base (output + 1 + 2 ^ p.W)) (ExpansionOutput w ((gateExpansion p F left right).map gateMonomialMask)) := by
  let a : ExpansionCoreArgs := ⟨⟨gridExpansionHeader p, p.U, base, 2 ^ p.W⟩, p.W, output⟩
  let truth := expansionTruth F left right
  let entries (i : Fin (2 ^ p.W)) := bitNat (truth i.val)
  let keep (i : ℕ) := (binaryMobius p.W truth)[i]?.getD false
  have htotal : ∑ k : Fin (2 ^ p.W), entries k ≤ 2 ^ p.W := by
    calc
      _ ≤ ∑ _k : Fin (2 ^ p.W), 1 := by
        apply Finset.sum_le_sum
        intro i _
        unfold entries
        cases truth i.val <;> decide
      _ = _ := by simp
  obtain ⟨htableSafe, htable⟩ := expansionTruthTableProg_spec p hb F left right base (2 ^ p.W) w s hmem hbase
    (by omega) (haddr.of_le (by omega)) hprimes hindex hbound
  obtain ⟨v₁, t₁, _, ht₁, htable', _, hfr₁, htab⟩ := htable.exists_eq
  have htab' (i : Fin (2 ^ p.W)) : t₁.mem (base + i.val) = entries i := htab i.val i.isLt
  obtain ⟨hzetaSafe, hzeta⟩ := natZetaAtProg_spec base p.W (2 ^ p.W) entries htotal t₁
    (by omega) (haddr.of_le (by omega)) hzbound htab'
  obtain ⟨v₂, t₂, _, ht₂, hzeta', _, hfr₂, hz⟩ := hzeta.exists_eq
  have hkeep (i : ℕ) (hi : i < 2 ^ p.W) : t₂.mem (base + i) % 2 = 1 ↔ keep i = true := by
    have hcast := congrArg ZMod.val (binaryMobius_parity p.W truth ⟨i, hi⟩)
    have hmem := hz ⟨i, hi⟩
    change t₂.mem (base + i) =
      ∑ S ∈ (Finset.univ.filter fun j : Fin p.W => i.testBit j.val).powerset,
        bitNat (truth (BitString.equivFin p.W (fun j => decide (j ∈ S))).val) at hmem
    change (Lib.GInfraAlt.gateBitScalar (keep i)).val = _ at hcast
    rw [← hmem, ZMod.val_natCast] at hcast
    rw [← hcast]
    cases keep i <;> decide
  obtain ⟨hcompactSafe, hcompact⟩ := compactMasksProg_spec (expansionCompactArgs a) keep w t₂
    hdisj (by change output + 1 + 2 ^ p.W ≤ t₂.frontier; omega) haddr hkeep
  refine ⟨?_, ?_⟩
  · change Fits w 2 ∧ ExpansionTruthTableSafe w a.table s ∧
      NatZetaAtSafe w (expansionZetaArgs a) ((Memory.spec 0).clientState s (expansionTruthTableProg a.table)) ∧ _
    rw [ht₁]
    change Fits w 2 ∧ ExpansionTruthTableSafe w a.table s ∧
      NatZetaAtSafe w (expansionZetaArgs a) t₁ ∧
      CompactMasksSafe w (expansionCompactArgs a)
        ((Memory.spec 0).clientState t₁ (natZetaAtProg (expansionZetaArgs a)))
    rw [show expansionZetaArgs a = ⟨base, p.W, 2 ^ p.W / 2⟩ from rfl, ht₂]
    exact ⟨haddr.of_le (by have := Nat.one_le_two_pow (n := p.W); omega), htableSafe, hzetaSafe, hcompactSafe⟩
  · let S := Set.Ico base (output + 1 + 2 ^ p.W)
    have hsub₁ : Set.Ico base (base + 2 ^ p.W) ⊆ S := by
      intro i hi
      exact ⟨hi.1, hi.2.trans_le (by omega)⟩
    have hsub₂ : Set.Ico output (output + 1 + 2 ^ p.W) ⊆ S := by
      intro i hi
      exact ⟨(by omega : base ≤ output).trans hi.1, hi.2⟩
    change Memory.FramedTriple w s (expansionCoreProg a) (expansionCoreMemory p) S _
    unfold expansionCoreProg expansionCoreMemory
    have hcomp := (hcompact.frame_mono hsub₂).mono le_rfl fun r t ⟨hr, _, hlen, hitems⟩ => by
      have hmasks := gateExpansion_masks p F left right
      change ExpansionOutput w ((gateExpansion p F left right).map gateMonomialMask) r t
      rw [hmasks]
      change ExpansionOutput w ((List.range (2 ^ p.W)).filter keep) r t
      change r = output at hr
      subst r
      have hlen' : ((List.range (2 ^ p.W)).filter keep).length ≤ 2 ^ p.W :=
        (List.length_filter_le _ _).trans_eq List.length_range
      exact ⟨haddr.of_le (by omega), hlen, hitems⟩
    apply (Memory.FramedTriple.call_eq htable' hsub₁
      (Memory.FramedTriple.call_eq hzeta' hsub₁ hcomp)).mono
    · change _ + (_ + (2 * 2 ^ p.W + 1)) ≤ _
      omega
    · exact fun _ _ h => h

end LevelledHE.Lib.GRead

end
