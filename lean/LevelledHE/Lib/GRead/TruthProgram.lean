module

public import LevelledHE.Lib.GRead.ExpansionMajority
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open P2 (bitNat)

/-- The four numeric header words of a gate expansion input. -/
structure ExpansionHeader where
  votes : ℕ
  primes : ℕ
  bits : ℕ
  laneWidth : ℕ

word_enc_structure encExpansionHeader : ExpansionHeader where
  votes : wordWords,
  primes : wordWords,
  bits : wordWords,
  laneWidth : wordWords

instance : WordEncoding ExpansionHeader := ⟨4, encExpansionHeader⟩

/-- The canonical four-word header. -/
def gridExpansionHeader (p : Grid) : ExpansionHeader := ⟨p.c, p.r, p.uBits, laneWidth p⟩

/-- Runtime values used to evaluate one row of the gate truth table. -/
structure TruthArgs where
  header : ExpansionHeader
  modulus : ℕ
  mask : ℕ

word_enc_structure encTruthArgs : TruthArgs where
  header : encExpansionHeader,
  modulus : wordWords,
  mask : wordWords

instance : WordEncoding TruthArgs := ⟨6, encTruthArgs⟩

/-- Form the runtime parameters for one operand. -/
def truthMajorityArgs (a : TruthArgs) (firstLane : ℕ) : MajorityArgs :=
  ⟨⟨a.mask, a.header.bits, a.header.primes, firstLane, a.modulus⟩, a.header.votes, a.header.laneWidth⟩

/-- Evaluate the two majorities and index the encoded gate truth table. -/
def expansionTruthProg (a : TruthArgs) : Memory.Prog ℕ := do
  let left ← expansionMajorityProg (truthMajorityArgs a 0)
  let right ← expansionMajorityProg (truthMajorityArgs a a.header.votes)
  Memory.read (5 + 2 * left + right)

/-- Safety of the two majority calls and the final table lookup. -/
def ExpansionTruthSafe (w : ℕ) (a : TruthArgs) (s : Memory.State) : Prop :=
  let L := truthMajorityArgs a 0
  let R := truthMajorityArgs a a.header.votes
  let t := (Memory.spec 0).clientState s (expansionMajorityProg L)
  let left := (Memory.spec 0).clientResult s (expansionMajorityProg L)
  let right := (Memory.spec 0).clientResult t (expansionMajorityProg R)
  ExpansionMajoritySafe w L s ∧ ExpansionMajoritySafe w R t ∧
    Fits w (5 + 2 * left + right)

/-- The truth-table row program charges both majority computations. -/
theorem expansionTruthProg_realizes :
    Realizes .exact expansionTruthProg WordEncoding.encode wordWords ExpansionTruthSafe
      (fun a _ => 2 * a.header.votes * (a.header.primes + 1)) := by
  unfold expansionTruthProg truthMajorityArgs
  realize [expansionMajorityProg_realizes]
  all_goals
    obtain ⟨hL, hR, hfit⟩ := h
    first | exact hL | exact hR | exact hfit |
      rw [two_mul, Nat.add_mul]

private theorem truthMajorityArgs_eq (p : Grid) (mask : ℕ) (side : Bool) :
    truthMajorityArgs ⟨gridExpansionHeader p, p.U, mask⟩ (bitNat side * p.c) =
      expansionMajorityArgs p mask side := by
  cases side <;> simp [truthMajorityArgs, expansionMajorityArgs, expansionVoteArgs, gridExpansionHeader, bitNat]

private theorem truthAddress_lookup (p : Grid) (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p)
    (b c : Bool) :
    (Memory.State.init (gateExpansionInput p F left right)).mem (5 + 2 * bitNat b + bitNat c) =
      bitNat (F b c) := by
  cases b <;> cases c <;> rfl

/-- A truth-table row matches the formal gate read on its mask, preserves memory, and costs
three reads per lane plus the truth-table lookup. -/
theorem expansionTruthProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (mask : ℕ) (w : ℕ) (s : Memory.State)
    (hmem : ∀ i < (gateExpansionInput p F left right).length + 1,
      s.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i)
    (hfrontier : (gateExpansionInput p F left right).length + 1 ≤ s.frontier)
    (haddr : Fits w ((gateExpansionInput p F left right).length + 1))
    (hprimes : Fits w (p.r + 1))
    (hindex : Fits w (2 * p.c * p.r * (p.uBits + 1)))
    (hbound : Fits w ((p.r + 2) * p.U)) :
    ExpansionTruthSafe w ⟨gridExpansionHeader p, p.U, mask⟩ s ∧
      Memory.FramedTriple w s (expansionTruthProg ⟨gridExpansionHeader p, p.U, mask⟩)
        (3 * p.c + (3 * p.c + 1)) ∅ (fun x t =>
          x = bitNat (gateFormalRead F left right (fun v => mask.testBit v.index)) ∧ t = s) := by
  let args : TruthArgs := ⟨gridExpansionHeader p, p.U, mask⟩
  let L := expansionMajorityArgs p mask false
  let R := expansionMajorityArgs p mask true
  let vote (side : Bool) := majorityBit (List.ofFn (expansionVoteBit p left right mask side))
  have hL : truthMajorityArgs args 0 = L := by
    simpa only [bitNat, Bool.false_eq_true, ↓reduceIte, zero_mul] using truthMajorityArgs_eq p mask false
  have hR : truthMajorityArgs args args.header.votes = R := by
    change truthMajorityArgs args p.c = _
    simpa only [bitNat, ↓reduceIte, one_mul] using truthMajorityArgs_eq p mask true
  have hlaw : F (vote false) (vote true) = gateFormalRead F left right (fun v => mask.testBit v.index) := rfl
  obtain ⟨hLS, hLP⟩ := expansionMajorityProg_spec p hb F left right mask false w s
    hmem hfrontier haddr hprimes hindex hbound
  obtain ⟨hRS, hRP⟩ := expansionMajorityProg_spec p hb F left right mask true w s
    hmem hfrontier haddr hprimes hindex hbound
  have hmemL : (Memory.spec 0).clientState s (expansionMajorityProg L) = s := by
    exact clientState_width w _ _ ▸ hLP.post.2
  have hvalL : (Memory.spec 0).clientResult s (expansionMajorityProg L) = bitNat (vote false) :=
    clientResult_width w _ _ ▸ hLP.post.1
  have hvalR : (Memory.spec 0).clientResult s (expansionMajorityProg R) = bitNat (vote true) :=
    clientResult_width w _ _ ▸ hRP.post.1
  let a := 5 + 2 * bitNat (vote false) + bitNat (vote true)
  have hpos : a < (gateExpansionInput p F left right).length + 1 := by
    have h₁ (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide
    have hfalse := h₁ (vote false)
    have htrue := h₁ (vote true)
    dsimp only [a]
    rw [gateExpansionInput_length]
    omega
  refine ⟨?_, ?_⟩
  · unfold ExpansionTruthSafe
    change ExpansionMajoritySafe w (truthMajorityArgs args 0) s ∧ _ ∧ _
    rw [hL, hR, hmemL, hvalL, hvalR]
    exact ⟨hLS, hRS, haddr.of_le hpos.le⟩
  · change Memory.FramedTriple w s (do
      let left ← expansionMajorityProg (truthMajorityArgs args 0)
      let right ← expansionMajorityProg (truthMajorityArgs args args.header.votes)
      Memory.read (5 + 2 * left + right)) _ ∅ _
    rw [hL, hR]
    refine Memory.FramedTriple.call_eq hLP subset_rfl (Memory.FramedTriple.call_eq hRP subset_rfl ?_)
    refine Memory.FramedTriple.read (hpos.trans_le hfrontier) ⟨?_, rfl⟩
    rw [hmem a hpos, truthAddress_lookup, hlaw]

end LevelledHE.Lib.GRead

end
