module

public import LevelledHE.Lib.GRead.ExpansionVote
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open P2 (bitNat)

/-- The lane interval for a majority, with its first lane in the digit parameters. -/
structure MajorityArgs where
  digits : DigitArgs
  count : ℕ
  laneWidth : ℕ

word_enc_structure encMajorityArgs : MajorityArgs where
  digits : encDigitArgs,
  count : wordWords,
  laneWidth : wordWords

instance : WordEncoding MajorityArgs := ⟨7, encMajorityArgs⟩

/-- Add the next lane vote to the count of one bits. -/
def expansionMajorityStep (args : MajorityArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (d, (j, n)) := args
  let vote ← expansionVoteProg ({ d.digits with lane := d.digits.lane + j }, d.laneWidth)
  pure (j + 1, n + vote)

/-- Arithmetic safety conditions of a step in the majority loop. -/
def ExpansionMajorityStepSafe (w : ℕ) (args : MajorityArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (d, (j, n)) := args
  let vote := ({ d.digits with lane := d.digits.lane + j }, d.laneWidth)
  Fits w (d.digits.lane + j) ∧ Fits w (j + 1) ∧
    Fits w (n + (Memory.spec 0).clientResult s (expansionVoteProg vote)) ∧
    ExpansionVoteSafe w vote s

private theorem expansionMajorityStep_realizes :
    Realizes .exact expansionMajorityStep WordEncoding.encode WordEncoding.encode
      ExpansionMajorityStepSafe (fun d _ => d.1.digits.primes) := by
  unfold expansionMajorityStep
  realize [expansionVoteProg_realizes]
  all_goals
    obtain ⟨ha, hj, hn, hsafe⟩ := h
    assumption

/-- Compute the strict majority of votes in one operand of the gate. -/
def expansionMajorityProg (args : MajorityArgs) : Memory.Prog ℕ := do
  let result ← iterate expansionMajorityStep args args.count (0, 0)
  if args.count < 2 * result.2 then pure 1 else pure 0

/-- Safety of the charged majority implementation. -/
def ExpansionMajoritySafe (w : ℕ) (args : MajorityArgs) (s : Memory.State) : Prop :=
  let result := (Memory.spec 0).clientResult s (iterate expansionMajorityStep args args.count (0, 0))
  Fits w 2 ∧ Fits w (2 * result.2) ∧
    iterationSafe expansionMajorityStep ExpansionMajorityStepSafe w args args.count (0, 0) s

theorem iterationWork_const {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (work : δ × σ → Memory.State → ℕ) (d : δ) (n aWork : ℕ) (a : σ) (s : Memory.State)
    (hwork : ∀ a s, work (d, a) s = aWork) :
    iterationWork body work d n a s = n * (aWork + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ n ih => simp [iterationWork, ih, hwork, Nat.add_mul]; omega

/-- Charge one pass over the operand's lanes, each with work linear in the prime count. -/
theorem expansionMajorityProg_realizes :
    Realizes .exact expansionMajorityProg WordEncoding.encode wordWords
      ExpansionMajoritySafe (fun d _ => d.count * (d.digits.primes + 1)) := by
  unfold expansionMajorityProg
  realize [expansionMajorityStep_realizes]
  all_goals
    obtain ⟨h₂, hcount, hsafe⟩ := h
    first | exact hcount | exact hsafe |
      exact h₂.of_le (by decide) |
      exact (iterationWork_const _ _ _ _ _ _ _ (fun _ _ => rfl)).le

/-- Run the majority loop on either side of the canonical gate input. -/
def expansionMajorityArgs (p : Grid) (mask : ℕ) (side : Bool) : MajorityArgs :=
  ⟨(expansionVoteArgs p mask side 0).1, p.c, laneWidth p⟩

/-- The layout and width conditions imply that the majority program returns the formal read
majority and keeps all memory unchanged. -/
theorem expansionMajorityProg_spec (p : Grid) (hb : 1 ≤ p.b) (F : Bool → Bool → Bool)
    (left right : Fin p.c → Lane p) (mask : ℕ) (side : Bool) (w : ℕ) (s : Memory.State)
    (hmem : ∀ i < (gateExpansionInput p F left right).length + 1,
      s.mem i = (Memory.State.init (gateExpansionInput p F left right)).mem i)
    (hfrontier : (gateExpansionInput p F left right).length + 1 ≤ s.frontier)
    (haddr : Fits w ((gateExpansionInput p F left right).length + 1))
    (hprimes : Fits w (p.r + 1))
    (hindex : Fits w (2 * p.c * p.r * (p.uBits + 1)))
    (hbound : Fits w ((p.r + 2) * p.U)) :
    ExpansionMajoritySafe w (expansionMajorityArgs p mask side) s ∧
      Memory.FramedTriple w s (expansionMajorityProg (expansionMajorityArgs p mask side))
        (3 * p.c) ∅ (fun r t =>
          r = bitNat (majorityBit (List.ofFn (expansionVoteBit p left right mask side))) ∧ t = s) := by
  let d := expansionMajorityArgs p mask side
  let bits := List.ofFn (expansionVoteBit p left right mask side)
  let count (j : ℕ) := (bits.take j).count true
  let n := (gateExpansionInput p F left right).length
  have hcount (j : ℕ) : count j ≤ j := (List.count_le_length).trans (by simp)
  have hn : 2 * p.c + 2 ≤ n + 1 := by
    unfold n
    rw [gateExpansionInput_length]
    have hw : 1 ≤ laneWidth p := by unfold laneWidth; omega
    have h := Nat.mul_le_mul_left (2 * p.c) hw
    omega
  obtain ⟨hsafe, hspec⟩ := Memory.FramedTriple.iterate (body := expansionMajorityStep)
    (safe := ExpansionMajorityStepSafe) (d := d) (c := 3) (n := p.c) (a₀ := (0, 0))
    (S := ∅) (Q := fun r t => r.2 = count p.c ∧ t = s)
    (fun j (a : ℕ × ℕ) t => a.1 = j ∧ a.2 = count j ∧ t = s)
    ⟨rfl, rfl, rfl⟩
    (fun j hj ⟨k, a⟩ t ⟨hk, ha, ht⟩ _ => by
      dsimp only at hk ha
      subst k t a
      obtain ⟨hvotesafe, hvote⟩ := expansionVoteProg_spec p hb F left right mask side ⟨j, hj⟩ w s
        hmem hfrontier haddr hprimes hindex hbound
      have ha : d.digits.lane + j < 2 * p.c := by
        cases side <;> simp only [d, expansionMajorityArgs, expansionVoteArgs, bitNat,
          Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] <;> omega
      have he : ({ d.digits with lane := d.digits.lane + j }, d.laneWidth) =
          expansionVoteArgs p mask side j := by
        simp [d, expansionMajorityArgs, expansionVoteArgs]
      have hval := hvote.post.1
      rw [clientResult_width] at hval
      have hv : bitNat (expansionVoteBit p left right mask side ⟨j, hj⟩) ≤ 1 := by
        cases expansionVoteBit p left right mask side ⟨j, hj⟩ <;> decide
      have hc : count (j + 1) = count j + bitNat (expansionVoteBit p left right mask side ⟨j, hj⟩) := by
        have hj' : j < bits.length := by simpa only [bits, List.length_ofFn] using hj
        unfold count
        rw [List.take_succ_eq_append_getElem hj', List.count_append]
        have hbget : bits[j] = expansionVoteBit p left right mask side ⟨j, hj⟩ := List.getElem_ofFn ..
        rw [hbget]
        cases expansionVoteBit p left right mask side ⟨j, hj⟩ <;> simp [bitNat]
      refine ⟨?_, ?_⟩
      · change Fits w _ ∧ Fits w _ ∧ Fits w (_ + (Memory.spec 0).clientResult s (expansionVoteProg _)) ∧ _
        rw [he, hval]
        have hc' := hcount j
        exact ⟨haddr.of_le (by omega), haddr.of_le (by omega), haddr.of_le (by omega), hvotesafe⟩
      · change Memory.FramedTriple w s (do
          let vote ← expansionVoteProg ({ d.digits with lane := d.digits.lane + j }, d.laneWidth)
          pure (j + 1, count j + vote)) 3 ∅ _
        rw [he]
        refine Memory.FramedTriple.call_eq (c₂ := 0) hvote subset_rfl ?_
        exact Memory.FramedTriple.pure ⟨rfl, hc.symm, rfl⟩)
    (fun _ _ h _ => h.2)
  have hresult : ((Memory.spec 0).clientResult s
      (iterate expansionMajorityStep d p.c (0, 0))).2 = count p.c := by
    have hh := hspec.post.1
    rwa [clientResult_width] at hh
  have hwidth : Fits w (2 * count p.c) := haddr.of_le (by have := hcount p.c; omega)
  change ExpansionMajoritySafe w d s ∧ _
  refine ⟨⟨haddr.of_le (by omega), ?_, hsafe⟩, ?_⟩
  · exact hresult.symm ▸ hwidth
  · unfold expansionMajorityProg
    change Memory.FramedTriple w s ((iterate expansionMajorityStep d p.c (0, 0)).bind fun result =>
      if p.c < 2 * result.2 then pure 1 else pure 0) (3 * p.c) ∅ _
    refine Memory.FramedTriple.call (c₂ := 0) hspec subset_rfl ?_
    intro r t ⟨hr, ht⟩ _
    subst t
    have hcb : count p.c = bits.count true := by
      unfold count
      rw [List.take_of_length_le (by simp [bits])]
    rw [hr, hcb]
    have hmaj : majorityBit bits = decide (p.c < 2 * bits.count true) := by
      simp only [majorityBit, bits, List.length_ofFn]
    by_cases h : p.c < 2 * bits.count true
    · rw [ite_eq_left h]
      refine Memory.FramedTriple.pure ⟨?_, rfl⟩
      change 1 = bitNat (majorityBit bits)
      rw [hmaj, decide_eq_true h]
      rfl
    · rw [ite_eq_right h]
      refine Memory.FramedTriple.pure ⟨?_, rfl⟩
      change 0 = bitNat (majorityBit bits)
      rw [hmaj, decide_eq_false h]
      rfl

end LevelledHE.Lib.GRead

end
