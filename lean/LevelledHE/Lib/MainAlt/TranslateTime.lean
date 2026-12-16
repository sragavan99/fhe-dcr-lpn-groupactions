module

public import LevelledHE.Lib.MainAlt.TranslateTimeStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! A uniform polynomial-time machine for the constant-folding NAND compiler. -/

@[expose] public section

namespace LevelledHE.Lib.MainAlt

open Cslib Cslib.Circuits LevelledHE.Lib.Main
open Turing.MultiTapeTM ComputableInPolyTime

private def FoldedBound (limit : ℕ) : FoldedGate ℕ → Prop
  | .constant _ => True
  | .wire u | .neg u => u < limit
  | .conj u v | .disj u v => u < limit ∧ v < limit

private theorem foldGate_bounded (op : Boolean.Op)
    (ws : Fin (Boolean.signature.Arity op) → WireValue) {limit : ℕ}
    (h : ∀ i u, ws i = .inr u → u < limit) : FoldedBound limit (foldGate op ws) := by
  cases op with
  | const => trivial
  | not =>
    rcases h₀ : ws 0 with (b | u)
    · simp [foldGate, FoldedGate.not, FoldedBound, h₀]
    · simpa [foldGate, FoldedGate.not, FoldedBound, h₀] using h 0 u h₀
  | and =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.and, FoldedGate.ofWire, FoldedBound, h₀, h₁] <;>
      first | exact h 0 u h₀ | exact h 1 v h₁ | exact ⟨h 0 u h₀, h 1 v h₁⟩
  | or =>
    rcases h₀ : ws 0 with (b₀ | u) <;> rcases h₁ : ws 1 with (b₁ | v) <;>
      (try cases b₀) <;> (try cases b₁) <;>
      simp [foldGate, FoldedGate.or, FoldedGate.ofWire, FoldedBound, h₀, h₁] <;>
      first | exact h 0 u h₀ | exact h 1 v h₁ | exact ⟨h 0 u h₀, h 1 v h₁⟩

private theorem emitFolded_bounded {base : ℕ} {folded : FoldedGate ℕ}
    (h : FoldedBound base folded) :
    let out := emitFolded base folded
    out.1.length ≤ 3 ∧
      (∀ g ∈ out.1, g.2.length = 2 ∧ ∀ i ∈ g.2, i < base + out.1.length) ∧
      (∀ i, out.2 = .inr i → i < base + out.1.length) := by
  cases folded <;> simp [emitFolded, FoldedBound] at h ⊢ <;> omega

private structure StateBound (n k : ℕ) (s : TranslationState) : Prop where
  gateCount : s.1.length ≤ 3 * k
  valueCount : s.2.length = k
  gateWires : ∀ g ∈ s.1, g.2.length = 2 ∧ ∀ i ∈ g.2, i < n + s.1.length
  valueWires : ∀ i, (.inr i : WireValue) ∈ s.2 → i < n + s.1.length

private theorem readWire_bounded {n k : ℕ} {s : TranslationState} (hs : StateBound n k s)
    (i j : ℕ) (h : readWire n s.2 i = .inr j) :
    j < n + s.1.length := by
  unfold readWire at h
  split_ifs at h with hi
  · cases h
    omega
  · have hidx : i - n < s.2.length := by
      by_contra! hidx
      rw [List.getD_eq_default _ _ hidx] at h
      cases h
    have hmem : s.2[i - n] ∈ s.2 := List.getElem_mem hidx
    rw [List.getD_eq_getElem _ _ hidx] at h
    exact hs.valueWires j (h ▸ hmem)

private theorem translateStep_bounded {n k : ℕ} {s : TranslationState} (hs : StateBound n k s)
    (g : BooleanGateCode) : StateBound n (k + 1) (translateStep n s g) := by
  let folded := foldGate g.1 (fun i => readWire n s.2 (g.2.getD i 0))
  let next := emitFolded (n + s.1.length) folded
  have hf : FoldedBound (n + s.1.length) folded :=
    foldGate_bounded _ _ (fun _ j h => readWire_bounded hs _ j h)
  obtain ⟨hcount, hwires, hvalue⟩ := emitFolded_bounded hf
  change StateBound n (k + 1) (s.1 ++ next.1, s.2 ++ [next.2])
  constructor
  · simp only [List.length_append]
    have h := hs.gateCount
    change next.1.length ≤ 3 at hcount
    omega
  · simp [hs.valueCount]
  · intro line hline
    simp only [List.mem_append] at hline
    rcases hline with hline | hline
    · obtain ⟨hlen, hwire⟩ := hs.gateWires line hline
      refine ⟨hlen, fun i hi => ?_⟩
      rw [List.length_append, ← Nat.add_assoc]
      exact (hwire i hi).trans_le (Nat.le_add_right _ next.1.length)
    · simpa only [List.length_append, Nat.add_assoc] using hwires line hline
  · intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · have hlt := hs.valueWires i hi
      simp only [List.length_append]
      omega
    · simpa only [List.length_append, Nat.add_assoc] using hvalue i hi.symm

private theorem length_encList_le_of_uniform {α : Type} (enc : α ↪ List Bool) (l : List α)
    {B : ℕ} (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ (2 * B + 1) * l.length := by
  rw [Turing.MultiTapeTM.length_encList]
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem encTranslationState_bound {n k : ℕ} {s : TranslationState} (hs : StateBound n k s)
    {L : ℕ} (hn : n ≤ L) (hk : k ≤ L) :
    (encTranslationState s).length ≤ 256 * (L + 1) ^ 2 := by
  have hGates : s.1.length ≤ 3 * L := hs.gateCount.trans (Nat.mul_le_mul_left _ hk)
  have hLimit : n + s.1.length ≤ 4 * L := by omega
  have hwireLength {i : ℕ} (hi : i < n + s.1.length) : (encNat i).length ≤ 4 * L :=
    length_encNat_le_of_lt_two_pow ((hi.trans_le hLimit).trans Nat.lt_two_pow_self)
  have hgateLength : ∀ g ∈ s.1, (encNandGateCode g).length ≤ 16 * L + 3 := by
    intro g hg
    obtain ⟨hlen, hwires⟩ := hs.gateWires g hg
    have hsz := length_encList_le_of_uniform encNat g.2
      (B := 4 * L) (fun i hi => hwireLength (hwires i hi))
    rw [hlen] at hsz
    have htag : (encNandOp g.1).length = 0 := rfl
    change (encProd encNandOp (encList encNat) g).length ≤ _
    rw [Cslib.Encoding.length_encProd, htag]
    omega
  have hvalueLength : ∀ v ∈ s.2, (encWireValue v).length ≤ 4 * L + 2 := by
    rintro (b | i) h
    · change 2 ≤ 4 * L + 2
      omega
    · change (encNat i).length + 1 ≤ 4 * L + 2
      have := hwireLength (hs.valueWires i h)
      omega
  have hgs := length_encList_le_of_uniform encNandGateCode s.1 hgateLength
  have hvs := length_encList_le_of_uniform encWireValue s.2 hvalueLength
  have hgsMax := hgs.trans (Nat.mul_le_mul_left (2 * (16 * L + 3) + 1) hGates)
  have hvsMax := hvs.trans (Nat.mul_le_mul_left (2 * (4 * L + 2) + 1) (hs.valueCount ▸ hk))
  have hlen :
      (encTranslationState s).length =
        2 * (encList encNandGateCode s.1).length + 1 + (encList encWireValue s.2).length :=
    Cslib.Encoding.length_encProd _ _ _
  rw [hlen]
  nlinarith only [hgsMax, hvsMax]

private theorem input_arity_le_length (x : TranslationInput) :
    x.1 ≤ (encTranslationInput x).length := by
  change x.1 ≤ (encProd encUnary Boolean.encCode x).length
  rw [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem input_gateCount_le_length (x : TranslationInput) :
    x.2.1.length ≤ (encTranslationInput x).length := by
  have h := Cslib.Encoding.length_le_length_encList Boolean.encGate x.2.1
  change x.2.1.length ≤ (encProd encUnary Boolean.encCode x).length
  rw [Cslib.Encoding.length_encProd, show Boolean.encCode =
    encProd (encList Boolean.encGate) (encList encNat) from rfl, Cslib.Encoding.length_encProd]
  omega

private theorem translationState_time :
    ComputableInPolyTime (fun x : TranslationInput => translationState x.1 x.2.1)
      encTranslationInput encTranslationState := by
  have hpar := fst encUnary Boolean.encCode
  have hlist := (snd encUnary Boolean.encCode).fst'
  refine (foldlWith_spec (step := translateStep) hpar hlist (const ([], []))
    computableInPolyTime_translateStep
    (fun x consumed state => StateBound x.1 consumed.length state)
    (fun x => ?_) (fun x consumed state gate _ hs => ?_)
    (size := fun x => 256 * ((encTranslationInput x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 256 2 fun _ => le_rfl) (fun x consumed state hx hs => ?_)).1
  · exact ⟨by simp, rfl, by simp, by simp⟩
  · simpa only [List.length_append, List.length_singleton] using translateStep_bounded hs gate
  · exact encTranslationState_bound hs (input_arity_le_length x)
      (hx.length_le.trans (input_gateCount_le_length x))

private theorem translateCode_time :
    ComputableInPolyTime translateCode encTranslationInput encTranslationOutput := by
  exact computableInPolyTime_finishTranslation (fst encUnary Boolean.encCode) translationState_time
    (listGetD_binary 0 (snd encUnary Boolean.encCode).snd' (.const 0))

/-- Constant folding followed by NAND compilation has one uniform polynomial-time machine. -/
theorem computableInPolyTime_translate :
    ComputableInPolyTime
      (fun C : Σ m, Circuit Boolean.signature m 1 =>
        (translate C.2).map id (fun D => (⟨C.1, D⟩ : Σ m, Circuit nandSignature m 1)))
      (Boolean.encCircuit 1) (encSum encBool encNandCircuit) := by
  have hcode : ComputableInPolyTime (fun C : Σ m, Circuit Boolean.signature m 1 => (C.1, C.2.code))
      (Boolean.encCircuit 1) encTranslationInput := of_eq fun _ => rfl
  refine (translateCode_time.comp hcode).of_enc_eq fun C => ?_
  simp only [Function.comp_apply, translateCode_eq]
  cases translate C.2 <;> rfl

end LevelledHE.Lib.MainAlt

end
