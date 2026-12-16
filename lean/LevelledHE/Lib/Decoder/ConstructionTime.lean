module

public import LevelledHE.Lib.Decoder.Construction
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Uniform running time of the decoder generator

Widths and enumeration indices use unary words. Public coefficients,
thresholds and wire references use binary words. The output certificates
account for all gates and outputs of each composed circuit.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNandCode := Circuit.encCode encNandOp

private theorem wiring_code_of_indices {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}
    {sel : (a : α) → Fin (k a) → Fin (n a)}
    (hk : ComputableInPolyTime k enc encUnary)
    {idx : α × ℕ → ℕ} (hi : ComputableInPolyTime idx (encProd enc encUnary) encNat)
    (hsel : ∀ a (i : Fin (k a)), (sel a i).val = idx (a, i)) :
    ComputableInPolyTime (fun a => (Circuit.wiring nandSignature (sel a)).code) enc encNandCode := by
  have hp : ComputableInPolyTime (fun p : Σ a, Fin (k a) => (p.1, p.2.val))
      (Circuit.encWithFinUnary enc k) (encProd enc encUnary) :=
    of_eq fun _ => rfl
  exact Circuit.computableInPolyTime_code_wiring hk
    ((hi.comp hp).of_enc_eq fun q => congrArg encNat (hsel q.1 q.2))

private theorem constantWord_code_polytime {α : Type} {enc : α ↪ List Bool}
    {m u v : α → ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => (constantWord (m a) (u a) (v a)).code) enc encNandCode := by
  unfold constantWord
  have hp := fst enc encUnary
  have hj := snd enc encUnary
  have hms := hm.comp hp
  have hus := hu.comp hp
  have hbit := binary_testBit (hv.comp hp) hj
  refine wiring_code_of_indices (unary_add' hu (const 2))
    (unary_to_binary.comp (ite_decide (unary_lt' hj hus)
      (unary_add' hms (bool_toUnary.comp hbit)) (unary_add' hms (unary_sub' hj hus)))) ?_
  intro a j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply, Fin.addCases_left, constantWire, Fin.val_natAdd, Fin.val_castAdd, ite_eq_left i.isLt]
    cases (v a).testBit i <;> rfl
  · have hi : ¬ u a + (i : ℕ) < u a := by omega
    simp only [Function.comp_apply, Fin.addCases_right, Fin.val_natAdd, ite_eq_right hi, Nat.add_sub_cancel_left]

private theorem weightedWord_code_polytime {α : Type} {enc : α ↪ List Bool}
    {m u v : α → ℕ} {i : (a : α) → Fin (m a)}
    (hm : ComputableInPolyTime m enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encNat) (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    ComputableInPolyTime (fun a => (weightedWord (m a) (u a) (i a) (v a)).code)
      enc encNandCode := by
  unfold weightedWord
  have hp := fst enc encUnary
  have hj := snd enc encUnary
  have hms := hm.comp hp
  have hus := hu.comp hp
  refine wiring_code_of_indices (unary_add' hu (const 2))
    (unary_to_binary.comp (ite_decide (unary_lt' hj hus)
      (ite (binary_testBit (hv.comp hp) hj) (hi.comp hp) hms)
      (unary_add' hms (unary_sub' hj hus)))) ?_
  intro a j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Function.comp_apply, Fin.addCases_left, Fin.val_castAdd, ite_eq_left j.isLt]
    split_ifs <;> simp [constantWire]
  · have hj : ¬ u a + (j : ℕ) < u a := by omega
    simp only [Function.comp_apply, Fin.addCases_right, Fin.val_natAdd, ite_eq_right hj, Nat.add_sub_cancel_left]

private theorem selectedWord_code_polytime {α : Type} {enc : α ↪ List Bool}
    {m u v : α → ℕ} {i : (a : α) → Fin (m a)}
    (hm : ComputableInPolyTime m enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encNat) (hi : ComputableInPolyTime (fun a => (i a).val) enc encUnary) :
    ComputableInPolyTime (fun a => (selectedWord (m a) (u a) (i a) (v a)).code)
      enc encNandCode := by
  have hinputCount := unary_add' hm (const 2)
  have hinputCountBin := unary_to_binary.comp hinputCount
  unfold selectedWord
  apply Circuit.computableInPolyTime_code_comp hinputCountBin
  · have hp := fst enc encUnary
    have hj := snd enc encUnary
    have hms := hm.comp hp
    have hus := hu.comp hp
    have hzero : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = 0))
        (encProd enc encUnary) encBool :=
      (unary_le.comp (hj.prod (const 0))).of_enc_eq fun p => by simp
    refine wiring_code_of_indices (unary_add' hu (const 2))
      (unary_to_binary.comp (ite_decide (unary_lt' hj hus)
        (ite_decide hzero
          (ite (binary_testBit (hv.comp hp) (const 0)) (unary_add' hms (const 1))
            (unary_add' hms (const 2)))
          (ite (binary_testBit (hv.comp hp) hj) (hi.comp hp) hms))
        (unary_add' hms (unary_sub' hj hus)))) ?_
    intro a j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.addCases_left, Fin.val_castAdd, ite_eq_left j.isLt]
      split_ifs <;> simp [constantWire]
    · have hj : ¬ u a + (j : ℕ) < u a := by omega
      simp only [Function.comp_apply, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd, ite_eq_right hj, Nat.add_sub_cancel_left]
  · apply Circuit.computableInPolyTime_code_append hinputCountBin
      (Circuit.computableInPolyTime_code_id hinputCount)
    apply Circuit.computableInPolyTime_code_comp hinputCountBin (const notGate.code)
    exact wiring_code_of_indices (const 1)
      (unary_to_binary.comp (hi.comp (fst enc encUnary))) (fun _ _ => rfl)

private theorem wordInputs_code_polytime {α : Type} {enc : α ↪ List Bool} {u : α → ℕ}
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun a => (Circuit.wiring nandSignature (wordInputs (u a))).code)
      enc encNandCode := by
  have hp := fst enc encUnary
  have hj := snd enc encUnary
  have hus := hu.comp hp
  have hsum := unary_add' hus hus
  refine wiring_code_of_indices (unary_add' (unary_add' hu hu) (const 2))
    (unary_to_binary.comp (ite_decide (unary_lt' hj hus) hj
      (ite_decide (unary_lt' hj hsum)
        (unary_add' (unary_add' hus (const 2)) (unary_sub' hj hus))
        (unary_sub' hj hus)))) ?_
  intro a j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, wordInputs, Fin.addCases_left, Fin.val_castAdd, ite_eq_left j.isLt]
    · have h₁ : ¬ u a + (j : ℕ) < u a := by omega
      have h₂ : u a + (j : ℕ) < u a + u a := Nat.add_lt_add_left j.isLt _
      simp only [Function.comp_apply, wordInputs, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
        Fin.val_natAdd, ite_eq_right h₁, ite_eq_left h₂, Nat.add_sub_cancel_left]
  · have h₁ : ¬ u a + u a + (j : ℕ) < u a := by omega
    have h₂ : ¬ u a + u a + (j : ℕ) < u a + u a := by omega
    simp only [Function.comp_apply, wordInputs, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
      ite_eq_right h₁, ite_eq_right h₂]
    omega

private theorem packedOp_code_polytime {α : Type} {enc : α ↪ List Bool} {u : α → ℕ}
    {C : (a : α) → NandCircuit (u a + u a) (u a)}
    (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime (fun a => (C a).code) enc encNandCode) :
    ComputableInPolyTime (fun a => (packedOp (C a)).code) enc encNandCode := by
  have hw := unary_add' hu (const 2)
  have hn := unary_to_binary.comp (unary_add' hw hw)
  unfold packedOp
  apply Circuit.computableInPolyTime_code_append hn
  · exact Circuit.computableInPolyTime_code_comp hn hc (wordInputs_code_polytime hu)
  · exact wiring_code_of_indices (const 2)
      (unary_to_binary.comp (unary_add' (hu.comp (fst enc encUnary)) (snd enc encUnary)))
      (fun _ _ => rfl)

private theorem lowAdder_code_polytime {α : Type} {enc : α ↪ List Bool} {u : α → ℕ}
    {C : (a : α) → NandCircuit (u a + u a) (u a + 1)}
    (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime (fun a => (C a).code) enc encNandCode) :
    ComputableInPolyTime (fun a => (lowAdder (C a)).code) enc encNandCode := by
  have hn := unary_to_binary.comp (unary_add' (unary_add' hu hu) (const 2))
  unfold lowAdder
  apply Circuit.computableInPolyTime_code_comp hn _ hc
  exact wiring_code_of_indices hu (unary_to_binary.comp (snd enc encUnary)) (fun _ _ => rfl)

private theorem paramΛ_polytime {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => paramΛ (t a)) enc encUnary :=
  unary_add' (unary_mul' (const 16) ((unary_pow 2).comp ht)) (const 1)

private theorem reductionWidth_polytime {α : Type} {enc : α ↪ List Bool} {t : α → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => reductionWidth (t a)) enc encUnary :=
  unary_add' (unary_mul' (const 4) ht) ((unary_clog_const 2).comp (paramΛ_polytime ht))

private abbrev DecoderInput := ℕ × ℕ × List ℕ

private theorem t_polytime :
    ComputableInPolyTime (fun p : DecoderInput => p.1) encDecoderInput encUnary :=
  fst encUnary (encProd encNat (encList encNat))

private theorem realArity_polytime :
    ComputableInPolyTime (fun p : DecoderInput => 4 * p.1) encDecoderInput encUnary :=
  unary_mul' (const 4) t_polytime

private theorem modulus_polytime :
    ComputableInPolyTime (fun p : DecoderInput => p.2.1) encDecoderInput encNat :=
  (snd encUnary (encProd encNat (encList encNat))).fst'

private theorem decList_polytime :
    ComputableInPolyTime (fun p : DecoderInput => p.2.2) encDecoderInput (encList encNat) :=
  (snd encUnary (encProd encNat (encList encNat))).snd'

private theorem adder_code_polytime (adder : AdderFamily)
    (hadd : ComputableInPolyTime
      (fun u => (⟨u + 1, u + u + 2, adder u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti) :
    ComputableInPolyTime (fun u => (adder u).code) encUnary encNandCode := by
  have hraw : ComputableInPolyTime (fun u => (u + 1, u + u + 2, (adder u).code))
      encUnary (encProd encUnary (encProd encUnary encNandCode)) :=
    hadd.of_enc_eq fun _ => rfl
  exact hraw.snd'.snd'

private theorem multiplier_code_polytime (mult : MultiplierFamily)
    (hmul : ComputableInPolyTime
      (fun u => (⟨u, u + u + 2, mult u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti) :
    ComputableInPolyTime (fun u => (mult u).code) encUnary encNandCode := by
  have hraw : ComputableInPolyTime (fun u => (u, u + u + 2, (mult u).code))
      encUnary (encProd encUnary (encProd encUnary encNandCode)) :=
    hmul.of_enc_eq fun _ => rfl
  exact hraw.snd'.snd'

private theorem cmp_code_polytime (cmp : ComparisonFamily)
    (hcmp : ComputableInPolyTime
      (fun p => (⟨p.1 + 2, cmp p⟩ : Σ n, Circuit nandSignature n 1))
      (encProd encUnary encNat) encNandCircuit) :
    ComputableInPolyTime (fun p => (cmp p).code) (encProd encUnary encNat) encNandCode := by
  have hraw : ComputableInPolyTime (fun p => (p.1 + 2, (cmp p).code))
      (encProd encUnary encNat) (encProd encUnary encNandCode) :=
    hcmp.of_enc_eq fun _ => rfl
  exact hraw.snd'

private theorem selected_leaf_code_polytime :
    ComputableInPolyTime
      (fun q : Σ p : DecoderInput, Fin (4 * p.1) =>
        (selectedWord (4 * q.1.1) (paramΛ q.1.1) q.2 (q.1.2.2.getD q.2 0)).code)
      (Circuit.encWithFinUnary encDecoderInput (fun p => 4 * p.1)) encNandCode := by
  have hself := id' (encIn := Circuit.encWithFinUnary encDecoderInput (fun p => 4 * p.1))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst hself
  have hi := Circuit.computableInPolyTime_withFinUnary_val hself
  have hval := listGetDWithInput (decList_polytime.comp hp) hi 0
  exact selectedWord_code_polytime (realArity_polytime.comp hp)
    (paramΛ_polytime (t_polytime.comp hp)) hval hi

private theorem productCircuit_code_polytime (mult : MultiplierFamily)
    (h : ComputableInPolyTime (fun u => (mult u).code) encUnary encNandCode) :
    ComputableInPolyTime (fun p : DecoderInput => (productCircuit mult p.1 p.2.2).code)
      encDecoderInput encNandCode := by
  have hL := paramΛ_polytime t_polytime
  have hn := unary_to_binary.comp (unary_add' realArity_polytime (const 2))
  unfold productCircuit
  apply Circuit.computableInPolyTime_code_balanced hn
    (packedOp_code_polytime hL (h.comp hL))
    (constantWord_code_polytime realArity_polytime hL (const 1))
  simpa only [List.map_ofFn, Function.comp_def] using
    Circuit.computableInPolyTime_ofFn_unary realArity_polytime selected_leaf_code_polytime

private theorem weighted_leaf_code_polytime :
    ComputableInPolyTime
      (fun q : Σ p : DecoderInput, Fin (paramΛ p.1) =>
        (weightedWord (paramΛ q.1.1) (reductionWidth q.1.1) q.2
          (residueWeight q.1.2.1 q.2)).code)
      (Circuit.encWithFinUnary encDecoderInput (fun p => paramΛ p.1)) encNandCode := by
  have hself := id' (encIn := Circuit.encWithFinUnary encDecoderInput (fun p => paramΛ p.1))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst hself
  have hi := Circuit.computableInPolyTime_withFinUnary_val hself
  have hsq := binary_pow' (modulus_polytime.comp hp) (const 2)
  have hv := binary_mod' (binary_two_pow.comp hi) hsq
  exact weightedWord_code_polytime (paramΛ_polytime (t_polytime.comp hp))
    (reductionWidth_polytime (t_polytime.comp hp)) hv hi

private theorem reductionCircuit_code_polytime (adder : AdderFamily)
    (h : ComputableInPolyTime (fun u => (adder u).code) encUnary encNandCode) :
    ComputableInPolyTime (fun p : DecoderInput => (reductionCircuit adder p.1 p.2.1).code)
      encDecoderInput encNandCode := by
  have hL := paramΛ_polytime t_polytime
  have hu := reductionWidth_polytime t_polytime
  have hn := unary_to_binary.comp (unary_add' hL (const 2))
  unfold reductionCircuit
  apply Circuit.computableInPolyTime_code_balanced hn
    (packedOp_code_polytime hu (lowAdder_code_polytime hu (h.comp hu)))
    (constantWord_code_polytime hL hu (const 0))
  simpa only [List.map_ofFn, Function.comp_def] using
    Circuit.computableInPolyTime_ofFn_unary hL weighted_leaf_code_polytime

private theorem interval_leaf_code_polytime (cmp : ComparisonFamily)
    (hcmp : ComputableInPolyTime (fun p => (cmp p).code) (encProd encUnary encNat) encNandCode) :
    ComputableInPolyTime
      (fun q : Σ p : DecoderInput, Fin (paramΛ p.1) =>
        (intervalCircuit cmp (reductionWidth q.1.1) q.1.2.1 q.2).code)
      (Circuit.encWithFinUnary encDecoderInput (fun p => paramΛ p.1)) encNandCode := by
  have hself := id' (encIn := Circuit.encWithFinUnary encDecoderInput (fun p => paramΛ p.1))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst hself
  have hz := Circuit.computableInPolyTime_withFinUnary_val_binary hself
  have hN := modulus_polytime.comp hp
  have hu := reductionWidth_polytime (t_polytime.comp hp)
  have hn := unary_to_binary.comp (unary_add' hu (const 2))
  have hsq := binary_pow' hN (const 2)
  have hOffset := binary_mul' hz hsq
  have hLow := binary_add' hOffset (binary_add' (const 1)
    (binary_mul' hN (binary_div' (binary_add' hN (const 3)) (const 4))))
  have hUpper := binary_add' hOffset (binary_add' (const 2)
    (binary_mul' hN (binary_div' (binary_mul' (const 3) hN) (const 4))))
  unfold intervalCircuit
  apply Circuit.computableInPolyTime_code_comp hn (const andNotGate.code)
  exact Circuit.computableInPolyTime_code_append hn
    (hcmp.comp (hu.prod hLow)) (hcmp.comp (hu.prod hUpper))

private theorem testCircuit_code_polytime (cmp : ComparisonFamily)
    (h : ComputableInPolyTime (fun p => (cmp p).code) (encProd encUnary encNat) encNandCode) :
    ComputableInPolyTime (fun p : DecoderInput => (testCircuit cmp p.1 p.2.1).code)
      encDecoderInput encNandCode := by
  have hu := reductionWidth_polytime t_polytime
  have hn := unary_to_binary.comp (unary_add' hu (const 2))
  unfold testCircuit
  apply Circuit.computableInPolyTime_code_balanced hn (const orGate.code)
  · exact wiring_code_of_indices (const 1)
      (unary_to_binary.comp (hu.comp (fst encDecoderInput encUnary))) (fun _ _ => by
        simp [constantWire])
  · simpa only [List.map_ofFn, Function.comp_def] using
      Circuit.computableInPolyTime_ofFn_unary (paramΛ_polytime t_polytime)
        (interval_leaf_code_polytime cmp h)

/-- The decoder's typed circuit code is generated in polynomial time on all
encoded inputs by the construction of its four stages. -/
theorem decoder_polytime
    {adder : AdderFamily} {cmp : ComparisonFamily} {mult : MultiplierFamily}
    (hadd : ComputableInPolyTime
      (fun u => (⟨u + 1, u + u + 2, adder u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti)
    (hcmp : ComputableInPolyTime
      (fun p => (⟨p.1 + 2, cmp p⟩ : Σ n, Circuit nandSignature n 1))
      (encProd encUnary encNat) encNandCircuit)
    (hmul : ComputableInPolyTime
      (fun u => (⟨u, u + u + 2, mult u⟩ : Σ k, Σ n, Circuit nandSignature n k))
      encUnary encNandCircuitMulti) :
    ComputableInPolyTime
      (fun p => (⟨4 * p.1 + 2, decoder adder mult cmp p⟩ : Σ n, Circuit nandSignature n 1))
      encDecoderInput encNandCircuit := by
  have hn := unary_add' realArity_polytime (const 2)
  have hnbin := unary_to_binary.comp hn
  have hprod := productCircuit_code_polytime mult (multiplier_code_polytime mult hmul)
  have hred := reductionCircuit_code_polytime adder (adder_code_polytime adder hadd)
  have htest := testCircuit_code_polytime cmp (cmp_code_polytime cmp hcmp)
  have h : ComputableInPolyTime (fun p => (decoder adder mult cmp p).code)
      encDecoderInput encNandCode := by
    unfold decoder
    exact Circuit.computableInPolyTime_code_comp hnbin htest
      (Circuit.computableInPolyTime_code_comp hnbin hred hprod)
  exact (hn.prod h).of_enc_eq fun _ => rfl

end LevelledHE.Lib.Decoder

end
