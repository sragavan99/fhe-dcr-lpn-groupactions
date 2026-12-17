module

public import LevelledHE.Statements.lem_se_dec_circuit

/-! Toy checks of the padded decoder and its circuit wiring at `t = 20`, `ell = 6`, `N = 35`.
The arithmetic gadget itself is imported and its size can be large even at this width. -/

@[expose] public section

namespace LevelledHE.Sanity.SE

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

/-- The pair `(8,323)` has plaintext 11 under the exponent 5. -/
example : SE.IsPairPlaintext 35 5 (8, 323) 11 := by decide +kernel

example : (SE.pairDecList 20 6 35 (8, 323)).take 7 =
    [323, 1072, 134, 806, 386, 771, 316] := by decide +kernel

example : SE.pairDecList 20 6 35 (5, 1) = [1, 0, 0, 0, 0, 0, 0] ++ List.replicate 73 1 := by
  decide

/-- The inverse of 2 modulo 9 is 5. The list pads with ones before the squaring to 7. -/
example : SE.pairDecList 1 1 3 (2, 2) = [2, 5, 1, 1] ∧
    SE.pairDecList 1 1 3 (2, 2) ≠ [2, 5, 7, 4] := by decide +kernel

/-- Selector zero keeps the second component in the product. Selecting no entries gives one. -/
example : SE.decSE 20 6 35 (1, 386) (bitsOf 6 0) = true ∧
    dec 20 35 (SE.pairDecList 20 6 35 (1, 386)) (fun _ => false) = false := by decide

example : List.ofFn (SE.decSelector 20 6 (bitsOf 6 5)) =
    [true, true, false, true, false, false, false] ++ List.replicate 73 false := by decide

example : (SE.decSelectorWire 6 0).val = 7 ∧ (SE.decSelectorWire 6 3).val = 2 ∧
    (SE.decSelectorWire 6 7).val = 6 := by decide

/-- Reading the exponent most significant bit first changes this decryption. -/
example : SE.decSE 20 6 35 (8, 323) (bitsOf 6 5) = SE.bitX 35 5 (8, 323) ∧
    SE.decSE 20 6 35 (8, 323) (bitsOf 6 5) = true ∧
    SE.decSE 20 6 35 (8, 323) (bitsOf 6 40) = false := by decide +kernel

/-- The test gate reads selector zero and exponent bit two, at selector three. -/
def selectorProbe : NandCircuit (4 * 20) 1 :=
  Circuit.oneGate (σ := nandSignature) .nand ![0, 3]

example : (SE.restrictDecInputs 20 6 selectorProbe).eval (bitsOf 6 4) 0 = false ∧
    (SE.restrictDecInputs 20 6 selectorProbe).eval (bitsOf 6 0) 0 = true ∧
    (SE.restrictDecInputs 20 6 selectorProbe).size = 1 := by decide

example : selectorProbe.eval (bitsOf (4 * 20) 4) 0 = true := by decide

/-- A probe of a padded selector and the last original constant wire. -/
example :
    (SE.restrictDecInputs 20 6 (Circuit.oneGate (σ := nandSignature) .nand ![7, 81])).eval
      (bitsOf 6 63) 0 = true := by decide

def oneVoteBlock : List SE.Pair := List.replicate 16 (1, 1) ++ List.replicate 17 (8, 323)

def zeroVoteBlock : List SE.Pair := List.replicate 17 (1, 1) ++ List.replicate 16 (8, 323)

/-- The first majority uses its seventeenth true bit and the NAND uses both blocks. -/
example : SE.laneIdentFn 20 6 35 (oneVoteBlock ++ zeroVoteBlock) (List.ofFn (bitsOf 6 5)) = true ∧
    SE.laneIdentFn 20 6 35 (zeroVoteBlock ++ oneVoteBlock) (List.ofFn (bitsOf 6 5)) = false ∧
    SE.laneNandFn 20 6 35 (oneVoteBlock ++ zeroVoteBlock) (List.ofFn (bitsOf 6 5)) = true ∧
    SE.laneNandFn 20 6 35 (oneVoteBlock ++ oneVoteBlock) (List.ofFn (bitsOf 6 5)) = false := by
  decide +kernel

example : SE.encLaneCircuitInput (20, 6, 35, [(8, 323)]) =
    encProd encUnary (encProd encUnary (encProd encNat (encList (encProd encNat encNat))))
      (20, 6, 35, [(8, 323)]) := rfl

example : SE.encLaneCircuitInput (20, 6, 35, [(8, 323)]) ≠
    SE.encLaneCircuitInput (6, 20, 35, [(8, 323)]) := by decide

private theorem appendixDecoderGenerator : SE.appendixDecoder =
    Lib.Decoder.decoder Lib.Arith.adder (fun u => Lib.Arith.multiplier (Lib.Arith.adder u))
      Lib.Arith.comparator := by
  simp only [SE.appendixDecoder]

example : SE.appendixDecoder (20, 35, SE.pairDecList 20 6 35 (8, 323)) =
    Lib.Decoder.decoder Lib.Arith.adder (fun u => Lib.Arith.multiplier (Lib.Arith.adder u))
      Lib.Arith.comparator (20, 35, SE.pairDecList 20 6 35 (8, 323)) :=
  congrFun appendixDecoderGenerator _

private theorem appendixMajorityThreshold (k : Fin 2) :
    SE.appendixMajority.eval (fun i : Fin 33 => decide (i.val < 16 + k.val)) 0 =
      decide (17 ≤ 16 + k.val) := by
  simp only [SE.appendixMajority, NandCircuit.eval, Circuit.eval_comp]
  rw [Lib.Arith.add_tree_eval (Lib.Arith.adder 6) (Lib.Arith.adder_eval 6) _ _ _ _
    (fun i : Fin 33 => (decide (i.val < 16 + k.val)).toNat)
    (Lib.Arith.padded_zero_eval 33 6 _) ?_]
  · change (Lib.Arith.comparator (6, _)).eval (bitsOf 6 _) 0 = _
    rw [Lib.Arith.comparator_eval]
    all_goals
      revert k
      decide +kernel
  · intro i _
    funext j
    simp only [Circuit.eval_wiring]
    revert k i j
    decide +kernel

example : SE.appendixMajority.eval (fun i : Fin 33 => decide (i.val < 17)) 0 = true ∧
    SE.appendixMajority.eval (fun i : Fin 33 => decide (i.val < 16)) 0 = false :=
  ⟨appendixMajorityThreshold 1, appendixMajorityThreshold 0⟩

/-- The generated circuits' input counts can be checked without expanding their gate lists. -/
example : (SE.laneNandGen (20, 6, 35, oneVoteBlock ++ zeroVoteBlock)).inputs = 6 := rfl

example : (SE.laneIdentGen (20, 6, 35, oneVoteBlock)).inputs = 6 := rfl

example : (SE.laneNandGen (20, 6, 35, oneVoteBlock ++ zeroVoteBlock)).inputs ≠ 4 * 20 := by
  change 6 ≠ 4 * 20
  decide

/-- Part (b) certifies the concrete generators using the framed input and circuit encodings. -/
example (h : Statements.lem_se_dec_circuit) :
    ComputableInPolyTime SE.laneNandGen SE.encLaneCircuitInput encLeveledCircuit ∧
      ComputableInPolyTime SE.laneIdentGen SE.encLaneCircuitInput encLeveledCircuit :=
  ⟨h.2.nand_polyTime, h.2.ident_polyTime⟩

/-- The uniform generator specification preserves `ell` as the input count. -/
example (g i : SE.LaneCircuitGenerator) (h : SE.IsLaneCircuitGenerator g i)
    (lam : ℕ) (tests : SE.SetupTests lam) (N : ℕ)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams N) (cs : List SE.Pair)
    (hlen : cs.length = 66) (hrange : ∀ c ∈ cs, SE.PairInRange N c) :
    (g ((SE.params lam).t, (SE.params lam).ell, N, cs)).inputs = (SE.params lam).ell :=
  (h.nand_spec lam tests N hN cs hlen hrange).2.1

end LevelledHE.Sanity.SE

end
