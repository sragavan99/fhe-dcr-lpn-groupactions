module

public import LevelledHE.Lib.SESecurity.SimulatorPair
public import LevelledHE.Lib.SESecurity.SimulatorLayout
import LevelledHE.Lib.SECycle.ExactView

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability Cslib.Circuits SE

namespace SimulatorContext

def pairs (S : SimulatorContext) (a : S.Input) : List Pair :=
  S.positions.zipIdx.map fun (pos, i) => S.pair pos i a

theorem power_count (S : SimulatorContext) (a : S.Input) : (S.powers a).length = S.p.M S.L := by
  simp only [powers, List.length_map, List.length_range]

theorem position_count (S : SimulatorContext) : S.positions.length = S.p.U S.L :=
  length_chainPositions _ _

theorem pair_count (S : SimulatorContext) (a : S.Input) : (S.pairs a).length = S.p.U S.L := by
  simp only [pairs, List.length_map, List.length_zipIdx, S.position_count]

theorem U_pos (S : SimulatorContext) : 0 < S.p.U S.L := S.j_pos.trans S.j_le

theorem M_pos (S : SimulatorContext) : 0 < S.p.M S.L := by unfold SE.SchemeParams.M; omega

private theorem power_head (S : SimulatorContext) (a : S.Input) :
    (S.powers a).headD 0 = S.power 0 a := by
  rw [List.headD_eq_getD]
  exact S.powers_getD 0 a S.M_pos

private theorem pairs_head (S : SimulatorContext) (a : S.Input) :
    (S.pairs a).headD (0, 0) = S.pair .challenge 0 a := by
  simp only [pairs, positions, chainPositions, List.zipIdx_cons, List.map_cons, List.headD_cons]

private theorem zipIdxPow (S : SimulatorContext) (a : S.Input) :
    ((S.exponents a).zipIdx.map fun (x, i) =>
      if i = S.targetKey then a.field 2 else publicPower a.modulus (a.field 1) x) =
      S.powers a := by
  unfold exponents powers
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zipIdx, List.length_range]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, power]

theorem simulate_eq_assembled (S : SimulatorContext) (a : S.Input) :
    simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
      a.word (List.ofFn a.tape) =
      encLevelledView (levelledViewWidth S.p S.L)
        (assembleChainView S.p S.L a.modulus (a.field 1) (S.powers a) (S.pairs a)) := by
  let pairsUsing (powers : List ℕ) := S.positions.zipIdx.map fun (pos, i) =>
    if i + 1 = S.j then
      (a.field 3, ((a.field 4 : ZMod (a.modulus ^ 2)) *
        (1 + (a.modulus : ZMod (a.modulus ^ 2))) ^ S.plaintext pos a).val)
    else if i + 1 < S.j then
      encryptPair a.modulus (a.field 1) (powers.getD pos.keyIndex 0) (S.plaintext pos a)
        (S.drawRange i 0 (a.modulus ^ 2) a)
    else seddhRandomPairAt a.modulus (a.field 1)
      (S.drawRange i 0 (a.modulus ^ 2) a) (S.drawRange i 1 (a.modulus ^ 2) a)
      (S.drawRange i 2 a.modulus a)
  let rawPowers := (S.exponents a).zipIdx.map fun (x, i) =>
    if i = S.targetKey then a.field 2 else publicPower a.modulus (a.field 1) x
  have hRun : simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
      a.word (List.ofFn a.tape) =
      encLevelledView (levelledViewWidth S.p S.L)
        (assembleChainView S.p S.L a.modulus (a.field 1) rawPowers (pairsUsing rawPowers)) := by
    simp only [simulateChainStep, pairsUsing, rawPowers, plaintext, drawRange, rangeOffset,
      List.drop_drop]
    rfl
  have hPairs : pairsUsing (S.powers a) = S.pairs a := by
    unfold pairsUsing pairs
    apply List.map_congr_left
    rintro ⟨pos, i⟩ hi
    obtain ⟨hIndex, hPos⟩ := List.mem_zipIdx' hi
    have hp : pos ∈ S.positions := hPos ▸ List.getElem_mem hIndex
    have hK := keyIndex_lt_of_mem_chainPositions S.M_pos hp
    simp only [pair, S.powers_getD _ _ hK]
  exact hRun.trans (congrArg (fun ps => encLevelledView (levelledViewWidth S.p S.L)
      (assembleChainView S.p S.L a.modulus (a.field 1) ps (pairsUsing ps))) (S.zipIdxPow a) |>.trans
    (congrArg (fun qs => encLevelledView (levelledViewWidth S.p S.L)
      (assembleChainView S.p S.L a.modulus (a.field 1) (S.powers a) qs)) hPairs))

theorem simulate_eq_linear (S : SimulatorContext) (a : S.Input) :
    simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
      a.word (List.ofFn a.tape) =
      linearChainWord S.p S.L a.modulus (a.field 1) (S.powers a) (S.pairs a) := by
  rw [S.simulate_eq_assembled, encLevelledView_assembleChainView_eq_linear _ _ _ _ _ _
    (S.power_count a) (S.pair_count a)]

private def outputField (S : SimulatorContext) (i : Fin 5) :
    S.Output (fun a => writeBits (4 * S.p.t) (a.field i)) (4 * S.p.t) 0 :=
  OutputBlock.emit ((ChainInput.fieldBlock S.p S.L i).sliceLow S.q_le_w)

private def outputPower (S : SimulatorContext) (i : ℕ) (hi : i < S.p.M S.L) :
    S.Output (fun a => writeBits (4 * S.p.t) (S.power i a)) (4 * S.p.t) (216 * S.w ^ 3) :=
  OutputBlock.emit ((S.powerWord i hi).sliceLow S.q_le_w)

private def outputPowers (S : SimulatorContext) :
    S.Output (fun a => (S.powers a).flatMap (writeBits (4 * S.p.t)))
      (S.p.M S.L * (4 * S.p.t)) (S.p.M S.L * (216 * S.w ^ 3)) := by
  let is := (List.range (S.p.M S.L)).attach
  let blocks (i : {i // i ∈ List.range (S.p.M S.L)}) := S.outputPower i.val (List.mem_range.mp i.prop)
  let result := OutputBlock.concat is (fun i a => writeBits (4 * S.p.t) (S.power i.val a)) blocks
  have hVal (a : S.Input) :
      (is.flatMap fun i => writeBits (4 * S.p.t) (S.power i.val a)) =
        (S.powers a).flatMap (writeBits (4 * S.p.t)) := by
    unfold powers
    simp only [is, List.flatMap_map]
    conv_rhs => rw [← List.attach_map_subtype_val (List.range (S.p.M S.L)), List.flatMap_map]
  simpa only [is, List.length_attach, List.length_range] using result.changeValue hVal

private noncomputable def outputTables (S : SimulatorContext) :
    S.Output (fun a => (S.pairs a).tail.flatMap (pairWord S.p.t))
      ((S.p.U S.L - 1) * (8 * S.p.t)) ((S.p.U S.L - 1) * (2048 * S.w ^ 3)) := by
  let is := S.positions.zipIdx.tail
  let blocks (i : {i // i ∈ is}) : S.Output
      (fun a => pairWord S.p.t (S.pair i.val.1 i.val.2 a)) (8 * S.p.t) (2048 * S.w ^ 3) := by
    obtain ⟨⟨pos, idx⟩, hi⟩ := i
    have h : (pos, idx) ∈ S.positions.zipIdx := List.mem_of_mem_tail hi
    obtain ⟨hIndex, hPos⟩ := List.mem_zipIdx' h
    exact S.pairOutput pos idx (hPos ▸ List.getElem_mem hIndex) (S.position_count ▸ hIndex)
  let result := OutputBlock.concat is.attach (fun i a => pairWord S.p.t (S.pair i.val.1 i.val.2 a)) blocks
  have hVal (a : S.Input) :
      (is.attach.flatMap fun i => pairWord S.p.t (S.pair i.val.1 i.val.2 a)) =
        (S.pairs a).tail.flatMap (pairWord S.p.t) := by
    unfold pairs
    rw [← List.map_tail, List.flatMap_map]
    change _ = is.flatMap fun i => pairWord S.p.t (S.pair i.1 i.2 a)
    conv_rhs => rw [← List.attach_map_subtype_val is, List.flatMap_map]
  simpa only [is, List.length_attach, List.length_tail, List.length_zipIdx, S.position_count] using
    result.changeValue hVal

private noncomputable def outputChallenge (S : SimulatorContext) :
    S.Output (fun a => pairWord S.p.t ((S.pairs a).headD (0, 0))) (8 * S.p.t) (2048 * S.w ^ 3) :=
  (S.pairOutput .challenge 0 (by simp [positions, chainPositions]) S.U_pos).changeValue
    (fun a => by rw [pairs_head])

/-- Serialize the public key, evaluation key and challenge in the same order
as the padded view, with the exact arithmetic simulator on every designated input. -/
@[no_expose] noncomputable def output (S : SimulatorContext) :
    S.Output (fun a => simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
      a.word (List.ofFn a.tape)) (levelledViewWidth S.p S.L) (2048 * (1 + S.p.M S.L + S.p.U S.L) * S.w ^ 3) := by
  let flag := OutputBlock.const (ChainInput.wires (p := S.p) (L := S.L)) [true]
  let header := OutputBlock.const (ChainInput.wires (p := S.p) (L := S.L)) ([true] ++ List.replicate S.L true ++ [false])
  let Ng := (S.outputField 0).append (S.outputField 1)
  let pk := (flag.append Ng).append (S.outputPower 0 S.M_pos)
  let ek := ((header.append Ng).append S.outputPowers).append S.outputTables
  let result := (pk.append ek).append S.outputChallenge
  have hWidth :
      ((([true] : List Bool).length + (4 * S.p.t + 4 * S.p.t)) + 4 * S.p.t) +
        (((([true] ++ List.replicate S.L true ++ [false]).length + (4 * S.p.t + 4 * S.p.t)) +
          S.p.M S.L * (4 * S.p.t)) + ((S.p.U S.L - 1) * (8 * S.p.t))) +
        8 * S.p.t = levelledViewWidth S.p S.L := by
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate,
      levelledViewWidth, evalKeyWidth, SE.SchemeParams.U, Nat.add_comm 1, Nat.add_sub_cancel,
      Nat.mul_comm (S.p.M S.L) (4 * S.p.t), Nat.mul_comm ((S.p.M S.L - 1) * S.p.J) (8 * S.p.t),
      Nat.mul_assoc (8 * S.p.t)]
    omega
  let compiled := (result.changeWidth hWidth).changeValue
    (g := fun a => simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
      a.word (List.ofFn a.tape)) (fun a => by
    rw [S.simulate_eq_linear]
    simp only [linearChainWord, publicKeyWord, publicResiduesWord, ChainInput.modulus, power_head,
      List.cons_append, List.nil_append, List.append_assoc])
  refine ⟨compiled.circuit, compiled.size_le.trans ?_, compiled.evaluate⟩
  have hPow : S.p.M S.L * (216 * S.w ^ 3) ≤ S.p.M S.L * (2048 * S.w ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  have hN : 216 * S.w ^ 3 ≤ 2048 * S.w ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hTail : (S.p.U S.L - 1) * (2048 * S.w ^ 3) + 2048 * S.w ^ 3 =
      S.p.U S.L * (2048 * S.w ^ 3) := by
    rw [← Nat.succ_mul]
    exact congrArg (· * (2048 * S.w ^ 3)) (Nat.sub_add_cancel S.U_pos)
  simp only [Nat.zero_add, Nat.add_zero]
  rw [show 2048 * (1 + S.p.M S.L + S.p.U S.L) * S.w ^ 3 =
      2048 * S.w ^ 3 + S.p.M S.L * (2048 * S.w ^ 3) + S.p.U S.L * (2048 * S.w ^ 3) by ring]
  omega

end SimulatorContext

set_option maxHeartbeats 2000000 in
/-- The NAND simulator realizes the frozen simulator on the two DDH supports.
The gate bound leaves space for expansion to the De Morgan basis and tape fixing. -/
theorem exists_supported_chain_step (P : PrimeSampler) (lam L j : ℕ) (b : Bool)
    (ht : SE.SetupTests lam) (htP : (SE.params lam).t ∈ P.lengths)
    (hj : 1 ≤ j) (hj' : j ≤ (SE.params lam).U L) :
    let p := SE.params lam
    let n := 20 * p.t
    let c := chainStepCoinCount p L
    ∃ Sim : NandCircuit (n + c) (levelledViewWidth p L),
      n + c + 2 * Sim.size + 4 ≤ simulatorGateBudget p L ∧
      ∀ word ∈ (seddhReal P seT p.ell).support ∪ (seddhRandom P seT p.ell).support,
        ∀ tape : Fin c → Bool,
          List.ofFn (Sim.eval (Fin.append (fun i => word.getD i.val false) tape)) =
            simulateChainStep p L j b (SE.dictionaryList p.toTransitionParams) word (List.ofFn tape) := by
  dsimp only
  let p := SE.params lam
  have htpos : 0 < p.t := by
    change 0 < (SE.params lam).t
    have h := ht.t_ge
    omega
  have hell : p.ell ≤ 4 * p.t := by
    change (SE.params lam).ell ≤ 4 * (SE.params lam).t
    have h := ht.arity_le
    omega
  let S : SimulatorContext := ⟨p, L, j, b, htpos, hell, hj, hj'⟩
  let C := S.output
  refine ⟨C.circuit, ?_, ?_⟩
  · have hGate : C.circuit.size ≤ 2048 * (1 + p.M L + p.U L) * S.w ^ 3 := C.size_le
    let w := S.w
    let k := 1 + p.M L + p.U L
    have hw : 0 < w := S.w_pos
    have htw : p.t ≤ w := S.t_le_w
    have h1w : 1 ≤ w := hw
    have hw2 := S.w_le_w_sq
    have hw3 := S.w_sq_le_cube
    have hw5 : w ^ 3 ≤ w ^ 5 := Nat.pow_le_pow_right hw (by decide)
    have hEll : p.ell ≤ w := S.ell_le_w
    have hCoins₁ := Nat.mul_le_mul (Nat.sub_le (p.M L) 1) hEll
    have hCoins₂ := Nat.mul_le_mul (Nat.sub_le (p.U L) 1) (Nat.mul_le_mul_right w (Nat.pow_le_pow_left htw 2))
    have hk : 1 ≤ k := by dsimp only [k]; omega
    have hwk : w ^ 3 ≤ k * w ^ 3 := Nat.le_mul_of_pos_left _ hk
    have hkw : k * w ^ 3 ≤ k * w ^ 5 := Nat.mul_le_mul_left _ hw5
    have hM : p.M L * w ≤ k * w ^ 3 := Nat.mul_le_mul (by dsimp only [k]; omega) (hw2.trans hw3)
    have hU : p.U L * (w ^ 2 * w) ≤ k * w ^ 3 := by
      rw [← pow_succ]
      exact Nat.mul_le_mul_right _ (by dsimp only [k]; omega)
    unfold simulatorGateBudget chainStepCoinCount cappedRangeCoinCount
    change 20 * p.t + ((p.M L - 1) * p.ell + 3 * (p.U L - 1) * (p.t ^ 2 * w)) +
      2 * C.circuit.size + 4 ≤ 2 ^ 30 * k * w ^ 5
    norm_num
    nlinarith only [hGate, hCoins₁, hCoins₂, hM, hU, hwk, hkw, htw, hw2, hw3, h1w]
  · intro word hWord tape
    have htEntry : seT p.ell = p.t := SECycle.params_seT_of_tests ht
    have hDom : seT p.ell ∈ P.lengths := htEntry ▸ htP
    have hLen : word.length = 20 * p.t := by rw [← htEntry]; exact length_of_mem_seddhSupport hWord
    obtain ⟨hN, _, hRes⟩ := ddhFields_bounds hDom hWord
    rw [htEntry] at hN hRes
    let a : S.Input := ⟨word, hLen, tape, hN, hRes⟩
    exact C.evaluate a

end LevelledHE.Lib.SESecurity

end
