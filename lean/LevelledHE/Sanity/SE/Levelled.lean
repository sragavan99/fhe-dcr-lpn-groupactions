module

public import LevelledHE.Defs.SE.SlotMachines
public import LevelledHE.Sanity.SE.PrimeSampler
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
import LevelledHE.Lib.Samplers.Retry

/-! Small instances for the words, KeyGen, levelization, lanes, voters and machine inputs. -/

@[expose] public section

namespace LevelledHE.SE.Sanity.Levelled

open Cslib Cslib.Circuits Cslib.Encoding Cslib.Probability
open LevelledHE.SE
open LevelledHE.Lib.Samplers (eval_cappedRun)
open Turing.MultiTapeTM hiding encBits

set_option maxRecDepth 4000

variable (P : PrimeSampler)

private def toy : SchemeParams where
  v := 2
  ell := 6
  t := 2
  y := 2
  Kstar := 6
  Plist := [3]
  T := 1
  y' := 3
  Rlist := [3]
  Gamma := 1
  H := 4
  Xi := 1
  A := 0
  W := fun _ => 1
  d := 1
  nu := 2

private def toyRows : List (Finset (Fin 6)) := [∅, {0}, {1}, {2}, {3}, {4}, {5}]

private theorem toyOrderAt (t : ℕ) :
    SE.dictionaryList ({toy with t := t} : SchemeParams).toTransitionParams = toyRows := by
  change P2.monomialDictionaryList 6 1 = toyRows
  have hset : P2.monomialDictionary 6 1 = toyRows.toFinset := by decide +kernel
  have hnd : toyRows.Nodup := by decide +kernel
  unfold P2.monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin 6) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin 6)) ≤ toLex (K.card, K.sort)) toyRows
  simp [toyRows, List.pairwise_cons, Prod.Lex.toLex_le_toLex]
  decide +kernel

private theorem toyOrder : SE.dictionaryList toy.toTransitionParams = toyRows := toyOrderAt 2

private def ordinary : EvalKey :=
  ⟨1, 5, 2, [2, 3, 4], [List.replicate 7 (1, 6), List.replicate 7 (4, 23)]⟩

private def toyData : LevelledKeyData := ⟨ordinary, [1, 2, 3]⟩

example : readEvalKey toy (evalKeyWord toy.t ordinary) = some ordinary := by decide +kernel

example : (evalKeyWord toy.t ordinary).length = evalKeyWidth toy ordinary.L := by decide +kernel

example : readEvalKey toy (evalKeyWord toy.t ordinary ++ [false]) = none := by decide +kernel

example : readEvalKey toy [true, true, true] = none := by decide +kernel

example : readEvalKey toy (evalKeyWord toy.t {ordinary with N := 9}) = none := by decide +kernel

example : (readEvalKey toy (evalKeyWord toy.t {ordinary with g := 27})).map EvalKey.g =
    some 2 := by decide +kernel

example : (toyData.words toy).pk = publicKeyWord 2 ⟨5, 2, 2⟩ ∧
    (toyData.words toy).evk = evalKeyWord 2 ordinary ∧
    (toyData.words toy).sk = secretKeyWord 2 6 5 3 ∧
    LevelledKeys.dummy = ⟨[false], [false], [false]⟩ := by decide +kernel

example : ordinary.layerTables toy 0 = ordinary.transitions ∧
    ordinary.layerTables toy 1 = [] := by decide +kernel

example : derivedInputs (laneTables toy ordinary.N ordinary.transitions).1 =
    List.replicate 6 (1, 11) := by
  simp only [derivedInputs, laneTables, TransitionData.toPublic, toyOrder]
  decide +kernel

example :
    (derivedInputs (π := toy.toTransitionParams)
      ⟨5, fun I => if (⟨0, by decide +kernel⟩ : Var toy.toTransitionParams) ∈ I
        then (1, 6) else (1, 1)⟩).take 2 =
      [(1, 11), (1, 1)] := by decide +kernel

private theorem sourceAndInnerTables :
    let tables := laneTables toy ordinary.N (ordinary.layerTables toy 0)
    tables.1.monomials ∅ = (1, 6) ∧ (tables.2 0).monomials ∅ = (4, 23) := by
  simp only [laneTables, TransitionData.toPublic, toyOrder]
  decide +kernel

private def wideToy : SchemeParams := { toy with t := 20 }

private def wideKey : EvalKey := ⟨0, 2 ^ 38 + 1, 7, [8], []⟩

example : readEvalKey wideToy (evalKeyWord wideToy.t wideKey) = some wideKey := by decide +kernel

private def answer (_ : SE.SamplerRequest) : StateM (List ℕ) (Option ℕ) :=
  fun tape => (tape.head?, tape.drop 1)

private def keyGenTape : List ℕ := [1, 2, 3] ++ List.range 14

private noncomputable def keyGenResult :=
  (OracleComp.interpret answer
    (drawLevelledKeyData {toy with t := 3} 1 35 (baseFromSeed 35 2))).run keyGenTape

-- Once the setup supplies the modulus and base, the same program consumes all three
-- exponents followed by 14 distinct row draws.
example : (keyGenResult.1.ek.L, keyGenResult.1.ek.N, keyGenResult.1.exponents) =
    (1, 35, [1, 2, 3]) ∧ keyGenResult.2 = [] := by
  simp only [keyGenResult, drawLevelledKeyData, drawTransition, sampleTable, toyOrderAt]
  decide +kernel

example :
    let g := baseFromSeed 35 2
    keyGenResult.1.ek.transitions.map (·.headD (0, 0)) =
      [encryptPair 35 g (publicPower 35 g 2) 1 0, encryptPair 35 g (publicPower 35 g 3) 1 7] := by
  simp only [keyGenResult, drawLevelledKeyData, drawTransition, sampleTable, toyOrderAt]
  decide +kernel

-- A failed first-stage draw gives no ordinary data before the exponent and table stage.
example (p : SchemeParams) (L : ℕ) (exhausts : P.run p.t = pure none) :
    keyGenAt P p L = pure none := by
  simp [keyGenAt, drawModulusAndBase, drawSetup, drawSetupSample, drawModulus,
    drawPrimePair, exhausts, distinctPrimePair, drawSetupSampleAt, DrawComp.run, cappedRun]

private theorem collidingPrimes (p : SchemeParams) (L z : ℕ)
    (both : P.run p.t = pure (some z)) :
    keyGenAt P p L = pure none := by
  simp [keyGenAt, drawModulusAndBase, drawSetup, drawSetupSample, drawModulus,
    drawPrimePair, both, distinctPrimePair, drawSetupSampleAt, DrawComp.run, cappedRun]

-- On the passing branch, two identical successful prime outputs yield all three dummy words.
example (lam L z : ℕ) (passes : paramsTestsPass lam = true)
    (both : P.run (params lam).t = pure (some z)) :
    SE.keyGen P lam L = pure LevelledKeys.dummy := by
  simp [SE.keyGen, passes, collidingPrimes P (params lam) L z both]

example :
    let p : SchemeParams := {toy with t := 3}
    (fun data => (data.map (LevelledKeyData.words p)).getD .dummy) <$>
      keyGenAt toyCollidingSampler p 1 = pure LevelledKeys.dummy := by
  dsimp only
  rw [collidingPrimes toyCollidingSampler {toy with t := 3} 1 5 (by rfl)]
  rfl

private theorem toySetupSupported : ∃ g, some (35, g) ∈ (drawModulusAndBase toySampler 3).eval.support := by
  obtain ⟨seed, hseed⟩ := (ProbComp.eval (SamplerRequest.unit 3 35).sampler.run).support_nonempty
  refine ⟨baseFromSeed 35 (seed.getD 1), ?_⟩
  rw [drawModulusAndBase, drawSetup, ProbComp.eval_map, ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨some (35, seed.getD 1), ?_, rfl⟩
  rw [PMF.mem_support_map_iff]
  refine ⟨some (35, seed), ?_, rfl⟩
  rw [drawSetupSample, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨some (5, 7), toyPairSupport (p := 5) (q := 7) (Or.inl rfl) (Or.inr rfl), ?_⟩
  have draw : drawSetupSampleAt 3 (some (5, 7)) =
      (fun seed => some (35, seed)) <$> OracleComp.query (SamplerRequest.unit 3 35) := rfl
  rw [draw, DrawComp.run, eval_cappedRun, OracleComp.evalWith_map, OracleComp.evalWith_query,
    PMF.mem_support_map_iff]
  exact ⟨seed, hseed, rfl⟩

-- Distinct outputs of the randomized sampler give supported ordinary data at depth zero.
example : ∃ data, some data ∈ (keyGenAt toySampler {toy with t := 3} 0).eval.support ∧
    data.ek.N = 35 := by
  let p : SchemeParams := {toy with t := 3}
  obtain ⟨g, hg⟩ := toySetupSupported
  let finish (x : ℕ) : LevelledKeyData := ⟨⟨0, 35, g, [publicPower 35 g x], []⟩, [x]⟩
  obtain ⟨x, hx⟩ := ((drawBits p.ell).run.eval).support_nonempty
  refine ⟨finish x, ?_, rfl⟩
  rw [keyGenAt, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨some (35, g), hg, ?_⟩
  change some (finish x) ∈ (ProbComp.eval (some <$> (drawLevelledKeyData p 0 35 g).run)).support
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨finish x, ?_, rfl⟩
  have stage : drawLevelledKeyData p 0 35 g = finish <$> drawBits p.ell := by rfl
  rw [stage, DrawComp.run, eval_cappedRun, OracleComp.evalWith_map, PMF.mem_support_map_iff]
  exact ⟨x, by simpa only [DrawComp.run, eval_cappedRun] using hx, rfl⟩

-- The colliding sampler has no supported ordinary data at the same length and depth.
example : ¬ ∃ data, some data ∈ (keyGenAt toyCollidingSampler {toy with t := 3} 0).eval.support := by
  rw [collidingPrimes toyCollidingSampler {toy with t := 3} 0 5 (by rfl)]
  simp

example (lam L : ℕ) (data : LevelledKeyData) :
    data.WellFormed P lam L ↔
      SetupTests lam ∧ some data ∈ (keyGenAt P (params lam) L).eval.support := by
  rfl

example (lam L : ℕ) (passes : paramsTestsPass lam = true) :
    keyGen P lam L =
      (fun data => (data.map (LevelledKeyData.words (params lam))).getD .dummy) <$>
        keyGenAt P (params lam) L := by
  simp [keyGen, passes]

example : (OracleComp.interpret answer (SE.selectLane [])).run [0] =
    ((1, 1), []) := by rfl

example : (OracleComp.interpret answer (SE.selectLane [(1, 1), (1, 11)])).run [1, 0] =
    ((1, 11), [0]) := by rfl

example : (OracleComp.interpret answer (SE.selectLane [(1, 1), (1, 11)])).run [0, 1] =
    ((1, 1), [1]) := by rfl

theorem selectsTwoOperandBatches :
    (OracleComp.interpret
      (fun (_ : SE.SamplerRequest) => fun tape : List ℕ => (tape.head?, tape.drop 1))
      (m := StateM (List ℕ)) (selectLaneInputs [[(1, 1), (1, 11)], [(1, 1), (1, 11)]])).run
      (List.replicate 33 0 ++ List.replicate 33 1 ++ [0]) =
      ([List.replicate 33 (1, 1), List.replicate 33 (1, 11)], [0]) := by rfl

example (lam N : ℕ) (tests : SetupTests lam)
    (modulus : IsKeyModulus (params lam).toTransitionParams N) (hN : 1 < N ^ 2) :
    let p := params lam
    let tables := List.replicate (p.Gamma + 1) (List.replicate p.J (0, 0))
    let operands := [List.replicate 2 (1, 1), List.replicate 4 (1, 1)]
    (⟨lam, N, tables, true, operands⟩ : LaneInput) ∈ LaneInvocationSupported := by
  refine ⟨tests, modulus, List.length_replicate, ?_, rfl, ?_⟩
  · intro table ht
    obtain rfl := List.eq_of_mem_replicate ht
    refine ⟨List.length_replicate, ?_⟩
    intro c hc
    obtain rfl := List.eq_of_mem_replicate hc
    exact ⟨by positivity, by positivity⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with hB | hB <;> subst B
    · refine ⟨⟨1, rfl⟩, ?_⟩
      intro c hc
      obtain rfl := List.eq_of_mem_replicate hc
      exact ⟨hN, hN⟩
    · refine ⟨⟨2, rfl⟩, ?_⟩
      intro c hc
      obtain rfl := List.eq_of_mem_replicate hc
      exact ⟨hN, hN⟩

example : laneCircuit 2 6 5 .nand [[(1, 1)], [(1, 11)]] =
    laneNandGen (2, 6, 5, [(1, 1), (1, 11)]) := by rfl

example : laneCircuit 2 6 5 .ident [[(1, 11)]] =
    laneIdentGen (2, 6, 5, [(1, 11)]) := by rfl

example (selected : List (List Pair)) :
    let (source, inner) := laneTables toy 5 ordinary.transitions
    laneWithSelections toy 5 inner (derivedInputs source) .ident selected =
      laneRun toy.toTransitionParams 1 inner (laneIdentGen (2, 6, 5, selected.flatten))
        (derivedInputs source) := by rfl

example (operands : List (List Pair)) :
    let (source, inner) := laneTables toy 5 ordinary.transitions
    laneWithInputs toy 5 inner (derivedInputs source) .ident operands = (do
      let selected ← selectLaneInputs operands
      laneWithSelections toy 5 inner (derivedInputs source) .ident selected) := by rfl

example (operands : List (List Pair)) :
    let (source, inner) := laneTables toy 5 ordinary.transitions
    laneFromTables toy 5 ordinary.transitions .ident operands =
      laneWithInputs toy 5 inner (derivedInputs source) .ident operands := by rfl

example (i : ℕ) (operands : List (List Pair)) :
    lane toy ordinary i .ident operands =
      laneFromTables toy 5 (ordinary.layerTables toy i) .ident operands := by rfl

example (operands : List (List Pair)) :
    lane toy ordinary 0 .ident operands = (do
      let picks ← selectLaneInputs operands
      laneRun toy.toTransitionParams 1 (laneTables toy 5 ordinary.transitions).2
        (laneIdentGen (2, 6, 5, picks.flatten))
        (derivedInputs (laneTables toy 5 ordinary.transitions).1)) := by rfl

private def coneCircuit : SchemeCircuit 1 :=
  let p0 : Program schemeSignature 1 1 :=
    .gate .empty ⟨.const true, Fin.elim0⟩
  let p1 := p0.gate ⟨.ident, fun _ => .input 0⟩
  let p2 := p1.gate ⟨.nand, fun i => if i = 0 then .input 0 else .gate 0⟩
  let p3 := p2.gate ⟨.ident, fun _ => .gate 2⟩
  let p4 := p3.gate ⟨.nand, fun i => if i = 0 then .input 0 else .gate 3⟩
  ⟨p4, fun _ => .gate 4⟩

example : schemeDepth coneCircuit = 3 ∧ SE.layerOf coneCircuit (.gate ⟨0, by decide +kernel⟩) = 0 := by decide +kernel

example : (.gate ⟨1, by decide +kernel⟩ : Wire 1 coneCircuit.size) ∉ keptWires coneCircuit := by decide +kernel

example : SE.topConsumer coneCircuit (.input 0) = 3 := by decide +kernel

example : isNode coneCircuit 5 (.input 0) 1 = true ∧
    isNode coneCircuit 5 (.input 0) 2 = true ∧ isNode coneCircuit 5 (.input 0) 3 = false := by decide +kernel

example : isNode coneCircuit 5 (SE.outWire coneCircuit) 5 = true ∧
    isNode coneCircuit 5 (.gate ⟨1, by decide +kernel⟩) 1 = false := by decide +kernel

example : SE.operandWires coneCircuit (SE.outWire coneCircuit) 3 = [.input 0, .gate ⟨3, by decide +kernel⟩] ∧
    SE.operandWires coneCircuit (SE.outWire coneCircuit) 4 = [SE.outWire coneCircuit] := by decide +kernel

example : SE.nodeType coneCircuit (SE.outWire coneCircuit) 3 = .nand ∧
    SE.nodeType coneCircuit (SE.outWire coneCircuit) 4 = .ident := by decide +kernel

example : (SE.wireList coneCircuit).map (fun
    | .input i => (false, i.val)
    | .gate i => (true, i.val)) =
    [(false, 0), (true, 0), (true, 1), (true, 2), (true, 3), (true, 4)] := by decide +kernel

private def earlyOutput : SchemeCircuit 0 :=
  let p : Program schemeSignature 0 1 := .gate .empty ⟨.const true, Fin.elim0⟩
  ⟨p.gate ⟨.const false, Fin.elim0⟩, fun _ => .gate 0⟩

example : SE.outWire earlyOutput = .gate ⟨0, by decide +kernel⟩ := by rfl

example : SE.wireValue coneCircuit (fun _ => true) (SE.outWire coneCircuit) = true ∧
    SE.laneCount 2 toy 5 coneCircuit (SE.outWire coneCircuit) 5 = 2 ∧
    SE.laneCount 2 toy 5 coneCircuit (SE.outWire coneCircuit) 3 = 65536 := by decide +kernel

example : readInputPair 2 5 ([] : List Bool) = (1, 1) ∧
    readInputPair 2 5 (pairWord 2 (1, 11) ++ [true]) = (1, 11) ∧
    readInputPair 2 5 (pairWord 2 (26, 11)) = (1, 1) := by decide +kernel

example : initialBundles toy 5 coneCircuit [] (.gate ⟨0, by decide +kernel⟩) = [(1, 11)] ∧
    initialBundles toy 5 coneCircuit [] (.gate ⟨1, by decide +kernel⟩) = [] := by decide +kernel

private def constCircuit : SchemeCircuit 0 :=
  ⟨.gate .empty ⟨.const true, Fin.elim0⟩, fun _ => .gate 0⟩

private def constantNandCircuit : SchemeCircuit 0 :=
  let init : Program schemeSignature 0 2 :=
    .gate constCircuit.program ⟨.const false, Fin.elim0⟩
  ⟨init.gate ⟨.nand, Wire.gate⟩, fun _ => .gate 2⟩

example : schemeDepth constCircuit = 0 ∧ schemeDepth constantNandCircuit = 1 := by
  decide +kernel

private def constantChainCircuit : SchemeCircuit 1 :=
  let constant : Program schemeSignature 1 1 := .gate .empty ⟨.const true, Fin.elim0⟩
  let delayed := constant.gate ⟨.ident, fun _ => .input 0⟩
  ⟨delayed.gate ⟨.nand, Wire.gate⟩, fun _ => .gate 2⟩

-- The true constant starts as a singleton, crosses one identity, and feeds the layer-two NAND.
example :
    let C := constantChainCircuit
    let c : Wire 1 C.size := .gate ⟨0, by decide +kernel⟩
    schemeDepth C = 2 ∧ initialBundles toy 5 C [] c = [(1, 11)] ∧
      isNode C 2 c 1 = true ∧ SE.nodeType C c 1 = .ident ∧ SE.operandWires C c 1 = [c] ∧
      SE.operandWires C (SE.outWire C) 2 = [c, .gate ⟨1, by decide +kernel⟩] ∧
      isNode C 2 c 2 = false := by
  decide +kernel

private def noTables := evalKeyWord toy.t ⟨0, 5, 2, [3], []⟩

private def bitOne := pairWord 2 (1, 11)

private def finalSecret := secretKeyWord 2 6 5 0

private def identityCircuit : SchemeCircuit 1 :=
  ⟨.gate .empty ⟨.ident, fun _ => .input 0⟩, fun _ => .gate 0⟩

example :
    nodeBundle 2 toy ordinary identityCircuit 0
      (initialBundles toy 5 identityCircuit [bitOne]) (SE.outWire identityCircuit) =
      ([0, 1] : List ℕ).mapM (fun _ => lane toy ordinary 0 .ident [[(1, 11)]]) := by rfl

example : evalHistory 2 toy ordinary constCircuit [] 0 =
    pure [initialBundles toy 5 constCircuit []] := by rfl

example :
    (fun history => history.length) <$>
        evalHistory 2 toy {ordinary with L := 0} constCircuit [] 1 = pure 2 := by rfl

example :
    (fun history => (history.headD (fun _ => [])) (SE.outWire constCircuit)) <$>
        evalHistory 2 toy {ordinary with L := 0} constCircuit [] 1 = pure [] := by rfl

example :
    (OracleComp.interpret (m := Id) (fun _ => none)
      (evalLayer 2 toy {ordinary with L := 0} constCircuit 0 (fun _ => []))) (SE.outWire constCircuit) =
      [] := by rfl

example :
    (fun B => B (SE.outWire identityCircuit)) <$>
      evalLayer 2 toy ordinary identityCircuit 0 (fun _ => [(1, 11)]) =
    nodeBundle 2 toy ordinary identityCircuit 0 (fun _ => [(1, 11)]) (SE.outWire identityCircuit) := by
  have wires : SE.wireList identityCircuit = [.input 0, SE.outWire identityCircuit] := by rfl
  have input : isNode identityCircuit ordinary.L (.input 0) 1 = false := by decide +kernel
  have output : isNode identityCircuit ordinary.L (SE.outWire identityCircuit) 1 = true := by
    decide +kernel
  simp [evalLayer, wires, input, output, List.mapM_cons]
  change id <$> nodeBundle 2 toy ordinary identityCircuit 0 (fun _ => [(1, 11)])
    (SE.outWire identityCircuit) = _
  simp

example : levelledEvalAt 2 toy noTables ⟨0, constCircuit⟩ [] =
    pure (bitOne ++ bitOne) := by rfl

example : levelledEvalAt 2 toy noTables ⟨1, coneCircuit⟩ [bitOne] =
    pure (List.replicate 32 false) := by rfl

example : levelledEvalAt 2 toy [false] ⟨0, constCircuit⟩ [] =
    pure (List.replicate 32 false) := by rfl

example : levelledDecAt toy finalSecret (bitOne ++ bitOne) = true ∧
    levelledDecAt toy finalSecret bitOne = false ∧
    levelledDecAt toy finalSecret (bitOne ++ bitOne ++ [false]) = false := by decide +kernel

example : levelledDecAt toy finalSecret (bitOne ++ pairWord 2 (0, 11)) = false := by decide +kernel

private theorem correctZero : CorrectLane 5 0 (1, 1) false :=
  ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩

private theorem badZero : ¬ CorrectLane 5 0 (0, 1) false := by
  rintro ⟨⟨μ, h⟩, _⟩
  exact (by decide +kernel : ¬ PairUnit 5 (0, 1)) h.1

example : ¬ CorrectLane 5 0 (1, 1) true := by
  intro h
  exact (by decide +kernel : SE.bitX 5 0 (1, 1) ≠ true) h.2

example : ¬ ValidLane 5 0 (1, 2) := by
  rintro ⟨μ, h⟩
  have hlt := h.2.1
  interval_cases μ <;> revert h <;> decide +kernel

example : SE.GoodBundle 5 0 (List.replicate 7 (1, 1) ++ [(0, 1)]) false := by
  norm_num [SE.GoodBundle, LaneVotes.IsGood, LaneVotes.correctCount, correctZero, badZero]

example : ¬ SE.GoodBundle 5 0 (List.replicate 6 (1, 1) ++ [(0, 1), (0, 1)]) false := by
  norm_num [SE.GoodBundle, LaneVotes.IsGood, LaneVotes.correctCount, correctZero, badZero]

example : SE.keyGen P 1 0 = pure LevelledKeys.clear ∧ levelledDec 1 [] [] = false := by
  constructor <;> rfl

example : SE.levelledView P 1 0 true = pure ([], [], [true]) := by rfl

example : levelledEval 1 [] ⟨0, constCircuit⟩ [] = pure [true] := by rfl

example : levelledSecretWidth 1 = 1 ∧ levelledCiphertextWidth 1 = 1 ∧
    levelledPrefixWidth 1 = 1 := by decide +kernel

example : (levelledPublicWord (bitOne, noTables)).length =
    2 * bitOne.length + 1 + noTables.length := by decide +kernel

example : levelledPublicWord (bitOne, noTables) = delimit bitOne ++ noTables := by rfl

example : levelledRawKeyGenWord P 1 3 = pure (levelledPublicWord ([], []), []) := by rfl

example (lam L : ℕ) :
    levelledRawKeyGenWord P lam L =
      (fun keys => (levelledPublicWord (keys.pk, keys.evk), keys.sk)) <$>
        keyGen P lam L := by rfl

example (lam : ℕ) (pk evk : List Bool) (b : Bool) :
    levelledRawEncWord lam (delimit pk ++ evk) b = (freshEnc lam pk b).run := by
  simp [levelledRawEncWord]

example : levelledKeyGenWord P 1 3 = pure (levelledPublicWord ([], []), [false]) := by rfl

example (lam L : ℕ) :
    levelledKeyGenWord P lam L =
      (fun keys => (keys.1, LevelledHE.Lib.Main.padWord (levelledSecretWidth lam) keys.2)) <$>
        levelledRawKeyGenWord P lam (2 * L) := by rfl

example (lam : ℕ) (passes : paramsTestsPass lam = true) :
    levelledSecretWidth lam = 1 + 4 * (params lam).t + (params lam).ell ∧
    levelledCiphertextWidth lam = 8 * (params lam).t * (params lam).nu ∧
    levelledPrefixWidth lam = 8 * (params lam).t := by
  simp [levelledSecretWidth, levelledCiphertextWidth, levelledPrefixWidth, passes]

example : levelledEncWord 1 (levelledPublicWord ([], [])) true = pure [true] := by rfl

example (lam pk b) : levelledEncWord lam pk b =
    LevelledHE.Lib.Main.padWord (levelledCiphertextWidth lam) <$> levelledRawEncWord lam pk b := by
  simp only [levelledEncWord]

example (lam : ℕ) (pk evk : List Bool) (C : Σ m, Circuit Boolean.signature m 1)
    (cs : List (List Bool)) :
    (levelledScheme P).evaluate lam (levelledPublicWord (pk, evk)) C cs =
      SE.DrawComp.run (levelledEval lam evk ⟨C.1, schemeOfBoolean C.2⟩
        (cs.map (List.take (levelledPrefixWidth lam)))) := by
  simp [levelledScheme, levelledPublicWord]

example :
    let width := 8 * toy.t * toy.nu
    let word := LevelledHE.Lib.Main.padWord width bitOne
    word.length = width ∧ readInputPair toy.t 5 (word.take (8 * toy.t)) = (1, 11) := by
  decide +kernel

example : (levelledScheme P).decrypt 1 [] [true, false] = true := by rfl

example (lam L : ℕ) (pk : List Bool) (b : Bool) :
    (levelledScheme P).keyGen lam L = levelledKeyGenWord P lam L ∧
    (levelledScheme P).encrypt lam pk b = levelledEncWord lam pk b := by
  exact ⟨rfl, rfl⟩

example : levelledCorrectnessError P 1 0 ⟨0, constCircuit⟩ Fin.elim0 = pure false := by rfl

example (lam L : ℕ) (μ : Fin 1 → Bool) :
    levelledCorrectnessError P lam L ⟨1, identityCircuit⟩ μ = (do
      let keys ← keyGen P lam L
      DrawComp.run do
        let cs ← ([0] : List (Fin 1)).mapM fun i => freshEnc lam keys.pk (μ i)
        let output ← levelledEval lam keys.evk ⟨1, identityCircuit⟩ cs
        pure (levelledDec lam keys.sk output != μ 0)) := by rfl

private theorem keyGenClearLaw (L : ℕ) :
    ProbComp.eval (SE.keyGen P 1 L) = PMF.pure LevelledKeys.clear := by rfl

example : (1, [], true) ∈ LevelledEncSupported P 0 :=
  ⟨.clear, by simp [keyGenClearLaw], rfl⟩

example : (1, [], [true, false]) ∈ LevelledDecSupported P 0 :=
  ⟨.clear, by simp [keyGenClearLaw], rfl⟩

example : (1, [true], true) ∉ LevelledEncSupported P 0 ∧
    (1, [true], [true]) ∉ LevelledDecSupported P 0 := by
  constructor <;> simp [LevelledEncSupported, LevelledDecSupported, keyGenClearLaw, LevelledKeys.clear]

example (lam L : ℕ) (key : List Bool) (b : Bool) (c : List Bool) :
    ((lam, key, b) ∈ LevelledEncSupported P L ↔
      ∃ keys ∈ (keyGen P lam L).eval.support, keys.pk = key) ∧
    ((lam, key, c) ∈ LevelledDecSupported P L ↔
      ∃ keys ∈ (keyGen P lam L).eval.support, keys.sk = key) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

example : (1, [], ⟨0, constCircuit⟩, []) ∈ LevelledEvalSupported P 0 :=
  ⟨.clear, by simp [keyGenClearLaw], rfl, Nat.le_refl 0, by simp⟩

example : (1, [], ⟨1, identityCircuit⟩, [[true]]) ∈ LevelledEvalSupported P 0 :=
  ⟨.clear, by simp [keyGenClearLaw], rfl, Nat.le_refl 1, by decide +kernel⟩

example : (1, [], ⟨1, identityCircuit⟩, []) ∈ LevelledEvalSupported P 1 :=
  ⟨.clear, by simp [keyGenClearLaw], rfl, Nat.zero_le 1, by simp⟩

example : (1, [], ⟨0, constCircuit⟩, [[true]]) ∉ LevelledEvalSupported P 0 := by
  rintro ⟨_, _, _, hlen, _⟩
  exact (by decide +kernel : ¬ ([[true]] : List (List Bool)).length ≤ 0) hlen

example :
    let p := paramTableAtV 0
    p.testsPass = false ∧ p.t = 0 ∧ p.J = 1 ∧ p.Rlist = [] ∧ p.W = [] ∧
      primeLogTables 0 = [] := by decide +kernel

example : ((primeLogTables 1).headD (0, 0, [])).1 = 67 ∧
    (((primeLogTables 1).headD (0, 0, [])).2.2).headD 1 = 0 := by decide +kernel

example (p : Polynomial ℕ) :
    ParamTableTimed p ↔ DetTimedOn encUnary encSEParamTable paramTableAtV
      (fun _ : Unit => Set.univ) (fun _ v => p.eval v) := by rfl

example :
    laneComputation ⟨2, 5, ordinary.transitions, false, [[(1, 11)]]⟩ =
      (laneFromTables (params 2) 5 ordinary.transitions .ident [[(1, 11)]]).run := by rfl

example (lam L : ℕ) (word : List Bool) (key : EvalKey) (i : ℕ) (tests : SetupTests lam)
    (readKey : readEvalKey (params lam) word = some key) (depth : key.L = L) (hi : i < L)
    (c : Pair) (hc : PairInRange key.N c) :
    (⟨lam, key.N, key.layerTables (params lam) i, false, [[c]]⟩ : LaneInput) ∈ LaneSupported L :=
  ⟨tests, ⟨word, key, i, readKey, depth, hi, rfl, rfl⟩, rfl, by
    intro B hB
    simp only [List.mem_singleton] at hB
    subst B
    exact ⟨Or.inl rfl, by simpa using hc⟩⟩

example (p : Polynomial ℕ) (h : LevelledEfficiencyBounds P p) :
    (∀ lam L keys, keys ∈ (keyGen P lam L).eval.support →
      keys.evk.length ≤ (L + 1) * p.eval lam) ∧
    (∀ lam evk C cs, levelledEval lam evk C cs = levelledEval lam evk C
      (cs.map (List.take (levelledPrefixWidth lam)))) := by
  rcases h with ⟨_, _, width, _, _, _, _, prefixLaw⟩
  exact ⟨width, prefixLaw⟩

example :
    encLevelledKeys ⟨[true], [false, true], [false]⟩ =
      (encProd encBits (encProd encBits encBits)) ([true], [false, true], [false]) ∧
    encLevelledEncInput (2, [true], false) = Cslib.Crypto.encKeyedInput encBool (2, [true], false) ∧
    encLevelledDecInput (2, [true], [false]) = Cslib.Crypto.encKeyedInput encBits (2, [true], [false]) ∧
    encLevelledEvalInput (2, [true], ⟨0, constCircuit⟩, [[false]]) =
      encProd encUnary (encProd encBits (encProd encSchemeCircuit (encList encBits)))
        (2, [true], ⟨0, constCircuit⟩, [[false]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl

example (p : ParamTable) :
    (encSEParamTable p)[1]? = some p.testsPass ∧
    encPrimeLogTables [(3, 2, [0, 1])] =
      encList (encProd encNat (encProd encNat (encList encNat))) [(3, 2, [0, 1])] := by
  exact ⟨rfl, rfl⟩

example (p : ParamTable) : undelimit (dropDelimited (encSEParamTable p)) = encNat p.v := by
  change undelimit (dropDelimited (delimit (encBool p.testsPass) ++
    (delimit (encNat p.v) ++ _))) = _
  simp

example :
    encSEPair (5, 11) = encProd encNat encNat (5, 11) ∧
    encPairLists [[(1, 11)]] = encList (encList (encProd encNat encNat)) [[(1, 11)]] ∧
    encSELaneInput ⟨2, 5, [[(1, 6)]], false, [[(1, 11)]]⟩ =
      encProd encUnary (encProd encNat (encProd encPairLists (encProd encBool encPairLists)))
        (2, 5, [[(1, 6)]], false, [[(1, 11)]]) := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

private def readRequest : ReadInput := ⟨1, 5, (1, 1), 3, 3⟩

example : ¬ SE.ReadDrawnSupported readRequest := by
  intro h
  exact (by decide +kernel : ¬ SE.SetupTests 1) h.1

example (a : ReadInput) (h : ReadSupported (a, [1, 2])) :
    a.P ∈ (params a.lam).Plist.toFinset ∧ a.r ∈ (params a.lam).Rlist.toFinset ∧
    2 = (params a.lam).ell ∧ 2 < a.r :=
  ⟨h.1.2.2.2.1, h.1.2.2.2.2, h.2.1, h.2.2 2 (by simp)⟩

example (a : ReadInput) (coins : List ℕ) :
    let π := (params a.lam).toTransitionParams
    readComputation (a, coins) = readCoefficients π a (readCoinsOf π a.r coins) ∧
    readDrawn a = (readCoefficients π a <$> drawReadCoins π a.r).run := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

example : readCoefficients toy.toTransitionParams readRequest
    (SE.readCoinsOf toy.toTransitionParams 3 [0, 1, 2, 0, 1, 2]) = List.replicate 7 0 := by
  have weights : SE.checksumWeights toy.toTransitionParams 5 (1, 1) 3 = fun _ => 0 := by
    funext i
    fin_cases i <;> decide +kernel
  change readCoefficients toy.toTransitionParams ⟨1, 5, (1, 1), 3, 3⟩ _ = _
  have liftZero :
      SE.liftedRead 3 (fun _ => 0) (SE.readCoinsOf toy.toTransitionParams 3 [0, 1, 2, 0, 1, 2]) =
        0 := by simp [SE.liftedRead, LevelledHE.liftCoeff]
  unfold readCoefficients
  rw [weights]
  dsimp only
  rw [liftZero]
  simp [toy, SchemeParams.toTransitionParams]
  decide +kernel


example : (SE.readCoinsOf toy.toTransitionParams 3 [5, 1] ⟨0, by decide +kernel⟩).val = 2 ∧
    (SE.readCoinsOf toy.toTransitionParams 3 [5, 1] ⟨2, by decide +kernel⟩).val = 0 := by decide +kernel

example : ¬ SE.DecCoinsInRange toy.toTransitionParams [0] := by
  intro h
  have count : (decCoinKeys toy.toTransitionParams).length = 6 := by
    simp [decCoinKeys, toy, SchemeParams.toTransitionParams]
  have hlength := h.1
  rw [count] at hlength
  exact (by decide +kernel : ([0] : List ℕ).length ≠ 6) hlength

private def valueParams : TransitionParams :=
  {toy.toTransitionParams with T := 1, R := {5}, W := fun _ => 4}

private def valueRows : List (Finset (Var valueParams)) := toyRows

private def valueFirst : Var valueParams := ⟨0, by decide +kernel⟩

/-- The decryption polynomial has distinct values at the empty point and the first singleton. -/
private theorem dictionaryPointValues :
    let values := decPolyValues valueParams ⟨0, 5, (6, 1)⟩
      (SE.zeroDecCoins valueParams)
    values.length = 7 ∧ values.take 2 = [0, -8] := by
  have hEmpty : SE.decPolyValue (π := valueParams) ⟨5, fun _ => (1, 1)⟩ (6, 1)
      (SE.zeroDecCoins valueParams) (indicatorPoint ∅) = 0 := by
    decide +kernel
  have hSingleton : SE.decPolyValue (π := valueParams) ⟨5, fun _ => (1, 1)⟩ (6, 1)
      (SE.zeroDecCoins valueParams) (indicatorPoint {valueFirst}) = -8 := by
    decide +kernel
  dsimp only
  unfold decPolyValues
  rw [show SE.dictionaryList valueParams = valueRows from toyOrder]
  dsimp only
  constructor
  · rfl
  · have points : valueRows.take 2 = [∅, {valueFirst}] := by rfl
    rw [← List.map_take, points]
    simp only [List.map_cons, List.map_nil, hEmpty, hSingleton]

example (a : DecPolyInput) (coins : List ℕ) :
    let π := (params a.lam).toTransitionParams
    decPolyComputation (a, coins) = decPolyValues π a (SE.decCoinsOf π coins) ∧
    decPolyDrawn a = (decPolyValues π a <$> drawDecCoins π).run := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

example (a : DecPolyInput) (coins : List ℕ) (h : DecPolySupported (a, coins)) :
    IsKeyModulus (params a.lam).toTransitionParams a.N ∧ PairInRange a.N a.pair ∧
    coins.length = (decCoinKeys (params a.lam).toTransitionParams).length :=
  ⟨h.1.2.1, h.1.2.2, h.2.1⟩

example (π : TransitionParams) (coins : List ℕ) (h : DecCoinsInRange π coins)
    (j : ℕ) (hj : j < (decCoinKeys π).length) :
    coins.getD j 0 < ((decCoinKeys π)[j]'hj).2.1 :=
  h.2 j hj

private def slot : SlotInput := ⟨0, ⟨5, [(1, 6)]⟩, .const true⟩

private def constantParams : TransitionParams := {toy.toTransitionParams with d := 0}

private theorem constantDict : SE.dictionary constantParams = {∅} := by decide +kernel

private theorem constantOrder : SE.dictionaryList constantParams = [∅] := by
  change P2.monomialDictionaryList 6 0 = [∅]
  have h : P2.monomialDictionary 6 0 = {∅} := constantDict
  unfold P2.monomialDictionaryList
  rw [h, Finset.sort_singleton]

example :
    let π := constantParams
    let coins : SE.SlotCoins π := fun _ => SE.zeroDecCoins π
    slotExponent (slot.table.toPublic π) slot.gate coins ∅ = 2 ∧
      slotResult π slot coins = ([1 / 2], (1, 11)) := by
  simp only [slotExponent, slotResult, SE.slotOutput, SE.evalMonomials, SE.slotCoeff,
    constantDict, Finset.mem_singleton, LevelledHE.mobiusCoeff,
    Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero,
    one_mul, SE.slotPsi, slot, TransitionData.toPublic, constantOrder]
  norm_num [LevelledHE.roundDown, LevelledHE.res]
  decide +kernel

example (a : SlotInput) (leftTape rightTape : List ℕ) :
    let π := (params a.lam).toTransitionParams
    slotComputation (a, leftTape, rightTape) =
      slotResult π a ![SE.decCoinsOf π leftTape, SE.decCoinsOf π rightTape] := by rfl

example (lam : ℕ) (table : TransitionData) :
    let a : SlotInput := ⟨lam, table, .nand (1, 1) (1, 6)⟩
    let π := (params lam).toTransitionParams
    slotDrawn a = (slotResult π a <$> drawSlotCoins π (.nand 0 0)).run := by rfl

example (lam : ℕ) (table : TransitionData)
    (h : SlotDrawnSupported ⟨lam, table, .const true⟩) :
    SlotSupported (⟨lam, table, .const true⟩, [], []) ∧
    ¬ SlotSupported (⟨lam, table, .const true⟩, [0], []) := by
  exact ⟨⟨h, rfl, rfl⟩, fun extra => by cases extra.2.1⟩

example (a : SlotInput) (h : SlotDrawnSupported a) :
    a.table.monomials.length = (params a.lam).J ∧
    (∀ c ∈ a.table.monomials, PairInRange a.table.N c) ∧ a.gate.OperandsInRange a.table.N :=
  h.2.2

example : SlotGate.OperandsInRange 5 (.nand (1, 1) (1, 6)) ∧
    ¬ SlotGate.OperandsInRange 5 (.nand (1, 1) (1, 26)) := by
  norm_num [SlotGate.OperandsInRange, PairInRange]

example :
    encSEReadInput ⟨3, 5, (1, 6), 3, 7⟩ =
      encProd encUnary (encProd encNat (encProd encSEPair (encProd encNat encNat)))
        (3, 5, (1, 6), 3, 7) ∧
    encSEDecPolyInput ⟨3, 5, (1, 6)⟩ =
      encProd encUnary (encProd encNat encSEPair) (3, 5, (1, 6)) ∧
    encSETransitionData slot.table = (encProd encNat (encList encSEPair)) (5, [(1, 6)]) ∧
    encSESlotInput {slot with lam := 3} = encProd encUnary (encProd encSETransitionData encSESlotGate)
      (3, slot.table, .const true) ∧
    encSECoins [0, 2] = encList encNat [0, 2] ∧
    encSESlotOutput ([1 / 2], (1, 11)) = encProd (encList encRat) encSEPair ([1 / 2], (1, 11)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

example : encSESlotGate (.id (1, 6)) = true :: false :: encSEPair (1, 6) := by rfl

end LevelledHE.SE.Sanity.Levelled

end
