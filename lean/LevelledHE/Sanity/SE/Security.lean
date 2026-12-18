module

public import LevelledHE.Defs.SE.ChainSimulator
import LevelledHE.Sanity.Adversary
import LevelledHE.Sanity.SE.PrimeSampler

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

set_option maxRecDepth 4096

private def securityToy : SchemeParams where
  v := 3
  ell := 6
  t := 20
  y := 2
  Kstar := 4
  Plist := [3]
  T := 1
  y' := 3
  Rlist := [3]
  Gamma := 0
  H := 1
  Xi := 1
  A := 0
  W := fun _ => 1
  d := 1
  nu := 1

private def toyDictionary : List (Finset (Fin 6)) := [∅, {0}, {1}, {2}, {3}, {4}, {5}]

private def exactHybridToy : SchemeParams := { securityToy with t := 2, ell := 1, d := 0 }

example : (chainPositions 2 3).take 5 =
    [.challenge, .table 0 0, .table 0 1, .table 1 0, .table 1 1] := by decide

example : (chainPositions 2 3).map ChainPosition.keyIndex = [0, 1, 1, 2, 2] := by decide

-- The first singleton reads bit zero from the source. The following singleton reads bit one.
example : ChainPosition.plaintext toyDictionary 35 true [2, 5] (.table 0 1) = 0 ∧
    ChainPosition.plaintext toyDictionary 35 true [2, 5] (.table 0 2) = 1 := by decide +kernel

private def nextToyDraw : StateM (List ℕ) ℕ := do
  let values ← get
  set values.tail
  pure (values.headD 0)

private def toyCappedOrder : LevelledView × List ℕ :=
  (sampleChain securityToy 1 8 true toyDictionary 35 324 nextToyDraw (fun _ => nextToyDraw)).run
    [2, 5, 1, 2, 3, 4, 5, 6, 7, 8, 9]

-- Every pair consumes its own draw, including neighboring rows under the same public power.
example : toyCappedOrder.2 = [9] := by decide +kernel

example : pairOfWord 20 toyCappedOrder.1.2.2 = (324, 46) ∧
    pairOfWord 20 (toyCappedOrder.1.2.1.drop 323) = (851, 786) ∧
    pairOfWord 20 (toyCappedOrder.1.2.1.drop 483) = (99, 99) := by decide +kernel

example : toyCappedOrder.1.1 = publicKeyWord 20 ⟨35, 324, 851⟩ ∧
    (encLevelledView (levelledViewWidth securityToy 1) toyCappedOrder.1).length = 1844 := by decide +kernel

example : levelledViewWidth securityToy 0 = 643 ∧
    encLevelledView (levelledViewWidth securityToy 0) ([false], [false], List.replicate 160 false) =
      List.replicate 643 false := by decide +kernel

-- With no retained pairs, both bits use the independent replacement draws.
example : (sampleChain (m := Id) securityToy 0 0 false toyDictionary 35 324 2 (fun _ => 1)).run =
    (sampleChain (m := Id) securityToy 0 0 true toyDictionary 35 324 2 (fun _ => 1)).run := by decide +kernel

example : (sampleChain (m := Id) securityToy 0 1 false toyDictionary 35 324 2 (fun _ => 1)).run ≠
    (sampleChain (m := Id) securityToy 0 1 true toyDictionary 35 324 2 (fun _ => 1)).run := by decide +kernel

private def toySuffix : LevelledView × List ℕ :=
  (sampleChain securityToy 1 1 false toyDictionary 35 324 nextToyDraw (fun _ => nextToyDraw)).run
    ([2, 5, 1, 2, 3, 4, 5, 6, 7] ++ List.replicate 15 0 ++ [9])

-- Each replacement consumes three separate draws, and its neighbors have different values.
example : toySuffix.2 = [9] ∧ pairOfWord 20 (toySuffix.1.2.1.drop 323) = (851, 484) ∧
    pairOfWord 20 (toySuffix.1.2.1.drop 483) = (949, 246) := by decide +kernel

private def toySetupReply : SamplerRequest → Option ℕ
  | .unit _ _ => some 2
  | .range _ _ => some 1
  | .bits _ => some 2

example : ((OracleComp.interpret (m := Id) (fun q => pure (toySetupReply q))
    (chainViewFromSetup securityToy 0 true (some (35, 324)))).run).2.2 =
    pairWord 20 (324, 46) := by decide +kernel

example : (OracleComp.interpret (m := Id) (fun _ => pure none)
    (chainViewFromSetup securityToy 0 true none)).run =
    ([false], [false], List.replicate 160 false) := by decide +kernel

example :
    ProbComp.eval (chainViewAt Sanity.toyCollidingSampler { securityToy with t := 3 } 0 true) =
      PMF.pure ([false], [false], List.replicate 24 false) := by
  simp [chainViewAt, drawModulusAndBase, drawSetup, drawSetupSample, drawModulus, drawPrimePair,
    Sanity.toyCollidingSampler, Sanity.toyCertainPrimeRun, distinctPrimePair, drawSetupSampleAt,
    chainViewFromSetup, DrawComp.run, cappedRun, LevelledKeys.dummy]

example : simWordWidth 20 = 320 ∧ cappedRangeCoinCount 20 = 128000 ∧
    chainStepCoinCount securityToy 1 = 2688006 ∧
    simulatorGateBudget securityToy 1 = 2 ^ 30 * 11 * 320 ^ 5 := by decide

-- The low two bits of 7 are rejected below 3. The low two bits of 6 are accepted.
example : cappedRangeWithCoins 20 3 (writeBits 320 7 ++ writeBits 320 6) = 2 := by decide +kernel

example : cappedRangeWithCoins 1 3 (writeBits 16 7 ++ writeBits 16 6) = 0 := by decide

example : cappedRangeWithCoins 1 (2 ^ 16) (writeBits 16 65535) = 65535 := by decide

-- With a challenge-only chain, the simulator installs the challenge power and shifts its pair.
example : simulateChainStep securityToy 0 1 true toyDictionary
    (encSEDDHInput 20 (35, 324, 99, 851, 1)) [] =
    encLevelledView 643 (assembleChainView securityToy 0 35 324 [99] [(851, 596)]) := by decide +kernel

-- At position four the previous key's bit one shifts the selected table pair.
example :
    let out := simulateChainStep securityToy 1 4 true toyDictionary
      (encSEDDHInput 20 (35, 324, 949, 851, 226)) (writeBits 6 2)
    pairOfWord 20 (out.drop 884) = (851, 786) ∧ pairOfWord 20 (out.drop 1684) = (1, 596) := by
  decide +kernel

private def earlierTableRow (h rho : ℕ) : Pair :=
  let p := {exactHybridToy with d := 1}
  let tape := false :: (List.replicate (3 * cappedRangeCoinCount p.t) false ++ writeBits 32 rho)
  let view := simulateChainStep p 1 3 true [∅, {⟨0, by decide +kernel⟩}]
    (encSEDDHInput 2 (5, 24, h, 24, 24)) tape
  pairOfWord 2 (view.drop 60)

-- The earlier table row uses its own nonzero randomizer and the supplied target power.
example : earlierTableRow 24 1 = (24, 19) ∧
    earlierTableRow 24 0 = (1, 6) ∧ earlierTableRow 1 1 = (24, 6) := by
  decide +kernel

-- Two suffix pairs have separate first-exponent, second-exponent and residue blocks.
example :
    let tape := [false, true] ++ [3, 8, 4, 6, 7, 2].flatMap (writeBits 128)
    let out := simulateChainStep exactHybridToy 2 1 false [∅]
      (encSEDDHInput 2 (5, 24, 24, 24, 24)) tape
    pairOfWord 2 (out.drop 69) = (24, 21) ∧ pairOfWord 2 (out.drop 85) = (1, 14) := by
  decide +kernel

private def firstBitCircuit : BinaryBooleanCircuit 1 1 := Circuit.wiring _ (fun _ => 0)

private def orCircuit : BinaryBooleanCircuit 2 1 :=
  ⟨.gate .empty ⟨.or, .input⟩, fun _ => .gate 0⟩

example : booleanCircuitSize firstBitCircuit = 1 ∧ evalBooleanWord firstBitCircuit [true] 0 = true ∧
    evalBooleanWord firstBitCircuit [] 0 = false := by decide

example : booleanCircuitSize orCircuit = 3 ∧ evalBooleanWord orCircuit [true, false] 0 = true ∧
    evalBooleanWord orCircuit [false, false] 0 = false := by decide

example : circuitAdvantage firstBitCircuit (PMF.pure [false]) (PMF.pure [true]) = 1 := by
  have hfalse : evalBooleanWord firstBitCircuit [false] 0 = false := by decide
  have htrue : evalBooleanWord firstBitCircuit [true] 0 = true := by decide
  norm_num [circuitAdvantage, hfalse, htrue]

example : rangeDrawError 2 = (1 / 16 : ℝ) := by norm_num [rangeDrawError]

private theorem toyTestsFail : paramsTestsPass 0 = false := by decide

private theorem toyActualView (P : PrimeSampler) (b : Bool) :
    levelledViewLaw P 0 1 b = PMF.pure [b] := by
  simp [levelledViewLaw, toyTestsFail, levelledView, keyGen, freshEnc, LevelledKeys.clear,
    levelledViewFromKeys, DrawComp.run, cappedRun, encLevelledView]

example (P : PrimeSampler) (lam L : ℕ) (b : Bool) (passes : paramsTestsPass lam = true) :
    levelledViewLaw P lam L b = (ProbComp.eval (levelledView P lam L b)).map
      (encLevelledView (levelledViewWidth (params lam) L)) := by
  simp [levelledViewLaw, passes]

example : idealLevelledView Sanity.toySampler 0 1 true = PMF.pure [true] ∧
    levelledHybridLaw Sanity.toySampler 0 1 false 1 = PMF.pure [false] := by
  simp [idealLevelledView, levelledHybridLaw, toyTestsFail]

example (P : PrimeSampler) (lam L cut : ℕ) (b : Bool) (passes : paramsTestsPass lam = true)
    (inDomain : (params lam).t ∈ P.lengths) :
    levelledHybridLaw P lam L b cut = (exactSetupLaw P (params lam).t).bind
      (fun (N, seed) => levelledHybridAt (params lam) L b cut N seed) := by
  simp [levelledHybridLaw, passes, inDomain]

example (P : PrimeSampler) (lam L cut : ℕ) (b : Bool)
    (outOfDomain : (params lam).t ∉ P.lengths) :
    levelledHybridLaw P lam L b cut = PMF.pure [b] := by
  simp [levelledHybridLaw, outOfDomain]

-- With one retained challenge and one replaced row, compare the whole conditional law
-- with the honest challenge under the first power and an independent random DDH pair.
example : levelledHybridAt exactHybridToy 1 true 1 5 2 = (do
    let x₀ ← uniformRange 2
    let x₁ ← uniformRange 2
    let h₀ := publicPower 5 24 x₀
    let h₁ := publicPower 5 24 x₁
    let rho ← uniformRange 25
    let row ← seddhRandomPair 5 24
    pure (encLevelledView 92 (assembleChainView exactHybridToy 1 5 24 [h₀, h₁]
      [encryptPair 5 24 h₀ 2 rho, row]))) := by
  have keys : List.range (exactHybridToy.M 1) = [0, 1] := by decide
  have positions : (chainPositions exactHybridToy.J (exactHybridToy.M 1)).zipIdx =
      [(.challenge, 0), (.table 0 0, 1)] := by decide
  have base : baseFromSeed 5 2 = 24 := by decide +kernel
  have width : levelledViewWidth exactHybridToy 1 = 92 := by decide
  simp only [levelledHybridAt, sampleChain, keys, positions, base, width, List.mapM_cons,
    List.mapM_nil, ite_eq_left Nat.zero_lt_one, ite_eq_right (Nat.lt_irrefl 1),
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, seddhRandomPair, PMF.bind_map, Function.comp_def]
  rfl

example (P : PrimeSampler) (lam L : ℕ) (b : Bool) :
    idealLevelledView P lam L b = levelledHybridLaw P lam L b ((params lam).U L) := by
  unfold idealLevelledView
  with_reducible rfl

example (P : PrimeSampler) : levelledAdvantage P Sanity.Adversary.readFirst 0 1 [] = 1 := by
  simp [levelledAdvantage, toyActualView, AdvisedTest.advantage, distinguishingGame,
    AdvisedTest.atSize, Sanity.Adversary.readFirst, Sanity.Adversary.readFirstRun,
    Game.advantage, Game.succProbability]

example (P : PrimeSampler) :
    PolynomialLevelledTest P Sanity.Adversary.coinTest (fun _ => 1) (fun _ => [true]) := by
  refine ⟨1, fun lam => ⟨?_, ?_⟩⟩
  · simp
  · intro word hword
    simp [Sanity.Adversary.coinTest]

example (P : PrimeSampler) (A : AdvisedTest) (L : ℕ → ℕ) (advice : ℕ → List Bool)
    (h : PolynomialLevelledTest P A L advice) :
    ∃ p : Polynomial ℕ, ∀ lam, (advice lam).length ≤ p.eval lam := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun lam => by exact_mod_cast (hp lam).1⟩

example (P : PrimeSampler) (eps : ℝ) (L : ℕ → ℕ) (A : AdvisedTest) (advice : ℕ → List Bool)
    (h : LevelledSecurityBounds P eps) (hL : PolynomiallyBounded L)
    (hA : PolynomialLevelledTest P A L advice) :
    ∃ err : ℕ → ℝ≥0, Negligible err ∧
      ∀ lam, (params lam).t ∈ P.lengths →
        (levelledAdvantage P A lam (L lam) (advice lam) : ℝ) ≤
          4 * P.delta (params lam).t + 2 * P.epsilon (params lam).t + err lam :=
  (h L hL A advice hA).1

end LevelledHE.SE
