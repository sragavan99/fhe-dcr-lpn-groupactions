module

public import LevelledHE.Defs.SE.LevelledHybrids
public import LevelledHE.Defs.AppCircuit
public import Cslib.Computability.Circuit.Boolean.Basic

@[expose] public section

namespace LevelledHE.SE

open Cslib.Circuits

/-- The arithmetic word width of the simulator. -/
def simWordWidth (t : ℕ) : ℕ := 16 * t

/-- Reserve one word of fair coins for each trial of a capped interval draw. -/
def cappedRangeCoinCount (t : ℕ) : ℕ := t ^ 2 * simWordWidth t

/-- The tape-fixed range sampler. Take `⌈log₂ m⌉` low bits from each trial word,
use the first number below `m`, and return zero on exhaustion. -/
def cappedRangeWithCoins (t m : ℕ) (coins : List Bool) : ℕ :=
  ((List.range (t ^ 2)).findSome? fun i =>
    let r := natOfBits ((coins.drop (i * simWordWidth t)).take (Nat.clog 2 m))
    if r < m then some r else none).getD 0

/-- A tape has one short exponent for every nontarget key and three interval draw blocks
for every nontarget pair. An earlier pair only uses its first block. -/
def chainStepCoinCount (p : SchemeParams) (L : ℕ) : ℕ :=
  (p.M L - 1) * p.ell + 3 * (p.U L - 1) * cappedRangeCoinCount p.t

/-- The additive gate budget in a single hybrid reduction. -/
def simulatorGateBudget (p : SchemeParams) (L : ℕ) : ℕ :=
  2 ^ 30 * (1 + p.M L + p.U L) * simWordWidth p.t ^ 5

/-- The one-sample simulator. It installs the input power at the target index, forms the
earlier pairs honestly, shifts the input pair at position `j`, and uses the random-side
law after that position. The only inputs from the entry are the five public words. -/
def simulateChainStep (p : SchemeParams) (L j : ℕ) (b : Bool) (dictionary : List (Finset (Fin p.ell)))
    (word coins : List Bool) : List Bool :=
  let field (i : ℕ) := natOfBits ((word.drop (i * (4 * p.t))).take (4 * p.t))
  let N := field 0
  let g := field 1
  let h := field 2
  let positions := chainPositions p.J (p.M L)
  let k := (positions.getD (j - 1) .challenge).keyIndex
  let exponents := (List.range (p.M L)).map fun i =>
    if i = k then 0 else
      let offset := if i < k then i else i - 1
      natOfBits ((coins.drop (offset * p.ell)).take p.ell)
  let powers := exponents.zipIdx.map fun (x, i) => if i = k then h else publicPower N g x
  let pairCoins := coins.drop ((p.M L - 1) * p.ell)
  let pairs := positions.zipIdx.map fun (pos, i) =>
    if i + 1 = j then
      let μ := pos.plaintext dictionary N b exponents
      (field 3, ((field 4 : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ μ).val)
    else
      let offset := if i + 1 < j then i else i - 1
      let draw (s m : ℕ) :=
        cappedRangeWithCoins p.t m (pairCoins.drop ((3 * offset + s) * cappedRangeCoinCount p.t))
      if i + 1 < j then
        let μ := pos.plaintext dictionary N b exponents
        encryptPair N g (powers.getD pos.keyIndex 0) μ (draw 0 (N ^ 2))
      else seddhRandomPairAt N g (draw 0 (N ^ 2)) (draw 1 (N ^ 2)) (draw 2 N)
  encLevelledView (levelledViewWidth p L) (assembleChainView p L N g powers pairs)

/-- The circuit adversary uses cslib's De Morgan basis. -/
abbrev BinaryBooleanCircuit (m k : ℕ) := Circuit Boolean.signature m k

/-- The size convention for a circuit adversary counts its input wires and gates. -/
def booleanCircuitSize {m k : ℕ} (C : BinaryBooleanCircuit m k) : ℕ := m + C.size

/-- Evaluate a Boolean circuit on its encoded input. -/
def evalBooleanWord {m k : ℕ} (C : BinaryBooleanCircuit m k) (word : List Bool) : Fin k → Bool :=
  C.eval Boolean.interpretation fun i => word.getD i.val false

/-- The acceptance gap of a Boolean circuit on two laws of encoded inputs. -/
noncomputable def circuitAdvantage {m : ℕ} (D : BinaryBooleanCircuit m 1)
    (P Q : PMF (List Bool)) : ℝ :=
  let accept (law : PMF (List Bool)) := (law.map (fun word => evalBooleanWord D word 0) true).toReal
  |accept P - accept Q|

end LevelledHE.SE

end
