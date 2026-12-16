module

public import LevelledHE.Defs.G.Gate
public import LevelledHE.Defs.G.LaneProgram

/-! # The initial, identity and NAND lane procedures used by both evaluators -/

@[expose] public section

namespace LevelledHE.G

open P2 (QWord RawPointPair fairWord wordNat splitWord)

/-- An identity draws one list and uses it in both roles. A NAND draws two lists, even
when both operands refer to the same bundle. -/
inductive EvalLaneInput (p : Grid) where
  | identity (bundle : List (Lane p))
  | nand (left right : List (Lane p))

/-- One independent index word per vote and per sampled operand. Before evaluation, bundle
lengths are fixed powers of two. -/
def EvalLaneInput.selectionBits {p : Grid} : EvalLaneInput p → ℕ
  | .identity bundle => p.c * Nat.log2 bundle.length
  | .nand left right => p.c * Nat.log2 left.length + p.c * Nat.log2 right.length

/-- Select one lane from a power-of-two bundle using a uniform index word. -/
def evalSelectLane (p : Grid) (bundle : List (Lane p))
    (coins : QWord (Nat.log2 bundle.length)) : Lane p :=
  bundle[wordNat coins]?.getD (zeroLane p)

/-- Split the fair bits into consecutive index words. Choices are with replacement. -/
def evalSelectVotes (p : Grid) (bundle : List (Lane p))
    (coins : QWord (p.c * Nat.log2 bundle.length)) : Fin p.c → Lane p :=
  fun i => evalSelectLane p bundle (fun j => coins (finProdFinEquiv (i, j)))

/-- Use the prescribed majority function of the selected lists to compute the sparse gate
polynomial in its complete public dictionary. -/
def EvalLaneInput.coefficients {p : Grid} :
    (input : EvalLaneInput p) → QWord input.selectionBits → Fin p.dictionaryList.length → ℚ
  | .identity bundle, coins =>
    let selected := evalSelectVotes p bundle coins
    gateCoefficients p (fun x _ => x) selected selected
  | .nand left right, coins =>
    let (leftCoins, rightCoins) := splitWord (p.c * Nat.log2 left.length)
      (p.c * Nat.log2 right.length) coins
    gateCoefficients p (fun x y => !(x && y))
      (evalSelectVotes p left leftCoins) (evalSelectVotes p right rightCoins)

/-- A lane slot holds its selections and Phase on either one initial pair or the dictionary. -/
def evalLaneQubits (p : Grid) (width J v selectionCapacity : ℕ) : ℕ :=
  selectionCapacity + phaseLaneQubits p width J v (max 1 p.dictionaryList.length)

/-- For a circuit gate, draw the selections, compute the gate polynomial, and pass the
dictionary pairs and coefficients to Phase. Phase itself skips terms with zero coefficient. -/
def evalGateLaneProgramIn (p : Grid) (order width J v selectionCapacity : ℕ)
    (pairs : PairTable p (QWord width)) (input : EvalLaneInput p) :
    P2.Program p.b width (evalLaneQubits p width J v selectionCapacity) (Lane p) :=
  if fit : input.selectionBits ≤ selectionCapacity then do
    let coins ← fairWord (fun i : Fin input.selectionBits => Fin.castAdd _ (Fin.castLE fit i))
    let coeff := input.coefficients coins
    let terms := List.ofFn fun j => (pairs j, coeff j)
    let bound : phaseLaneQubits p width J v terms.length ≤
        phaseLaneQubits p width J v (max 1 p.dictionaryList.length) :=
      phaseLaneQubits_mono p width J v (by simp [terms])
    (phaseLaneProgramRaw p order width J v terms).rewire
      ((Fin.castLEEmb bound).trans (Fin.natAddEmb selectionCapacity))
  else pure (zeroLane p)

/-- For an initial lane, use the fresh pair with coefficient one half. -/
def evalInitialLaneProgramIn (p : Grid) (order width J v selectionCapacity : ℕ)
    (pair : RawPointPair width) :
    P2.Program p.b width (evalLaneQubits p width J v selectionCapacity) (Lane p) :=
  let bound := phaseLaneQubits_mono p width J v (Nat.le_max_left 1 p.dictionaryList.length)
  (phaseLaneProgramRaw p order width J v [(pair, 1 / 2)]).rewire
    ((Fin.castLEEmb bound).trans (Fin.natAddEmb selectionCapacity))

end LevelledHE.G
