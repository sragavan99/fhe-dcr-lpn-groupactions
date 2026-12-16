module

public import LevelledHE.Defs.G.GateInput
public import LevelledHE.Sanity.G.Lane

/-! Small examples for the Boolean expansion, the predicate lift, and the dictionary. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Gate

open LevelledHE.G

/-- With one variable and an offset of one, the designated coefficient is one plus the variable. -/
theorem top_coefficient :
    binaryTopPolynomial Unit 1 1 = 1 + MvPolynomial.X ((), (0 : Fin 1)) := by
  simp only [binaryTopPolynomial, Fintype.prod_unique, pow_one, Nat.reduceDiv,
    add_mul, mul_add, one_mul, mul_one, Polynomial.coeff_add]
  simp [Polynomial.coeff_one, add_comm]

/-- The XOR table gives coefficient zero at the product term, unlike an OR transform. -/
theorem mobius_xor :
    (binaryMobius 2 (fun mask => mask.testBit 0 ^^ mask.testBit 1)).toList =
      [false, true, true, false] := by
  decide

/-- OR expands to the two linear terms and their product in characteristic two. -/
theorem mobius_or :
    (binaryMobius 2 (fun mask => mask.testBit 0 || mask.testBit 1)).toList =
      [false, true, true, true] := by
  decide

def firstBit : GateVariable Lane.grid :=
  ((false, ⟨0, by decide⟩), ⟨0, by rw [Grid.r, Params.primes_two]; decide⟩,
    ⟨12, by rw [Grid.uBits, Grid.r, Params.primes_two]; decide⟩)

/-- The lane position distinguishes formal variables even for repeated lane values. The
table bit and residue predicate agree at both selected actor words. -/
theorem repeated_lane_positions :
    let lanes := fun _ => Lane.fixture
    let second : GateVariable Lane.grid := ((true, ⟨0, by decide⟩), firstBit.2)
    firstBit.index = 12 ∧ second.index = 19710 ∧
    (gateLaneAt lanes lanes firstBit.1).theta = Lane.fixture.theta ∧
    gateMonomialMask [firstBit] = 4096 ∧
    gateVariableValue lanes lanes 0 firstBit = false ∧
    gateVariableValue lanes lanes 1 second = true ∧
    (Lane.fixture.predicate firstBit.2.1 firstBit.2.2).eval 1 = true := by
  decide +kernel

def residueThree : ResiduePredicate 2 where
  prime := 3
  weights := ![-1, 2]
  test := fun y => y.val == 2

def twoCoefficients : MultilinearPolynomial ℚ :=
  ((∅ : MultilinearPolynomial ℚ).insert 0 (1 / 2)).insert 1 (1 / 3)

/-- The negative linear form at actor one is reduced modulo three. With modulus nine,
the coefficient of one half rounds down, giving numerator seven at that point. -/
theorem predicate_lift :
    residueThree.eval 1 = true ∧ residueThree.eval 3 = false ∧
    (residueThree.fermatLift id).eval 1 = -8 ∧
    (amplifyPredicate 2 id (residueThree.fermatLift id)).eval 1 = 1216 ∧
    (multiplyPredicate residueThree 2 twoCoefficients).eval 1 = 8512 / 9 ∧
    (multiplyPredicateWith residueThree 2 (· % 9) twoCoefficients).eval 1 = 7 / 9 := by
  decide +kernel

/-- A repeated Boolean variable remains square-free. Deleting a coefficient that becomes
zero leaves an empty support. -/
theorem square_free_product :
    let variablePoly : MultilinearPolynomial ℤ := (∅ : MultilinearPolynomial ℤ).insert 1 1
    let product := variablePoly.mul id variablePoly
    product.eval 1 = 1 ∧ product.eval 2 = 0 ∧
    (product.addTerm id 1 (-1)).keys = [] := by
  decide +kernel

abbrev emptyGrid : Grid := ⟨0⟩

def constantLanes (bit : Bool) : Fin emptyGrid.c → G.Lane emptyGrid :=
  fun _ => {zeroLane emptyGrid with outcome := bit}

def nand (a b : Bool) : Bool := !(a && b)

/-- At the empty grid, NAND of a one bundle and a zero bundle gives one. The only
rational coefficient is one half on the empty monomial. -/
theorem constant_gate :
    let left := constantLanes true
    let right := constantLanes false
    gateRead nand left right 0 = true ∧
    gateFormalRead nand left right (fun _ => false) = true ∧
    (gateVariables emptyGrid).isEmpty = true ∧
    gateExpansion emptyGrid nand left right = [[]] ∧
    (liftGateMonomial emptyGrid left right []).eval 0 = 1 / 2 ∧
    (gatePolynomial emptyGrid nand left right).eval 0 = 1 / 2 := by
  decide +kernel

/-- At this bit length, the dictionary contains exactly the empty monomial. -/
theorem constant_gate_dictionary :
    let left := constantLanes true
    let right := constantLanes false
    List.ofFn (gateCoefficients emptyGrid nand left right) = [1 / 2] ∧
    dictionaryValue emptyGrid (gateCoefficients emptyGrid nand left right) 0 = 1 / 2 := by
  dsimp only
  have dictionary : emptyGrid.dictionaryList = [∅] := by
    simp [emptyGrid, Grid.dictionaryList, P2.monomialDictionaryList, P2.monomialDictionary]
  have length : emptyGrid.dictionaryList.length = 1 := congrArg List.length dictionary
  have entry (i : Fin emptyGrid.dictionaryList.length) : emptyGrid.dictionaryList.get i = ∅ := by
    have member := List.get_mem emptyGrid.dictionaryList i
    simpa only [dictionary, List.mem_singleton] using member
  have half : (gatePolynomial emptyGrid nand (constantLanes true) (constantLanes false)).getD 0 0 =
      1 / 2 := by decide +kernel
  have mask (i : Fin emptyGrid.dictionaryList.length) :
      monomialMask (emptyGrid.dictionaryList.get i) = 0 := by
    rw [entry i]
    simp [monomialMask]
  have vector : gateCoefficients emptyGrid nand (constantLanes true) (constantLanes false) =
      fun _ => 1 / 2 := by
    funext i
    change (gatePolynomial emptyGrid nand (constantLanes true) (constantLanes false)).getD
      (monomialMask (emptyGrid.dictionaryList.get i)) 0 = 1 / 2
    rw [mask, half]
  constructor
  · simp [vector, length]
  · simp only [dictionaryValue, vector, mask]
    simp [length]

/-- The machine inputs contain the truth table and the lanes in operand order. -/
theorem gate_inputs :
    let left := constantLanes true
    let right := constantLanes false
    let input := gateInput emptyGrid nand left right
    gateTruthTable nand = [true, true, true, false] ∧
    input.2.2.1.take 3 = [false, false, true] ∧
    input.2.2.2.take 3 = [false, false, false] ∧
    (gateExpansionInput emptyGrid nand left right).take 8 = [201, 0, 0, 3, 1, 1, 1, 0] ∧
    encGateInput input ≠ encGateInput (gateInput emptyGrid nand right left) := by
  decide +kernel

end LevelledHE.Sanity.G.Gate
