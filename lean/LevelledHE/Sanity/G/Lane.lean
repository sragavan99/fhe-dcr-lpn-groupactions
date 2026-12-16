module

public import LevelledHE.Defs.G.Lane
public import LevelledHE.Sanity.G.PrimeGrid

/-! A two-bit actor exercises the two grids and the lane word. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Lane

open LevelledHE.G

abbrev grid : Grid := ⟨2⟩

private theorem grid_primes : grid.primes = [2, 3, 5, 7, 11, 13, 17] :=
  Params.primes_two

private theorem grid_r : grid.r = 7 := by
  rw [Grid.r, grid_primes]
  rfl

private theorem grid_Q : grid.Q = 510510 := by
  rw [Grid.Q, grid_primes]
  decide

private theorem grid_U : grid.U = 16384 := by
  rw [Grid.U, Grid.uBits, grid_r]
  decide

/-- The two-bit actor has two 19-bit weights and 58 rows of 14 bits each. -/
theorem grid_width : laneWidth grid = 853 := by
  rw [laneWidth, Grid.uBits, grid_Q, grid_r, grid_primes]
  decide

/-- The first prime is two and the second is three. -/
theorem small_primes : grid.prime ⟨0, by rw [grid_r]; decide⟩ = 2 ∧
    grid.prime ⟨1, by rw [grid_r]; decide⟩ = 3 := by
  have h0 : 0 < grid.primes.length := by rw [grid_primes]; decide
  have h1 : 1 < grid.primes.length := by rw [grid_primes]; decide
  exact ⟨(List.getElem_of_eq grid_primes h0).trans rfl,
    (List.getElem_of_eq grid_primes h1).trans rfl⟩

/-- In the first table only row one is nonzero. The angle's offset is a negative quarter turn. -/
def fixture : G.Lane grid where
  theta := 2
  outcome := false
  weights := fun i => ⟨i.val + 1, by
    rw [grid_Q]
    exact lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) (by decide)⟩
  tables := fun k y =>
    if k.val = 0 ∧ y.val = 1 then ⟨grid.U / 4, by rw [grid_U]; decide⟩
    else ⟨0, grid.U_pos⟩

def emptyGrid : Grid := ⟨0⟩

/-- The high and low actor bits contribute distinct weights. Only the low bit selects row one. -/
theorem read_signed_offset :
    fixture.form 2 = 2 ∧ laneOffset grid.U fixture.theta = -4096 ∧
    gridMSB grid.U (-4096) = true ∧
    fixture.read 0 = true ∧ fixture.read 1 = false ∧ fixture.read 2 = true := by
  decide +kernel

/-- The zero word uses the full width. The outcome bit alone can make a constant one lane. -/
theorem zero_format :
    (zeroLane emptyGrid).word = List.replicate (laneWidth emptyGrid) false ∧
    (zeroLane emptyGrid).read 3 = false ∧
    ({zeroLane emptyGrid with outcome := true}).read 3 = true := by
  decide +kernel

/-- The angle comes before the outcome. A two-lane bundle parses back in its original order. -/
theorem round_trip :
    fixture.word.take 3 = [false, true, false] ∧
    ((decodeLane emptyGrid [true, false, true]).map G.Lane.word) = some [true, false, true] ∧
    ((decodeBundle emptyGrid 2 [true, false, true, false, false, false]).map bundleWord) =
      some [true, false, true, false, false, false] := by
  decide +kernel

/-- A lane with tables retains its word and the read that uses the nonzero table entry. -/
theorem table_round_trip :
    (decodeLane grid fixture.word).map G.Lane.word = some fixture.word ∧
    (decodeLane grid fixture.word).map (·.read 1) = some false := by
  constructor <;> decide +kernel

def overflowWeight : List Bool :=
  [false, false, false] ++ writeBits 19 510510 ++ List.replicate 831 false

/-- Exactly the first excluded weight makes the canonical parser reject an otherwise sized
lane. The closed evaluator's width-only parser preserves that word's reads by normalization. -/
theorem parsers :
    (decodeLane emptyGrid [false, false]).isNone = true ∧
    laneWordWeight grid overflowWeight 0 = grid.Q ∧
    (decodeLane grid overflowWeight).isNone = true ∧
    ((decodeLaneOfWidth grid overflowWeight).map (fun lane => (lane.weights 0).val)) = some 0 ∧
    (decodeBundleOfWidth grid 1 overflowWeight).isSome = true := by
  decide +kernel

/-- First-grid ties round down. In the table for three a rejected threshold equality fails
to round up, while zero rounds the same entry up. -/
theorem rounding :
    let k : Fin grid.r := ⟨1, by rw [grid_r]; decide⟩
    let y : Fin (grid.prime k) := ⟨1, by rw [small_primes.2]; decide⟩
    (laneWeights grid 4 1 0).val = 127627 ∧
    (laneWeights grid 3 2 1).val = 170170 ∧
    (laneTableEntry grid k y 0).val = 5462 ∧ (laneTableEntry grid k y 1).val = 5461 := by
  decide +kernel

/-- The table for five uses CRT weight three and rounds up exactly for draws below two. -/
theorem crt_weight_rounding :
    let k : Fin grid.r := ⟨2, by rw [grid_r]; decide⟩
    let y : Fin (grid.prime k) := ⟨1, by decide +kernel⟩
    (laneTableEntry grid k y 0).val = 9831 ∧ (laneTableEntry grid k y 2).val = 9830 := by
  decide +kernel

/-- A tied pair of lanes decrypts to zero, and a third positive vote changes that decision. -/
theorem majority_tie :
    readLaneMajority 0 [fixture, zeroLane grid] = false ∧
    readLaneMajority 0 [fixture, zeroLane grid, fixture] = true ∧ Finite (G.Lane grid) := by
  refine ⟨?_, ?_, inferInstance⟩ <;> decide +kernel

end LevelledHE.Sanity.G.Lane
