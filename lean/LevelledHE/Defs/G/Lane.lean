module

public import LevelledHE.Defs.G.Params
public import LevelledHE.Defs.P2.TransitionData

/-! # Lanes, their reads, and their fixed-width words -/

@[expose] public section

namespace LevelledHE.G

private theorem nextPrime_pos (lower : ℕ) : 0 < nextPrime lower := by
  unfold nextPrime
  dsimp only
  generalize h : (List.range' (max 2 lower) (max 2 lower + 1)).find?
    (fun n => (List.range' 2 (n - 2)).all fun d => n % d != 0) = result
  cases result with
  | none => exact lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  | some p =>
    have lowerBound := (List.mem_range'_1.mp (List.mem_of_find?_eq_some h)).1
    exact lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left _ _).trans lowerBound)

private theorem crtPrime_pos (threshold fuel lower product prime : ℕ)
    (member : prime ∈ crtPrimes.go threshold fuel lower product) : 0 < prime := by
  induction fuel generalizing lower product with
  | zero => simp [crtPrimes.go] at member
  | succ fuel ih =>
    rw [crtPrimes.go] at member
    split at member
    · simp at member
    · rcases List.mem_cons.mp member with h | h
      · subst prime
        exact nextPrime_pos lower
      · exact ih _ _ h

/-- The first-grid modulus is positive, including for the empty prime prefix. -/
theorem Grid.Q_pos (p : Grid) : 0 < p.Q := by
  apply List.prod_pos
  exact fun prime h => crtPrime_pos _ _ _ _ prime h

/-- A prime in the first grid is positive. -/
theorem Grid.prime_pos (p : Grid) (k : Fin p.r) : 0 < p.prime k :=
  crtPrime_pos _ _ _ _ _ (List.get_mem p.primes k)

/-- The second-grid modulus is positive. -/
theorem Grid.U_pos (p : Grid) : 0 < p.U :=
  Nat.pow_pos (by decide)

/-- `def:g-lane`, paper-v3 g_read.tex at 42f397fa. The angle and outcome precede the first
grid weights and the second grid tables. -/
structure Lane (p : Grid) where
  theta : Fin 4
  outcome : Bool
  weights : Fin p.b → Fin p.Q
  tables : (k : Fin p.r) → Fin (p.prime k) → Fin p.U

instance (p : Grid) : Finite (Lane p) :=
  Finite.of_injective (fun lane : Lane p => (lane.theta, lane.outcome, lane.weights, lane.tables))
    (by
      intro left right h
      cases left
      cases right
      simpa using h)

/-- The lane used when Phase fails or any table draw is exhausted. -/
def zeroLane (p : Grid) : Lane p where
  theta := 0
  outcome := false
  weights := fun _ => ⟨0, p.Q_pos⟩
  tables := fun _ _ => ⟨0, p.U_pos⟩

/-- The integer linear form in the bits of the actor. -/
def Lane.form {p : Grid} (lane : Lane p) (actor : ℕ) : ℕ :=
  (List.ofFn fun i => (lane.weights i).val * P2.bitNat (actor.testBit i.val)).sum

/-- A table entry at the residue of the lane's form. -/
def Lane.tableValue {p : Grid} (lane : Lane p) (actor : ℕ) (k : Fin p.r) : Fin p.U :=
  lane.tables k ⟨lane.form actor % p.prime k, Nat.mod_lt _ (p.prime_pos k)⟩

/-- The signed offset is negative for angles two and three. -/
def laneOffset (U : ℕ) (theta : Fin 4) : ℤ :=
  (1 - (theta.val : ℤ)) * (U : ℤ) / 4

/-- The most significant bit on the grid, after reducing a signed integer to its residue. -/
def gridMSB (U : ℕ) (x : ℤ) : Bool :=
  decide (U ≤ 2 * res x U)

/-- Read the lane at an integer using the top bit of its signed offset and table sum. -/
def Lane.read {p : Grid} (lane : Lane p) (actor : ℕ) : Bool :=
  lane.outcome ^^ gridMSB p.U
    (laneOffset p.U lane.theta + (List.ofFn fun k => (lane.tableValue actor k).val).sum)

/-- Read a list of lanes by majority, with ties going to zero. -/
def readLaneMajority {p : Grid} (actor : ℕ) (lanes : List (Lane p)) : Bool :=
  majorityBit (lanes.map (·.read actor))

/-- The public weights from the Phase header, with ties rounded down. -/
def laneWeights (p : Grid) (order header : ℕ) (i : Fin p.b) : Fin p.Q :=
  let shifted := 2 ^ i.val * header % order
  let rounded := roundDown ((p.Q : ℚ) * shifted / order)
  ⟨rounded.toNat % p.Q, Nat.mod_lt _ p.Q_pos⟩

/-- Stochastically round one second-grid table value given a uniform residue draw. -/
def laneTableEntry (p : Grid) (k : Fin p.r) (y : Fin (p.prime k)) (draw : ℕ) : Fin p.U :=
  let n := p.U * p.crtWeight k * y.val
  let x := n / p.prime k + P2.bitNat (decide (draw < n % p.prime k))
  ⟨x % p.U, Nat.mod_lt _ p.U_pos⟩

/-- The number of bits occupied by a lane, including its two-bit angle and outcome bit. -/
def laneWidth (p : Grid) : ℕ :=
  3 + p.b * Nat.clog 2 p.Q + p.uBits * p.primes.sum

/-- The compact word, with little-endian integers and increasing weight, prime and row indices. -/
def Lane.word {p : Grid} (lane : Lane p) : List Bool :=
  writeBits 2 lane.theta.val ++ [lane.outcome] ++
    (List.ofFn fun i => writeBits (Nat.clog 2 p.Q) (lane.weights i).val).flatten ++
    (List.ofFn fun k =>
      (List.ofFn fun y => writeBits p.uBits (lane.tables k y).val).flatten).flatten

/-- Read the unreduced integer of one first-grid weight field. -/
def laneWordWeight (p : Grid) (word : List Bool) (i : ℕ) : ℕ :=
  let width := Nat.clog 2 p.Q
  natOfBits ((word.drop (3 + i * width)).take width)

/-- Parse an exact-width lane, normalizing each weight modulo `Q`. This preserves its residue
modulo every grid prime and gives the width-only reading used by `cons:g-closed`. -/
def decodeLaneOfWidth (p : Grid) (word : List Bool) : Option (Lane p) :=
  if word.length ≠ laneWidth p then none else
    let weightBits := Nat.clog 2 p.Q
    some {
      theta := ⟨natOfBits (word.take 2) % 4, Nat.mod_lt _ (by decide)⟩
      outcome := word[2]?.getD false
      weights := fun i => ⟨laneWordWeight p word i.val % p.Q, Nat.mod_lt _ p.Q_pos⟩
      tables := fun k y =>
        let start := 3 + p.b * weightBits + (p.primes.take k.val).sum * p.uBits
        let value := natOfBits ((word.drop (start + y.val * p.uBits)).take p.uBits)
        ⟨value % p.U, Nat.mod_lt _ p.U_pos⟩ }

/-- Parse a canonical exact-width lane, rejecting weights outside the first grid. -/
def decodeLane (p : Grid) (word : List Bool) : Option (Lane p) := do
  if (List.range p.b).all (fun i => decide (laneWordWeight p word i < p.Q)) then
    decodeLaneOfWidth p word
  else none

/-- Write the lanes of a bundle consecutively. -/
def bundleWord {p : Grid} (lanes : List (Lane p)) : List Bool :=
  lanes.flatMap Lane.word

/-- Apply the lane parser to each consecutive exact-width word of a bundle. -/
def decodeBundleWith (p : Grid) (parse : List Bool → Option (Lane p)) (count : ℕ)
    (word : List Bool) : Option (List (Lane p)) :=
  if word.length = count * laneWidth p then
    (List.range count).mapM fun i => parse ((word.drop (i * laneWidth p)).take (laneWidth p))
  else none

/-- Parse all exact-width words in a bundle, normalizing their weights. -/
def decodeBundleOfWidth (p : Grid) (count : ℕ) (word : List Bool) : Option (List (Lane p)) :=
  decodeBundleWith p (decodeLaneOfWidth p) count word

/-- Parse a prescribed number of consecutive canonical lanes of the given grid. -/
def decodeBundle (p : Grid) (count : ℕ) (word : List Bool) : Option (List (Lane p)) :=
  decodeBundleWith p (decodeLane p) count word

end LevelledHE.G
