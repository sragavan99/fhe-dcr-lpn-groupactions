module

public import LevelledHE.Defs.SE.LevelledMachines

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM

/-- The parameters and public inputs of one lifted read, with the lift coins supplied separately. -/
structure ReadInput where
  lam : ℕ
  N : ℕ
  pair : Pair
  P : ℕ
  r : ℕ

/-- An input for the deterministic read and its randomized counterpart. -/
enc_structure encSEReadInput : ReadInput where
  lam : encUnary,
  N : encNat,
  pair : encSEPair,
  P : encNat,
  r : encNat

/-- The parameters, modulus and operand of one decryption polynomial. -/
structure DecPolyInput where
  lam : ℕ
  N : ℕ
  pair : Pair

/-- The machine encoding of one decryption-polynomial request. -/
enc_structure encSEDecPolyInput : DecPolyInput where
  lam : encUnary,
  N : encNat,
  pair : encSEPair

/-- The parameters, complete public table and gate of one slot. -/
structure SlotInput where
  lam : ℕ
  table : TransitionData
  gate : SlotGate

/-- The machine encoding of the short-exponent transition data. -/
enc_structure encSETransitionData : TransitionData where
  N : encNat,
  monomials : (encList encSEPair)

/-- The machine encoding of the gate and any operand pairs. -/
enc_inductive encSESlotGate : SlotGate where
  | nand : encSEPair, encSEPair
  | id : encSEPair
  | const : encBool

attribute [nolint defsWithUnderscore] encSESlotGate_toSum encSESlotGate_elim

/-- The machine encoding of a slot request. -/
enc_structure encSESlotInput : SlotInput where
  lam : encUnary,
  table : encSETransitionData,
  gate : encSESlotGate

/-- Input coin values follow the bit order of one lifted read or the `(P,r,i)` order of
one decryption polynomial. -/
abbrev encSECoins : List ℕ ↪ List Bool := encList encNat

/-- The slot's Möbius coefficients in dictionary order and the output of that same slot. -/
abbrev encSESlotOutput : List ℚ × Pair ↪ List Bool :=
  encProd (encList encRat) encSEPair

/-- Supply the lift coins of one read as least residues in exponent-bit order. -/
def readCoinsOf (π : TransitionParams) (r : ℕ) (values : List ℕ) : ReadCoins π r :=
  fun i => ⟨values.getD i.val 0 % max r 1, Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- The constant and `ell` linear coefficients of the affine lift of one checksum. -/
noncomputable def readCoefficients (π : TransitionParams) (a : ReadInput)
    (coins : ReadCoins π a.r) : List ℤ :=
  let weights := checksumWeights π a.N a.pair a.P
  let Y := liftedRead a.r weights coins
  Y.coeff 0 :: List.ofFn (fun i : Var π => Y.coeff (Finsupp.single i 1))

/-- One lifted read using given coins. -/
noncomputable def readComputation (a : ReadInput × List ℕ) : List ℤ :=
  let π := (params a.1.lam).toTransitionParams
  readCoefficients π a.1 (readCoinsOf π a.1.r a.2)

/-- The same read with the capped range draws. -/
noncomputable def readDrawn (a : ReadInput) : ProbComp (List ℤ) :=
  let π := (params a.lam).toTransitionParams
  DrawComp.run (readCoefficients π a <$> drawReadCoins π a.r)

/-- Values of the decryption polynomial at the dictionary's characteristic points. The
polynomial uses the modulus only, so this request takes no table rows. -/
noncomputable def decPolyValues (π : TransitionParams) (a : DecPolyInput)
    (coins : DecCoins π) : List ℤ :=
  let pub : TransitionPublic π := ⟨a.N, fun _ => (1, 1)⟩
  (dictionaryList π).map fun I => decPolyValue pub a.pair coins (LevelledHE.indicatorPoint I)

/-- One polynomial's test-point values with given coins. -/
noncomputable def decPolyComputation (a : DecPolyInput × List ℕ) : List ℤ :=
  let π := (params a.1.lam).toTransitionParams
  decPolyValues π a.1 (decCoinsOf π a.2)

/-- The same values using one common sampled coin tape for the polynomial. -/
noncomputable def decPolyDrawn (a : DecPolyInput) : ProbComp (List ℤ) :=
  let π := (params a.lam).toTransitionParams
  DrawComp.run (decPolyValues π a <$> drawDecCoins π)

/-- The residue of the rounded slot coefficient, used as a table-row exponent. -/
noncomputable def slotExponent {π : TransitionParams} (pub : TransitionPublic π)
    (gate : SlotGate) (coins : SlotCoins π) (I : Finset (Var π)) : ℕ :=
  LevelledHE.res (LevelledHE.roundDown ((pub.N : ℚ) * slotCoeff pub gate coins I)) pub.N

/-- The coefficients and output of a slot using one tape per operand. -/
noncomputable def slotResult (π : TransitionParams) (a : SlotInput)
    (coins : SlotCoins π) : List ℚ × Pair :=
  let pub := a.table.toPublic π
  ((dictionaryList π).map (slotCoeff pub a.gate coins), slotOutput pub a.gate coins)

/-- The coefficients and output of a slot with given coins. -/
noncomputable def slotComputation (a : SlotInput × List ℕ × List ℕ) : List ℚ × Pair :=
  let π := (params a.1.lam).toTransitionParams
  slotResult π a.1 ![decCoinsOf π a.2.1, decCoinsOf π a.2.2]

/-- The coefficients and output of a slot using fresh coins for each operand. -/
noncomputable def slotDrawn (a : SlotInput) : ProbComp (List ℚ × Pair) :=
  let π := (params a.lam).toTransitionParams
  let coins := match a.gate with
    | .nand _ _ => drawSlotCoins π (.nand 0 0)
    | .id _ => drawSlotCoins π (.id 0)
    | .const b => drawSlotCoins π (.const b)
  DrawComp.run (slotResult π a <$> coins)

/-- The read clock covers passing parameters, either prime from its list and any pair of residues. -/
def ReadDrawnSupported (a : ReadInput) : Prop :=
  SetupTests a.lam ∧
    let π := (params a.lam).toTransitionParams
    IsKeyModulus π a.N ∧ PairInRange a.N a.pair ∧ a.P ∈ π.P ∧ a.r ∈ π.R

/-- A supplied read tape has one coin in `[0,r)` per exponent bit. -/
def ReadSupported (a : ReadInput × List ℕ) : Prop :=
  ReadDrawnSupported a.1 ∧ a.2.length = (params a.1.lam).ell ∧ ∀ c ∈ a.2, c < a.1.r

/-- Each given decryption-polynomial tape has one correctly ranged coin per request. -/
def DecCoinsInRange (π : TransitionParams) (values : List ℕ) : Prop :=
  values.length = (decCoinKeys π).length ∧
    ∀ (j : ℕ) (h : j < (decCoinKeys π).length), values.getD j 0 < ((decCoinKeys π)[j]'h).2.1

/-- The polynomial-value clock covers every input pair of residues on a passing key modulus. -/
def DecPolyDrawnSupported (a : DecPolyInput) : Prop :=
  SetupTests a.lam ∧ IsKeyModulus (params a.lam).toTransitionParams a.N ∧ PairInRange a.N a.pair

/-- The given-coin version also requires a tape of the prescribed format. -/
def DecPolySupported (a : DecPolyInput × List ℕ) : Prop :=
  DecPolyDrawnSupported a.1 ∧ DecCoinsInRange (params a.1.lam).toTransitionParams a.2

/-- Any operands in a slot are pairs of residues modulo the common modulus. -/
def SlotGate.OperandsInRange (N : ℕ) : SlotGate → Prop
  | .nand c₁ c₂ => PairInRange N c₁ ∧ PairInRange N c₂
  | .id c => PairInRange N c
  | .const _ => True

/-- The table and gate shapes on which a slot's per-parameter clock applies. -/
def SlotDrawnSupported (a : SlotInput) : Prop :=
  let p := params a.lam
  SetupTests a.lam ∧ IsKeyModulus p.toTransitionParams a.table.N ∧
    a.table.monomials.length = p.J ∧ (∀ c ∈ a.table.monomials, PairInRange a.table.N c) ∧
    a.gate.OperandsInRange a.table.N

/-- The input includes a given tape for each operand used by the gate. -/
def SlotSupported (a : SlotInput × List ℕ × List ℕ) : Prop :=
  let π := (params a.1.lam).toTransitionParams
  SlotDrawnSupported a.1 ∧
    match a.1.gate with
    | .nand _ _ => DecCoinsInRange π a.2.1 ∧ DecCoinsInRange π a.2.2
    | .id _ => DecCoinsInRange π a.2.1 ∧ a.2.2 = []
    | .const _ => a.2.1 = [] ∧ a.2.2 = []

end LevelledHE.SE

end
