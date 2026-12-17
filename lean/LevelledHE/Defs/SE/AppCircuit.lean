module

public import LevelledHE.Defs.SE.Pairs
public import LevelledHE.Defs.SE.Params
public import LevelledHE.Defs.AppCircuit
public import LevelledHE.Defs.Transition
public import LevelledHE.Lib.Arith.Comparison
public import LevelledHE.Lib.Arith.Multiplier
public import LevelledHE.Lib.Arith.SumTree
public import LevelledHE.Lib.DecCircuit.Gadget
public import LevelledHE.Lib.Decoder.Construction
public import LevelledHE.Lib.Decoder.Levelize

/-! `def:se-dec`, short-exponent write-up s8_circuit.tex at a7d4e8d8. The lane generators
use Part I's NAND gadgets with zero-gate selector wiring before levelization. -/

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

/-- The `4t` decoding entries start with `c₂`, follow with `c₁⁻¹` and its successive
squarings modulo `N²`, and end with ones. The first entry is reduced for totality on all pairs
of naturals. At the paper's parameters `ell + 1 ≤ 4t`. -/
def pairDecList (t ell N : ℕ) (c : Pair) : List ℕ :=
  let inverse : ZMod (N ^ 2) := (inverseResidue N c.1 : ℕ)
  List.ofFn fun i : Fin (4 * t) =>
    if i.val = 0 then c.2 % N ^ 2
    else if i.val ≤ ell then LevelledHE.squarings N inverse (i.val - 1)
    else 1

/-- The physical wire for a padded selector: constant one at index zero, exponent bit `i-1`
at positions `1` through `ell`, and constant zero on the padding. -/
def decSelectorWire (ell i : ℕ) : Fin (ell + 2) :=
  if i = 0 then LevelledHE.Lib.Arith.constWire ell true
  else if hi : i - 1 < ell then Fin.castAdd 2 ⟨i - 1, hi⟩
  else LevelledHE.Lib.Arith.constWire ell false

/-- The padded selector `(1, z₀, …, z_{ell-1}, 0, …, 0)` of a pair. -/
def decSelector (t ell : ℕ) (z : Fin ell → Bool) : Fin (4 * t) → Bool :=
  fun i => Fin.append z ![false, true] (decSelectorWire ell i)

/-- The short-exponent decryption function is Part I's decoder on the padded list and selector. -/
def decSE (t ell N : ℕ) (c : Pair) (z : Fin ell → Bool) : Bool :=
  LevelledHE.dec t N (pairDecList t ell N c) (decSelector t ell z)

/-- Substitute the padded selectors in a gadget before levelizing. The gadget's original last
two wires still carry the constants zero and one. -/
def restrictDecInputs (t ell : ℕ) (C : NandCircuit (4 * t) 1) : NandCircuit ell 1 :=
  C.comp (Circuit.wiring nandSignature
    (Fin.addCases (fun i : Fin (4 * t) => decSelectorWire ell i) (Fin.natAdd ell)))

/-- The NAND of the majorities of the first and second blocks of 33 pair decryptions. -/
def laneNandFn (t ell N : ℕ) (cs : List Pair) (z : List Bool) : Bool :=
  LevelledHE.laneNandFn t N (cs.map (pairDecList t ell N))
    (List.ofFn (decSelector t ell (fun i => z.getD i false)))

/-- The majority of the first 33 pair decryptions. -/
def laneIdentFn (t ell N : ℕ) (cs : List Pair) (z : List Bool) : Bool :=
  LevelledHE.laneIdentFn t N (cs.map (pairDecList t ell N))
    (List.ofFn (decSelector t ell (fun i => z.getD i false)))

/-- The generators receive `(t, ell, N, pairs)`. -/
abbrev LaneCircuitInput := ℕ × ℕ × ℕ × List Pair

/-- A uniform lane-circuit generator. -/
abbrev LaneCircuitGenerator := LaneCircuitInput → LeveledCircuit

/-- The widths are in unary. The modulus and the framed components of the pairs are in binary. -/
abbrev encLaneCircuitInput : LaneCircuitInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat (encList (encProd encNat encNat))))

/-- Part I's decoder instantiated with its arithmetic circuit generators. -/
def appendixDecoder : LevelledHE.Lib.DecCircuit.Decoder :=
  LevelledHE.Lib.Decoder.decoder LevelledHE.Lib.Arith.adder
    (fun u => LevelledHE.Lib.Arith.multiplier (LevelledHE.Lib.Arith.adder u))
    LevelledHE.Lib.Arith.comparator

/-- The fixed 33-input majority gadget of Part I's `lem:majority`. -/
def appendixMajority : NandCircuit 33 1 :=
  -- Part I's `majorityLeaf` and `majoritySum` in `Lib/Arith/Majority.lean` are private.
  let majorityLeaf (i : Fin 33) :=
    Circuit.wiring nandSignature
      (Fin.addCases (m := 6) (n := 2)
        (fun j : Fin 6 => if j = 0 then Fin.castAdd 2 i else Lib.Arith.constWire 33 false)
        (Fin.natAdd 33))
  let majoritySum (adder : NandCircuit (6 + 6) 7) :=
    Circuit.balanced (Lib.Arith.paddedAdd adder) (Lib.Arith.paddedZero 33 6)
      ((List.finRange 33).map majorityLeaf)
  (Lib.Arith.comparator (6, 17)).comp (majoritySum (Lib.Arith.adder 6))

/-- Part I's NAND lane gadget with the padded selector wiring applied before levelization. -/
noncomputable def laneNandGen : LaneCircuitGenerator := fun (t, ell, N, cs) =>
  let gadget := LevelledHE.Lib.DecCircuit.nandLane appendixMajority appendixDecoder
    (t, N, cs.map (pairDecList t ell N))
  LevelledHE.Lib.Decoder.levelize (paramΓ t, ⟨ell + 2, restrictDecInputs t ell gadget⟩)

/-- Part I's one-majority gadget with the same selector wiring and levelization. -/
noncomputable def laneIdentGen : LaneCircuitGenerator := fun (t, ell, N, cs) =>
  let gadget := LevelledHE.Lib.DecCircuit.majorityLane appendixMajority appendixDecoder
    (t, N, cs.map (pairDecList t ell N)) 0
  LevelledHE.Lib.Decoder.levelize (paramΓ t, ⟨ell + 2, restrictDecInputs t ell gadget⟩)

/-- The generators of `lem:se-dec-circuit`(b) have uniform polynomial-time certificates
and produce circuits with size at most `H`, exact level and input counts, and the specified
functions. The identity generator receives the 33 pairs it uses. -/
structure IsLaneCircuitGenerator (nandGen identGen : LaneCircuitGenerator) : Prop where
  nand_polyTime : ComputableInPolyTime nandGen encLaneCircuitInput encLeveledCircuit
  ident_polyTime : ComputableInPolyTime identGen encLaneCircuitInput encLeveledCircuit
  nand_spec : ∀ lam : ℕ, SetupTests lam →
    let π := (params lam).toTransitionParams
    ∀ N : ℕ, IsKeyModulus π N → ∀ cs : List Pair, cs.length = 66 →
      (∀ c ∈ cs, PairInRange N c) →
      let C := nandGen (π.t, π.ell, N, cs)
      C.levels = paramΓ π.t ∧ C.inputs = π.ell ∧ C.size ≤ paramH π.t ∧
        C.Computes (laneNandFn π.t π.ell N cs)
  ident_spec : ∀ lam : ℕ, SetupTests lam →
    let π := (params lam).toTransitionParams
    ∀ N : ℕ, IsKeyModulus π N → ∀ cs : List Pair, cs.length = 33 →
      (∀ c ∈ cs, PairInRange N c) →
      let C := identGen (π.t, π.ell, N, cs)
      C.levels = paramΓ π.t ∧ C.inputs = π.ell ∧ C.size ≤ paramH π.t ∧
        C.Computes (laneIdentFn π.t π.ell N cs)

end LevelledHE.SE

end
