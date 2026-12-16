module

public import LevelledHE.Defs.LevelledMachines
public import LevelledHE.Defs.Chain
public import LevelledHE.Sanity.Samplers
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.NatLog

/-!
# Sanity checks for `Defs/Levelled.lean`, `Defs/LevelledMachines.lean`, `Defs/Chain.lean`

The setup tests pass only at astronomically large `λ` (`t = ⌈⌈log(λ+2)⌉^θ⌉ ≥ 64` needs
`⌈log(λ+2)⌉^θ > 63`), so the ordinary branch of the scheme is checked through its components on toy
inputs, and the clear branch at `λ = 0`.

- Words: `writeBits` writes exactly `k` bits, least significant first, and only the low `k` bits.
- KeyGen's pieces: `capMask` (replaced by `0` exactly when the weight exceeds `w`, not at `= w`),
  `maskedExponent` (`𝐀𝐟 + 𝐱` modulo `r` on a toy instance), `tauExp` (`τ = 2^{-4}` gives `4`, and
  `τ = 1/8` gives `3`), `varTriplesOf` (order `j`, then `a`; `1 ≤ a < r`), `rList`, `monomialValue`
  (true point of a mask; two conflicting indicators of one coordinate give `0`), `decCoinKeys`
  (`K V` coins), `monomialSets` (`J = 5` sets for `V = 4`, `g = 1`, the empty set first, in
  the dictionary order; one set for `g = 0`), `TransitionData.toPublic` (entries read by position;
  distinct monomial markers looked up by set, `1` for a set of more than `g` variables).
- Two primes per set (gate 1b external audit, group 2, finding 8; `toyπ2`: `𝒫 = {7, 11}`,
  `ℛ = {3, 5}`): `rList`, `pList` in increasing order; `K V = 12` lift coins per decryption
  polynomial, not `K |ℛ| V = 24`; `TransitionData.toPublic` reads the block of `r` at its position in
  `rList`, and `monomialValue` reads the mask of `r` there (reversed blocks give other values).
- Dec's pieces: `decExpOfFactors` (`D_15 = 16 = decExpOne 15`), `laneBit` on `N = 15` (a unit with
  plaintext `7` decodes to `1`, plaintext `1` to `0`; a non-unit counts as `0`), `majorityBit` (ties
  go to `0`).
- `GoodBundle`: `7` good lanes of `8` is good, `6` of `8` is not; non-units are never good; a unit
  decoding to the other bit is not good (`¬ GoodBundle 15 [1] true`).
- The levelization on a toy circuit with a dead gate: `layerOf`, `Kept` (the dead gate is pruned),
  `topConsumer` and `IsNode` (an identity chain node where a consumer lies two layers up; no chain
  node for a wire whose only higher consumer is dead — without pruning there would be one),
  `operandWires`, `nodeType`, `wireValue`.
- The levelization's invariants (gate 1b pre-pass, finding 4): closure (every operand of a node at
  layer `k + 1` is a node at layer `k`, for every circuit, under the hypothesis that a gate is
  deeper than the wires it reads, which is cslib-frontier's `Program.wireDepths_lines_lt` in a
  module not built here; discharged on the toy circuit); the output node exists when the depth is at
  most `L`; the output chain on the toy circuit at `L = 3` (a mutant `IsNode` without it has no
  output node); no output node at `L = 1 <` depth; no node above `L` (`(g₂, 3)` at `L = 2`, where
  only the cut `k ≤ L` excludes a copy of the output); `laneCount` is `ν` at the output node and
  `ν_L` at the other nodes of the positive layers (a mutant swapping them is told apart at
  `λ = 0`); `nodeType` and `operandWires` are total, and their value at a non-node such as
  `(g₀, 2)` is never read (`not_isNode_g0_2`).
- Enc's guard: on a dummy public key (`pk = 0`) Enc makes no draw (note N2).
- The ordinary branch under `h : S.Tests λ` (gate 1b, round 2, group 2, finding 3), using only
  `t ≥ 64` and `ν ≥ 4096`: Eval on an evaluation key with one boundary modulus `[M]` (`L = 0`) and
  the identity circuit gives `ν` copies of the first `4t` bits of `w` read modulo `M²` in `4t` bits each (negative control: the
  pass-5 Eval, which copied `w`, is told apart at `M = 3`, `w = 10`); Dec with `sk = (p, q)` on that
  output reads `ν` lanes of `4t` bits, all equal, and returns the bit of the lane; on a dummy key,
  Eval gives `4tν` zeros (not one lane) and Dec gives `false` on every word (negative control: a Dec
  without the guard `pq = 0` outputs `true` on `ν` lanes `1`). Dec on a mixed word (gate 1b external
  audit, group 2, finding 7 and instance A2): with `sk = (3, 5)`, the first lane `16` (decoded bit
  `0`) and the other `ν - 1` lanes `106` (decoded bit `1`), Dec outputs `1`, while a Dec reading
  the block at offset `0` for every lane outputs `0` (repeated words cannot separate the two); the
  `k`-bit blocks of a word of `k`-bit numbers are the numbers (`lane_flatMap`, any list).
- KeyGen's secret key (gate 1b external audit, group 2, finding 10): in every output of KeyGen with
  an evaluation key and `sk = (p, q)`, with any answers to the requests, the evaluation key has
  `L + 1` boundary moduli and the last is `pq` (a KeyGen giving the factors of `M_0` fails this for
  `L ≥ 1` whenever `M_0 ≠ M_L`).
- Layer indexing: the lane at `ι = 1` reads the middle boundary modulus and layer-one encrypted
  bits and transitions. The layer-one draw in a depth-two KeyGen uses the exponent of that
  boundary modulus and the layer's first encryption modulus.
- `selectIndex`: `⌊log n⌋` fair bits (`3` for `8`).
- The clear branch at `λ = 0` for a toy setup: KeyGen outputs empty keys, `Enc(b) = b`, `Dec` reads
  the bit, Eval computes the circuit in the clear; `view` and `chainView` agree there; the public
  word of the IND-CPA interface decodes back to the public key (`pkOfWord`).
- The order of Eval's tests (`ab9760e4`, delta-audit repair N2: "if a setup test fails, it outputs
  as on the clear branch below; if its evaluation key is the dummy `evk = 0` ..., it outputs as
  specified there"): wherever the tests fail, Eval computes the circuit in the clear on every
  evaluation key, the dummy `0` and ordinary keys of any length included (`eval_clear_any_key`);
  negative control: a mutant testing for the dummy key first outputs `4tν` zeros on `evk = 0` at
  `λ = 0` (`mutant_evalDummyFirst`). With the tests passing, the dummy key gives `4tν` zeros
  (`eval_dummy`).
-/

@[expose] public section

namespace LevelledHE.Sanity.Levelled

open Cslib Cslib.Circuits Cslib.Probability LevelledHE

/-! ### Words -/

/-- `writeBits 4 5` is `5` in four bits, least significant first. -/
example : writeBits 4 5 = [true, false, true, false] := by decide

/-- Reading back gives the number. -/
example : natOfBits (writeBits 4 5) = 5 := by decide

/-- Negative control: only the low `k` bits are written (`5` in two bits reads back as `1`). -/
example : writeBits 2 5 = [true, false] ∧ natOfBits (writeBits 2 5) ≠ 5 := by decide

/-! ### KeyGen's pieces -/

/-- The weight cap: `(0, 2, 3)` has weight `2`; with `w = 1` it is replaced by `0`, with `w = 2` it
is kept (the paper replaces when `wt > w`, not `wt ≥ w`). -/
example : capMask 1 [0, 2, 3] = [0, 0, 0] ∧ capMask 2 [0, 2, 3] = [0, 2, 3] := by decide

/-- `𝐲 = 𝐀𝐟 + 𝐱` modulo `3`, for `t = 1` (four rows), `𝐟 = (1, 1)` and `𝐱 = (1, 0, 0, 0)`. -/
example : maskedExponent 1 3 [[1, 2], [0, 1], [2, 2], [1, 1]] [1, 1] (fun i => decide (i = 0)) =
    [1, 1, 1, 2] := by decide

/-- Negative control: without `𝐱` the first entry differs. -/
example : maskedExponent 1 3 [[1, 2], [0, 1], [2, 2], [1, 1]] [1, 1] (fun _ => false) ≠
    [1, 1, 1, 2] := by decide

/-- A parameter record with `τ_r = τ` for every `r` (the other fields are irrelevant here). -/
noncomputable def tauParams (τ : ℝ) : SchemeParams :=
  { t := 64, Kstar := 0, y := 0, Plist := [], T := 0, y' := 0, Rlist := [3], nstar := 1,
    tau := fun _ => τ, w := fun _ => 1, Gamma := 0, H := 0, Xi := 0, W := fun _ => 0, nu := 1 }

/-- `τ = 2^{-4}` is drawn from `4` fair bits. -/
example : tauExp (tauParams ((2 : ℝ) ^ (-4 : ℤ))) 3 = 4 := by
  have h : Int.log 2 ((2 : ℝ) ^ (-4 : ℤ)) = -4 := by
    have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) (-4)
    simpa using this
  show (-Int.log 2 ((2 : ℝ) ^ (-4 : ℤ))).toNat = 4
  rw [h]
  rfl

/-- Negative control: `τ = 2^{-3} = 1/8` is drawn from `3` fair bits (not `4`). -/
example : tauExp (tauParams ((2 : ℝ) ^ (-3 : ℤ))) 3 = 3 := by
  have h : Int.log 2 ((2 : ℝ) ^ (-3 : ℤ)) = -3 := by
    have := Int.log_zpow (R := ℝ) (b := 2) (by norm_num) (-3)
    simpa using this
  show (-Int.log 2 ((2 : ℝ) ^ (-3 : ℤ))).toNat = 3
  rw [h]
  rfl

/-- Toy transition parameters: `𝒫 = {2}`, `ℛ = {3}`, `d_3 = 2`, `g = 1`. -/
def toyπ : TransitionParams :=
  { t := 64, Kstar := 2, T := 0, w := fun _ => 1, P := {2}, R := {3}, d := fun _ => 2,
    W := fun _ => 3 }

/-- The indicator variables of `r = 3`: `j < 2`, then `a ∈ {1, 2}`. -/
example : varTriplesOf toyπ 3 = [(3, 0, 1), (3, 0, 2), (3, 1, 1), (3, 1, 2)] := by decide

/-- Negative control: `a = 0` is not an indicator variable (the paper's `a ∈ 𝔽_r ∖ {0}`). -/
example : (3, 0, 0) ∉ varTriplesOf toyπ 3 := by decide

/-- `ℛ` and `𝒫` in increasing order. -/
example : rList toyπ = [3] ∧ pList toyπ = [2] := by
  simp [rList, pList, toyπ]

/-- `K V = 1 · 4` lift coins per decryption polynomial. -/
example : (decCoinKeys toyπ).length = 4 := by
  simp [decCoinKeys, rList, pList, toyπ, varTriplesOf]

theorem rList_toyπ : rList toyπ = [3] := by simp [rList, toyπ]

theorem varTriples_toyπ : varTriples toyπ = [(3, 0, 1), (3, 0, 2), (3, 1, 1), (3, 1, 2)] := by
  rw [varTriples, rList_toyπ]
  rfl

/-- `toyπ` with a zero weight cap. -/
def toyπ₀ : TransitionParams := {toyπ with w := fun _ => 0}

example : (monomialSets toyπ₀).length = 1 := by
  rw [monomialSets, dictionaryList, Finset.length_sort]
  decide

/-- The public part read from data: entry `(0, 1)` of `𝐀_3` is `2`, entry `3` of `𝐲_3` is `2`
(zero-based; rows first). -/
example : (TransitionData.toPublic toyπ ⟨15, 35, [[[1, 2], [0, 1], [2, 2], [1, 1]]],
    [[1, 1, 1, 2]], []⟩).A 3 ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 ∧
    (TransitionData.toPublic toyπ ⟨15, 35, [[[1, 2], [0, 1], [2, 2], [1, 1]]],
    [[1, 1, 1, 2]], []⟩).y 3 ⟨3, by decide⟩ = 2 := by
  simp [TransitionData.toPublic, rList_toyπ]

/-- The variable `z_{3,0,1}` of `toyπ`. -/
def v301 : Var toyπ := ⟨(3, 0, 1), by decide⟩

/-- The variable `z_{3,0,2}` of `toyπ`. -/
def v302 : Var toyπ := ⟨(3, 0, 2), by decide⟩

/-- The monomial values at the mask `𝐟_3 = (1, 0)`: `z_{3,0,1} = [f_{3,0} = 1] = 1`. -/
example : monomialValue toyπ [[1, 0]] {v301} = 1 := by
  have : rList toyπ = [3] := by simp [rList, toyπ]
  simp [monomialValue, this, v301, Var.r, Var.j, Var.a]

/-- Negative control: `z_{3,0,2} = [f_{3,0} = 2] = 0`. -/
example : monomialValue toyπ [[1, 0]] {v302} = 0 := by
  have : rList toyπ = [3] := by simp [rList, toyπ]
  simp [monomialValue, this, v302, Var.r, Var.j, Var.a]

/-- Negative control: two indicators of the same coordinate, `z_{3,0,1} z_{3,0,2}`, give `0` at every
mask (`f_{3,0}` cannot be both `1` and `2`). -/
example : monomialValue toyπ [[1, 0]] {v301, v302} = 0 := by
  have : rList toyπ = [3] := by simp [rList, toyπ]
  simp [monomialValue, this, v301, v302, Var.r, Var.j, Var.a]

/-- The variable `z_{3,1,1}` of `toyπ`. -/
def v311 : Var toyπ := ⟨(3, 1, 1), by decide⟩

/-- The variable `z_{3,1,2}` of `toyπ`. -/
def v312 : Var toyπ := ⟨(3, 1, 2), by decide⟩

/-- The empty term followed by singleton terms in coordinate and value order. -/
theorem monomialSets_toyπ : monomialSets toyπ = [∅, {v301}, {v302}, {v311}, {v312}] := by
  unfold monomialSets dictionaryList
  rw [show dictionary toyπ = ([∅, {v301}, {v302}, {v311}, {v312}] :
    List (Finset (Var toyπ))).toFinset by decide]
  refine (List.toFinset_sort _ (by decide)).2 ?_
  let varOrder : LinearOrder (Var toyπ) := LinearOrder.lift'
    (fun v => (toLex (v.r, toLex (v.j, v.a)) : ℕ ×ₗ (ℕ ×ₗ ℕ)))
    (fun _ _ h => Subtype.ext h)
  let : LE (Var toyπ) := varOrder.toLE
  change [∅, {v301}, {v302}, {v311}, {v312}].Pairwise
    (fun (I J : Finset (Var toyπ)) => (toLex (I.card, I.sort) : ℕ ×ₗ List (Var toyπ)) ≤ toLex (J.card, J.sort))
  simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_implies, and_true, Finset.sort_empty, Finset.sort_singleton]
  decide

example : (monomialSets toyπ).length = 5 ∧ (monomialSets toyπ).head? = some ∅ := by
  rw [monomialSets_toyπ]; decide

/-- Encrypt the empty term, then the two coordinates' indicators in dictionary order. -/
theorem drawMonomials_toy (f : List (List ℕ)) :
    drawMonomials toyπ 35 f =
      ([∅, {v301}, {v302}, {v311}, {v312}] : List (Finset (Var toyπ))).mapM
        (fun I => drawEncrypt toyπ.t 35 (monomialValue toyπ f I)) := by
  rw [drawMonomials, monomialSets_toyπ]

/-- **Monomial units are looked up by set** (gate 1b external audit, group 2, finding 8): with the
distinct markers `10, …, 14` in the order of `monomialSets`, the empty set reads `10`, `{z_{3,0,2}}`
reads `12`, `{z_{3,1,2}}` reads `14`; a set of more than `g` variables reads the default `1`. -/
example : (TransitionData.toPublic toyπ ⟨15, 35, [], [], [10, 11, 12, 13, 14]⟩).monomials ∅ = 10 ∧
    (TransitionData.toPublic toyπ ⟨15, 35, [], [], [10, 11, 12, 13, 14]⟩).monomials {v302} = 12 ∧
    (TransitionData.toPublic toyπ ⟨15, 35, [], [], [10, 11, 12, 13, 14]⟩).monomials {v312} = 14 ∧
    (TransitionData.toPublic toyπ ⟨15, 35, [], [], [10, 11, 12, 13, 14]⟩).monomials
      {v301, v302} = 1 := by
  simp only [TransitionData.toPublic, monomialSets_toyπ]
  decide

/-- Toy transition parameters with **two primes in each set** (gate 1b external audit, group 2,
finding 8): `𝒫 = {7, 11}`, `ℛ = {3, 5}`, `d_3 = d_5 = 1`, so `V = 2 + 4 = 6`. -/
def toyπ2 : TransitionParams :=
  { t := 1, Kstar := 2, T := 0, w := fun _ => 1, P := {7, 11}, R := {3, 5}, d := fun _ => 1,
    W := fun _ => 3 }

/-- `ℛ` in increasing order. -/
theorem rList_toyπ2 : rList toyπ2 = [3, 5] := by
  simp only [rList, toyπ2]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

/-- `𝒫` in increasing order. -/
theorem pList_toyπ2 : pList toyπ2 = [7, 11] := by
  simp only [pList, toyπ2]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

/-- `K V = 2 · 6 = 12` lift coins per decryption polynomial: a read at `r` draws only the
`d_r (r - 1)` coins of `r`; drawing all `V` coins for each of the `K |ℛ|` reads would give `24`. -/
example : (decCoinKeys toyπ2).length = 12 ∧ pList toyπ2 = [7, 11] := by
  refine ⟨?_, pList_toyπ2⟩
  rw [decCoinKeys, pList_toyπ2, rList_toyπ2]
  rfl

/-- **Blocks are read by the position of `r` in `rList`**: with the blocks `(𝐀_3, 𝐀_5) = ((1), (4))`
and `(𝐲_3, 𝐲_5) = ((2), (3))`, the key reads `4` and `3` at `r = 5`, `1` and `2` at `r = 3` (reversed
blocks would swap them). -/
example : (TransitionData.toPublic toyπ2 ⟨15, 35, [[[1]], [[4]]], [[2], [3]], []⟩).A 5
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 ∧
    (TransitionData.toPublic toyπ2 ⟨15, 35, [[[1]], [[4]]], [[2], [3]], []⟩).A 3
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    (TransitionData.toPublic toyπ2 ⟨15, 35, [[[1]], [[4]]], [[2], [3]], []⟩).y 5
      ⟨0, by decide⟩ = 3 ∧
    (TransitionData.toPublic toyπ2 ⟨15, 35, [[[1]], [[4]]], [[2], [3]], []⟩).y 3
      ⟨0, by decide⟩ = 2 := by
  simp [TransitionData.toPublic, rList_toyπ2]

/-- The variable `z_{5,0,4}` of `toyπ2`. -/
def w504 : Var toyπ2 := ⟨(5, 0, 4), by decide⟩

/-- **The mask of `r` is read at the position of `r` in `rList`**: `z_{5,0,4}` is `1` at the masks
`(𝐟_3, 𝐟_5) = ((1), (4))` and `0` at the reversed masks. -/
example : monomialValue toyπ2 [[1], [4]] {w504} = 1 ∧ monomialValue toyπ2 [[4], [1]] {w504} = 0 := by
  simp [monomialValue, rList_toyπ2, w504, Var.r, Var.j, Var.a]

/-! ### Dec's pieces -/

theorem inv_eight_15 : ((8 : ℕ) : ZMod 15)⁻¹ = 2 :=
  ZMod.inv_eq_of_mul_eq_one 15 _ _ (by decide)

/-- `D_15 = 16` from the factors `3, 5` (`φ = 8`, `8^{-1} = 2` mod `15`), as `decExpOne 15`
(`φ(15) = 8` computed by the totient). -/
example : decExpOfFactors 3 5 = 16 ∧ decExpOne 15 = 16 := by
  have ht : Nat.totient 15 = 8 := by decide
  refine ⟨?_, ?_⟩
  · show (3 - 1) * (5 - 1) * ((((3 - 1) * (5 - 1) : ℕ) : ZMod (3 * 5))⁻¹).val = 16
    rw [show (3 - 1) * (5 - 1) = 8 from rfl, show 3 * 5 = 15 from rfl, inv_eight_15]
    rfl
  · simp only [decExpOne, decExp, ht, Int.cast_one, one_mul, inv_eight_15]
    rfl

/-- `c = [(1+15)^7]_{225} = 106` has plaintext `7`, in `[⌈15/4⌉, ⌊45/4⌋] = [4, 11]`: decoded bit
`1`. -/
example : laneBit 15 16 106 = true := by decide

/-- Negative controls: `c = 1 + 15 = 16` has plaintext `1` (decoded bit `0`); `3` is not a unit
modulo `225` and counts as `0`. -/
example : laneBit 15 16 16 = false ∧ laneBit 15 16 3 = false := by decide

/-- Majority with ties going to `0`. -/
example : majorityBit [true, true, false] = true ∧ majorityBit [true, false] = false ∧
    majorityBit [true, true, false, false] = false := by decide

/-! ### Good bundles -/

theorem not_isUnit_three_225 : ¬ IsUnit (3 : ZMod 225) := by
  rw [show (3 : ZMod 225) = ((3 : ℕ) : ZMod 225) by norm_num, ZMod.isUnit_iff_coprime]
  decide

theorem decodedBit_one : decodedBit 15 1 = false := by
  have h : plaintext 15 1 = 0 := by
    have hex : ∃ μ, IsPlaintext 15 1 μ := ⟨0, by norm_num, 1, isUnit_one, by simp⟩
    simp only [plaintext, hex, dite_true, Nat.find_eq_zero]
    exact ⟨by norm_num, 1, isUnit_one, by simp⟩
  simp [decodedBit, h, decodeBit]

/-- Seven good lanes (`1`, a unit with decoded bit `0`) out of eight: good for `0`. -/
example : GoodBundle 15 [1, 1, 1, 1, 1, 1, 1, 3] false := by
  simp [GoodBundle, not_isUnit_three_225, decodedBit_one]

/-- Negative control: six out of eight is not good. -/
example : ¬ GoodBundle 15 [1, 1, 1, 1, 1, 1, 3, 3] false := by
  simp [GoodBundle, not_isUnit_three_225, decodedBit_one]

/-- Negative control: the unit `1` decodes to `0`, so a bundle of it is not good for `1` (the
condition checks the decoded bit, not only unit status). -/
example : ¬ GoodBundle 15 [1] true := by
  simp [GoodBundle, decodedBit_one]

/-! ### Levelization -/

/-- A circuit with two inputs: `g₀ = NAND(x₀, x₁)` (layer 1), `g₁ = NAND(g₀, x₀)` (layer 2, dead),
`g₂ = NAND(g₀, x₁)` (layer 2, the output). -/
def toyCircuit : Circuit nandSignature 2 1 :=
  { program := ((Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 1]⟩).gate
      ⟨NandOp.nand, ![.gate 0, .input 0]⟩).gate ⟨NandOp.nand, ![.gate 0, .input 1]⟩
    outputs := ![.gate 2] }

/-- The gates of `toyCircuit`. -/
def g₀ : Fin toyCircuit.size := ⟨0, by decide⟩
/-- The dead gate. -/
def g₁ : Fin toyCircuit.size := ⟨1, by decide⟩
/-- The output gate. -/
def g₂ : Fin toyCircuit.size := ⟨2, by decide⟩

/-- The layers: largest number of gates on a path from an input. -/
example : layerOf toyCircuit (.gate g₀) = 1 ∧ layerOf toyCircuit (.gate g₁) = 2 ∧
    layerOf toyCircuit (.gate g₂) = 2 ∧ toyCircuit.depth = 2 := by decide

/-- The wires from which there is a path to the output: `g₂, g₀, x₀, x₁`. -/
def keptSet (w : Wire 2 toyCircuit.size) : Prop :=
  w = .gate g₂ ∨ w = .gate g₀ ∨ w = .input 0 ∨ w = .input 1

theorem kept_sub (w : Wire 2 toyCircuit.size) (h : Kept toyCircuit w) : keptSet w := by
  induction h with
  | refl => exact Or.inl rfl
  | tail hab hstep ih =>
    obtain ⟨g, rfl, k, rfl⟩ := hstep
    clear hab
    revert ih k
    revert g
    unfold keptSet
    decide

/-- The dead gate `g₁` is pruned. -/
theorem not_kept_g1 : ¬ Kept toyCircuit (.gate g₁) := fun h => by
  have := kept_sub _ h
  revert this
  unfold keptSet
  decide

/-- The gate `g₀` is kept (the output reads it). -/
theorem kept_g0 : Kept toyCircuit (.gate g₀) :=
  Relation.ReflTransGen.single ⟨g₂, rfl, 0, rfl⟩

/-- `x₁` is read at layers `1` and `2`: an identity node of its chain sits at layer `1`. -/
example : IsNode toyCircuit 2 (.input 1) 1 := by
  refine ⟨by norm_num, Or.inl ⟨1, rfl⟩, Or.inr (Or.inl ⟨by decide, ?_⟩)⟩
  classical
  have hmem : g₂ ∈ Finset.univ.filter fun g =>
      Kept toyCircuit (.gate g) ∧ GateReads toyCircuit g (.input 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Relation.ReflTransGen.refl, 1, rfl⟩
  have := Finset.le_sup (f := fun g => layerOf toyCircuit (.gate g)) hmem
  have h2 : layerOf toyCircuit (.gate g₂) = 2 := by decide
  unfold topConsumer
  omega

/-- Negative control: `x₀` is read at layer `2` only by the dead gate `g₁`, so after pruning it has
no chain node at layer `1` (without pruning it would). -/
example : ¬ IsNode toyCircuit 2 (.input 0) 1 := by
  classical
  rintro ⟨-, -, h | ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact absurd h (by decide)
  · have : topConsumer toyCircuit (.input 0) ≤ 1 := by
      unfold topConsumer
      refine Finset.sup_le fun g hg => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨hk, hr⟩ := hg
      revert hk hr
      fin_cases g
      · intro _ _; decide
      · intro hk; exact absurd hk not_kept_g1
      · intro _ hr; revert hr; unfold GateReads; decide
    omega
  · exact absurd h (by decide)

/-- Operands, types and values: `g₂` is a NAND node of `(g₀, x₁)` at layer `2`; the chain node of
`x₁` at layer `1` is an identity node; on `(1, 1)` the output is `NAND(NAND(1,1), 1) = 1`. -/
example : operandWires toyCircuit (.gate g₂) 2 = [.gate g₀, .input 1] ∧
    nodeType toyCircuit (.gate g₂) 2 = .nand ∧
    operandWires toyCircuit (.input 1) 1 = [.input 1] ∧ nodeType toyCircuit (.input 1) 1 = .ident ∧
    wireValue toyCircuit ![true, true] (.gate g₂) = true := by decide

/-- `nodeType` and `operandWires` are total: off its own layer a gate is read as an identity of its
own wire. Here `(g₀, 2)` is **not a node** (`not_isNode_g0_2`: `g₀`'s highest consumer is at layer `2`,
so its chain is empty), so this is the value of the total functions off the nodes, never read by
Eval; the identity node of an output chain is `outChain_toy` below. -/
example : nodeType toyCircuit (.gate g₀) 2 = .ident ∧
    operandWires toyCircuit (.gate g₀) 2 = [.gate g₀] := by decide

/-- `(g₀, 2)` is not a node at `L = 2`: not `g₀`'s own layer `1`, no chain (its highest consumer is at
layer `2`), not the output. -/
theorem not_isNode_g0_2 : ¬ IsNode toyCircuit 2 (.gate g₀) 2 := by
  classical
  rintro ⟨-, -, h | ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact absurd h (by decide)
  · have : topConsumer toyCircuit (.gate g₀) ≤ 2 := by
      unfold topConsumer
      refine Finset.sup_le fun g _ => ?_
      have : ∀ g : Fin toyCircuit.size, layerOf toyCircuit (.gate g) ≤ 2 := by decide
      exact this g
    omega
  · exact absurd h (by decide)

/-! ### Levelization: closure, the output node, the output chain -/

/-- **Closure of the levelization** (gate 1b pre-pass, `Closure.lean`): every operand of a node at
layer `k + 1` is a node at layer `k`, for every circuit and every `L`. This is the invariant Eval
relies on when it reads the operand bundles of layer `k` (`nodeBundle`); it would fail for a
levelization that dropped a disjunct of `IsNode` (no chain node below a far consumer), took the
operands of a chain node at the wire's own layer, or pruned a wire read by a kept gate.

Stated with the hypothesis `layer_arg_lt` (the wires a gate reads are shallower than the gate),
which is cslib-frontier's `Program.wireDepths_lines_lt`: its module
(`CslibFrontier.Computability.Circuit.Depth`) is not built for this project, so the hypothesis is
kept, and discharged on `toyCircuit` below (`layer_arg_lt_toy`, `isNode_operands_toy`). -/
theorem isNode_operands {ℓ : ℕ} (C : Circuit nandSignature ℓ 1)
    (layer_arg_lt : ∀ (g : Fin C.size) (a : Fin 2),
      layerOf C ((C.program.lines g).wires a) < layerOf C (.gate g))
    (L k : ℕ) (w : Wire ℓ C.size)
    (h : IsNode C L w (k + 1)) : ∀ w' ∈ operandWires C w (k + 1), IsNode C L w' k := by
  classical
  obtain ⟨hkL, hkept, hcase⟩ := h
  intro w' hw'
  cases w with
  | input i =>
    simp [operandWires] at hw'
    subst hw'
    refine ⟨by omega, Or.inl ⟨i, rfl⟩, ?_⟩
    rcases hcase with h0 | ⟨h1, h2⟩ | ⟨h3, h4⟩
    · simp [layerOf] at h0
    · by_cases hk : layerOf C (Wire.input i) = k
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hk : layerOf C (Wire.input i) = k
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inr ⟨h3, by omega⟩)
  | gate g =>
    by_cases hown : layerOf C (.gate g) = k + 1
    · -- a NAND node: its operands are the two argument wires
      have hkg : Kept C (.gate g) := by
        rcases hkept with ⟨i, hi⟩ | hk
        · cases hi
        · exact hk
      simp only [operandWires, hown, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hw'
      obtain ⟨a, rfl⟩ : ∃ a : Fin 2, w' = (C.program.lines g).wires a := by
        rcases hw' with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      have hlt := layer_arg_lt g a
      have hreads : GateReads C g ((C.program.lines g).wires a) := ⟨a, rfl⟩
      have hkeptArg : Kept C ((C.program.lines g).wires a) :=
        Relation.ReflTransGen.tail hkg ⟨g, rfl, hreads⟩
      refine ⟨by omega, Or.inr hkeptArg, ?_⟩
      by_cases hk : layerOf C ((C.program.lines g).wires a) = k
      · exact Or.inl hk.symm
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        have hmem : g ∈ Finset.univ.filter fun g' =>
            Kept C (.gate g') ∧ GateReads C g' ((C.program.lines g).wires a) := by
          simp [hkg, hreads]
        have := Finset.le_sup (f := fun g' => layerOf C (.gate g')) hmem
        unfold topConsumer
        omega
    · simp [operandWires, hown] at hw'
      subst hw'
      refine ⟨by omega, hkept, ?_⟩
      rcases hcase with h0 | ⟨h1, h2⟩ | ⟨h3, h4⟩
      · exact absurd h0.symm hown
      · by_cases hk : layerOf C (Wire.gate g) = k
        · exact Or.inl hk.symm
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · by_cases hk : layerOf C (Wire.gate g) = k
        · exact Or.inl hk.symm
        · exact Or.inr (Or.inr ⟨h3, by omega⟩)

/-- The hypothesis of `isNode_operands` holds on `toyCircuit`: every gate is deeper than the wires
it reads. -/
theorem layer_arg_lt_toy : ∀ (g : Fin toyCircuit.size) (a : Fin 2),
    layerOf toyCircuit ((toyCircuit.program.lines g).wires a) < layerOf toyCircuit (.gate g) := by
  decide

/-- **Closure on `toyCircuit`**, unconditionally: at every `L` and layer, the operands of a node one
layer up are nodes. -/
theorem isNode_operands_toy (L k : ℕ) (w : Wire 2 toyCircuit.size)
    (h : IsNode toyCircuit L w (k + 1)) :
    ∀ w' ∈ operandWires toyCircuit w (k + 1), IsNode toyCircuit L w' k :=
  isNode_operands toyCircuit layer_arg_lt_toy L k w h

/-- **The output node exists when the depth is at most `L`** (gate 1b pre-pass, `OutChain.lean`):
the output wire has a node at layer `L`, at its own layer or at the top of the output chain. Eval
returns the bundle of this node; a levelization without the output-chain disjunct of `IsNode` would
fail this for every circuit of depth `< L`. -/
theorem isNode_outWire {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (L : ℕ) (h : C.depth ≤ L) :
    IsNode C L (outWire C) L := by
  have hd : C.depth = layerOf C (outWire C) := by
    simp [Circuit.depth, Circuit.outputDepths, layerOf, outWire, Fin.foldl_succ, Fin.foldl_zero]
  refine ⟨le_rfl, Or.inr Relation.ReflTransGen.refl, ?_⟩
  rcases Nat.eq_or_lt_of_le (hd ▸ h) with h' | h'
  · exact Or.inl h'.symm
  · exact Or.inr (Or.inr ⟨rfl, h'⟩)

/-- **The output chain of `toyCircuit` at `L = 3`** (depth `2`): `(g₂, 3)` is a node, an identity
node of the chain that extends the output from its layer `2` to `L`. -/
theorem outChain_toy : IsNode toyCircuit 3 (.gate g₂) 3 ∧ nodeType toyCircuit (.gate g₂) 3 = .ident ∧
    operandWires toyCircuit (.gate g₂) 3 = [.gate g₂] :=
  ⟨⟨le_rfl, Or.inr Relation.ReflTransGen.refl, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩, by decide,
    by decide⟩

/-- Mutant: `IsNode` without the output chain (the third disjunct). -/
def IsNodeNoOutChain {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (L : ℕ) (w : Wire ℓ C.size)
    (k : ℕ) : Prop :=
  k ≤ L ∧ ((∃ i, w = Wire.input i) ∨ Kept C w) ∧
    (k = layerOf C w ∨ (layerOf C w < k ∧ k < topConsumer C w))

/-- **The mutant without the output chain is told apart**: it has no node `(g₂, 3)` at `L = 3`
(no gate reads the output, so its top consumer is `0`), so Eval would have no output bundle. -/
theorem mutant_isNodeNoOutChain : ¬ IsNodeNoOutChain toyCircuit 3 (.gate g₂) 3 := by
  classical
  have htop : topConsumer toyCircuit (.gate g₂) = 0 := by
    unfold topConsumer
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun g hg => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨-, hr⟩ := hg
    revert hr
    revert g
    unfold GateReads
    decide
  rintro ⟨-, -, h | ⟨-, h⟩⟩
  · revert h; decide
  · omega

/-- Negative control: at `L = 1`, below the depth `2`, the output has no node at layer `L`. -/
theorem not_isNode_outWire_toy_L1 : ¬ IsNode toyCircuit 1 (.gate g₂) 1 := by
  rintro ⟨-, -, h | ⟨h, -⟩ | ⟨-, h⟩⟩ <;> revert h <;> decide

/-- **No node above `L`** (gate 1b external audit, group 2, sanity table): at `L = 2` the output
`g₂` (layer `2`) has no node at layer `3`; only the cut `k ≤ L` excludes it, since the output-chain
disjunct holds there. (`not_isNode_outWire_toy_L1` does not test the cut: its output is too deep.) -/
theorem not_isNode_above_L : ¬ IsNode toyCircuit 2 (.gate g₂) 3 ∧
    (outWire toyCircuit = .gate g₂ ∧ layerOf toyCircuit (.gate g₂) < 3) :=
  ⟨fun h => absurd h.1 (by norm_num), by decide, by decide⟩

/-- **The number of lanes**: `ν` at the output node `(output, L)`, `ν_L` at every other node of a
positive layer (here the output's own node `(g₂, 2)` below `L = 3`); the input nodes of layer `0`
have one lane each (`evalLayers`). -/
theorem laneCount_toy (S : LevelledSetup) (lam : ℕ) :
    S.laneCount lam 3 toyCircuit (.gate g₂) 3 = (S.prm lam).nu ∧
    S.laneCount lam 3 toyCircuit (.gate g₂) 2 = nuL lam 3 := by
  constructor
  · unfold LevelledSetup.laneCount
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h)]
  · unfold LevelledSetup.laneCount
    rw [ite_eq_right_iff.mpr (fun h => absurd h.2 (by omega))]

/-! ### Enc's guard on a dummy key -/

/-- **Enc makes no draw on a dummy public key** (gate 1b pre-pass, note N2): with `pk = 0` it outputs
`4t` zeros without a request. Without this guard Enc would request a unit for the modulus `0`, which
is always exhausted (`Sanity.Samplers.unit_zero_exhaustion`), so no program reaching it along
answers its samplers can give would satisfy the hypothesis `DrawsAtMost` of `lem:samplers`(f) for
any `ε < 1` (`Sanity.Samplers.not_drawsAtMost_bitsThenUnitIfOne`; behind an answer that never
occurs it would not count, `Sanity.Samplers.drawsAtMost_bitsThenUnitIfNone`). -/
theorem enc_dummy (S : LevelledSetup) (lam : ℕ) (b : Bool) (h : S.Tests lam) :
    S.enc lam (.modulus 0) b = pure (List.replicate (4 * (S.prm lam).t) false) := by
  simp [LevelledSetup.enc, h]

/-! ### Lane selection -/

/-- A bundle of `8` lanes: `3` fair bits. Negative control: `6` lanes would use `2` bits (not
uniform on `6`; the scheme's bundles are powers of two). -/
example : selectIndex 8 = drawBits 3 ∧ selectIndex 6 = drawBits 2 := by
  constructor <;> rfl

/-! ### The clear branch, at `λ = 0` -/

/-- A toy setup: raw data `(α, θ, δ') = (1, 1, 1)`, not a template (`δ' = 1` leaves no `δ < 1` with
`δ' ≤ δ`), and generators of empty circuits; used only where the setup tests fail or are assumed. -/
def toySetup : LevelledSetup :=
  { alpha := 1, theta := 1, delta' := 1, nandGen := fun _ => ⟨0, []⟩,
    identGen := fun _ => ⟨0, []⟩ }

/-- At `λ = 0`, `t = ⌈⌈log 2⌉^1⌉ = 1 < 64`: the setup tests fail. -/
theorem toy_not_tests : ¬ toySetup.Tests 0 := fun h => by
  have ht := h.t_ge
  have hv : logLam 0 = 1 := by
    simpa [logLam] using Nat.clog_pow 2 1 (by norm_num)
  have : (params 1 1 1 0).t = ⌈((logLam 0 : ℕ) : ℝ) ^ (((1 : ℚ)) : ℝ)⌉₊ := rfl
  change 64 ≤ (params 1 1 1 0).t at ht
  rw [this, hv] at ht
  norm_num at ht

/-- On the clear branch: empty keys, `Enc(b) = b`, Dec reads the bit, Eval computes the circuit. -/
example (L : ℕ) (b : Bool) (c : List Bool) (C : Σ ℓ, Circuit nandSignature ℓ 1)
    (cs : List (List Bool)) :
    toySetup.keyGen 0 L = pure Keys.clear ∧ toySetup.enc 0 .empty b = pure [b] ∧
    toySetup.dec 0 .empty c = c.headD false ∧
    toySetup.eval 0 .empty C cs =
      pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0] := by
  simp [LevelledSetup.keyGen, LevelledSetup.enc, LevelledSetup.dec, LevelledSetup.eval,
    toy_not_tests]

/-- On the clear branch the view and the chain-ordered view are the same fixed view. -/
example (L : ℕ) (b : Bool) :
    toySetup.view 0 L b = pure ⟨.empty, .empty, [b]⟩ ∧
    toySetup.chainView 0 L b = pure ⟨.empty, .empty, [b]⟩ := by
  simp [LevelledSetup.view, LevelledSetup.chainView, LevelledSetup.keyGen, LevelledSetup.enc,
    toy_not_tests, Keys.clear]

/-! ### The order of Eval's tests (`ab9760e4`, delta-audit repair N2) -/

/-- **On the clear branch Eval computes the circuit in the clear, whatever its evaluation key**
(`cons:levelled` at `ab9760e4`: "Only Eval also computes `ν_L`, and only after two tests, in this
order: if a setup test fails, it outputs as on the clear branch below; if its evaluation key is the
dummy `evk = 0` of step 1 of KeyGen, it outputs as specified there. On any other evaluation key ...
it then reads `L` from the key"). For every setup at which the tests fail, every evaluation key (the
empty one, the dummy `0`, and an ordinary key of any number of boundary moduli) gives
`C(b_1, …, b_ℓ)`: Eval does not read `L` there. (The dummy key on the ordinary branch:
`eval_dummy`.) -/
theorem eval_clear_any_key (S : LevelledSetup) (lam : ℕ) (h : ¬ S.Tests lam)
    (evk : EvaluationKey) (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    S.eval lam evk C cs =
      pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0] := by
  simp [LevelledSetup.eval, h]

/-- On the clear branch the second input's five-bit word is evaluated using its first bit. -/
theorem clear_eval_overlong :
    let C : Σ ℓ, Circuit nandSignature ℓ 1 := ⟨2, toyCircuit⟩
    let cs := [[false], [true, false, false, false, false]]
    toySetup.eval 0 .empty C cs = pure [false] ∧
      toySetup.eval 0 .empty C (cs.map fun c => c.take 1) = pure [false] ∧
      toySetup.eval 0 .empty C cs ≠
        pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).getLastD false) 0] ∧
      toySetup.eval 0 .empty C cs ≠ toySetup.eval 0 .empty C (cs.map fun c => c.take 0) := by
  simp only [LevelledSetup.eval, ite_eq_right toy_not_tests]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    change (pure [false] : DrawComp (List Bool)) ≠ pure [true] <;>
    intro h <;>
    exact (by decide : [false] ≠ [true]) ((PFunctor.FreeM.pure_inj _ _).mp h)

open Classical in
/-- Mutant: an Eval that tests for the dummy key before the setup tests (the other order). -/
noncomputable def evalDummyFirst (S : LevelledSetup) (lam : ℕ) (evk : EvaluationKey)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) : DrawComp (List Bool) :=
  match evk with
  | .zero => pure (List.replicate (4 * (S.prm lam).t * (S.prm lam).nu) false)
  | _ => S.eval lam evk C cs

/-- **Negative control: the order of the two tests is pinned.** At `λ = 0`, where the tests fail for
`toySetup`, Eval on the evaluation key `0` outputs the one bit `C(b_1, …, b_ℓ)`; the mutant that
tests for the dummy key first outputs `4tν` zeros, a word of length divisible by `4`, so not one
bit. -/
theorem mutant_evalDummyFirst (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    toySetup.eval 0 .zero C cs =
        pure [C.2.eval nandInterpretation (fun i => (cs.getD i []).headD false) 0] ∧
      toySetup.eval 0 .zero C cs ≠ evalDummyFirst toySetup 0 .zero C cs := by
  refine ⟨eval_clear_any_key toySetup 0 toy_not_tests _ C cs, fun h => ?_⟩
  rw [eval_clear_any_key toySetup 0 toy_not_tests] at h
  simp only [evalDummyFirst] at h
  have := congrArg List.length ((PFunctor.FreeM.pure_inj _ _).mp h)
  simp only [List.length_cons, List.length_nil, List.length_replicate, Nat.mul_assoc] at this
  generalize (toySetup.prm 0).t * (toySetup.prm 0).nu = m at this
  omega

/-! ### The number of lanes, with `toySetup` -/

/-- Mutant: `laneCount` with `ν` and `ν_L` swapped. -/
noncomputable def laneCountSwapped (S : LevelledSetup) (lam L : ℕ) {ℓ : ℕ}
    (C : Circuit nandSignature ℓ 1) (w : Wire ℓ C.size) (k : ℕ) : ℕ := by
  classical
  exact if w = outWire C ∧ k = L then nuL lam L else (S.prm lam).nu

/-- **The swap is told apart**: for `toySetup` at `λ = 0` (`v = 1`) and `L = 3`, the output node has
`ν = 2^{⌈log 8192⌉} = 8192` lanes and the node below it `ν_3 = 2^{⌈log 20480⌉} = 32768`; the swapped
mutant gives `32768` at the output node. -/
theorem mutant_laneCountSwapped :
    toySetup.laneCount 0 3 toyCircuit (.gate g₂) 3 = 8192 ∧
    toySetup.laneCount 0 3 toyCircuit (.gate g₂) 2 = 32768 ∧
    laneCountSwapped toySetup 0 3 toyCircuit (.gate g₂) 3 = 32768 := by
  have hv : logLam 0 = 1 := by
    simpa [logLam] using Nat.clog_pow 2 1 (by norm_num)
  have hnu : (toySetup.prm 0).nu = 8192 := by
    show (params 1 1 1 0).nu = 8192
    rw [show (params 1 1 1 0).nu = 2 ^ Nat.clog 2 (4096 * (logLam 0 ^ 2 + 1)) by
      simp only [params], hv]
    norm_num
  have hnuL : nuL 0 3 = 32768 := by
    rw [nuL, hv]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [(laneCount_toy toySetup 0).1, hnu]
  · rw [(laneCount_toy toySetup 0).2, hnuL]
  · unfold laneCountSwapped
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h), hnuL]

/-! ### The IND-CPA interface -/

/-- The public word decodes back to the public key. -/
theorem pkOfWord_encPublicPart (pk : PublicKey) (evk : EvaluationKey) :
    pkOfWord (encPublicPart (pk, evk)) = pk := by
  unfold pkOfWord
  split
  · next h => rw [encPublicPart.injective (Classical.choose_spec h)]
  · next h => exact absurd ⟨_, rfl⟩ h

/-- Negative control: distinct public keys give distinct public words. -/
example : encPublicPart (.modulus 15, .zero) ≠ encPublicPart (.modulus 35, .zero) := by
  intro h
  have := congrArg pkOfWord h
  rw [pkOfWord_encPublicPart, pkOfWord_encPublicPart] at this
  cases this

/-! ### The ordinary branch under the setup tests (gate 1b, round 2, group 2, finding 3)

Under `h : S.Tests λ` the parameters are not computed: only `t ≥ 64` (`SetupTests.t_ge`) and
`ν = 2^{⌈log(4096(v²+1))⌉} ≥ 4096` are used. -/

/-- The circuit with one input and no gate, whose output is its input wire. -/
def idCircuit : Circuit nandSignature 1 1 := { program := Program.empty, outputs := ![.input 0] }

/-- `ν ≥ 4096` at every `λ` (`ν = 2^{⌈log(4096(v²+1))⌉}`, `def:params`). -/
theorem nu_ge (S : LevelledSetup) (lam : ℕ) : 4096 ≤ (S.prm lam).nu := by
  have h : (S.prm lam).nu = 2 ^ Nat.clog 2 (4096 * (logLam lam ^ 2 + 1)) := by
    show (params _ _ _ lam).nu = _
    simp only [params]
  rw [h]
  calc 4096 ≤ 4096 * (logLam lam ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ Nat.clog 2 (4096 * (logLam lam ^ 2 + 1)) := Nat.le_pow_clog (by norm_num) _

/-- A number below `2^k` written with `k` bits reads back as itself. -/
theorem natOfBits_writeBits {k c : ℕ} (hc : c < 2 ^ k) : natOfBits (writeBits k c) = c := by
  rw [writeBits, Sanity.Samplers.natOfBits_ofFn, Sanity.Samplers.ofBits_testBit hc]

/-- `writeBits k c` has `k` bits. -/
theorem length_writeBits (k c : ℕ) : (writeBits k c).length = k := by simp [writeBits]

/-- In the word of `ν` copies of `c` written with `k` bits, the `k` bits from position `k i`
(`i < ν`) are `c` written with `k` bits. -/
theorem lane_replicate (k ν c i : ℕ) (hi : i < ν) :
    (((List.replicate ν c).flatMap (writeBits k)).drop (k * i)).take k = writeBits k c := by
  induction i generalizing ν with
  | zero =>
    obtain ⟨ν, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
    rw [List.replicate_succ, List.flatMap_cons, Nat.mul_zero, List.drop_zero,
      List.take_left' (length_writeBits k c)]
  | succ i ih =>
    obtain ⟨ν, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
    rw [List.replicate_succ, List.flatMap_cons,
      show k * (i + 1) = (writeBits k c).length + k * i by rw [length_writeBits]; ring,
      List.drop_length_add_append]
    exact ih ν (by omega)

/-- Reading the `ν` lanes of `k` bits of the word of `ν` copies of `c < 2^k` (as Dec does) gives `c`
in every lane. -/
theorem lanes_replicate (k ν c : ℕ) (hc : c < 2 ^ k) (f : ℕ → Bool) :
    (List.ofFn fun i : Fin ν =>
      f (natOfBits ((((List.replicate ν c).flatMap (writeBits k)).drop (k * i)).take k))) =
      List.replicate ν (f c) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_ofFn, List.getElem_replicate]
  rw [lane_replicate k ν c n (by simpa using h1), natOfBits_writeBits hc]

/-- The majority of `n ≥ 1` copies of a bit is that bit. -/
theorem majorityBit_replicate (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    majorityBit (List.replicate n b) = b := by
  cases b
  · simp [majorityBit, List.count_replicate]
  · simp [majorityBit]
    omega

/-- **Eval on a key with one boundary modulus** (`L = 0`): under the setup tests, on the evaluation
key with boundary moduli `[M]` (whatever its other fields), the circuit `idCircuit` and one input
word `w`, Eval outputs `ν` copies of the first `4t` bits of `w` read modulo `M²` written with `4t` bits each (pass 6: "`ν` copies of
`[c_i]_{M_0²}`"). It pins `L = |boundary| - 1` at one modulus (a mutant reading `L` as the number of
boundary moduli would take the layered branch here, whose output is a run of Lane; not computed),
the modulus `M_0²` of the reduction, and the `ν` lanes of `4t` bits. -/
theorem eval_oneModulus (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) (M : ℕ)
    (inner keyBits : List (List ℕ)) (trans : List (List TransitionData)) (w : List Bool) :
    S.eval lam (.key ⟨[M], inner, keyBits, trans⟩) ⟨1, idCircuit⟩ [w] =
      pure ((List.replicate (S.prm lam).nu (readInputResidue (S.prm lam).t M w)).flatMap
        (writeBits (4 * (S.prm lam).t))) := by
  simp [LevelledSetup.eval, h, idCircuit, outWire]

/-- **Negative control: Eval reduces modulo `M²` at `L = 0`.** With `M = 3` and the input word
`10` (four bits), Eval outputs `ν` copies of `[10]_9 = 1`; the pass-5 Eval, which copied `c_i`,
would output `ν` copies of `10`, a different word (its first lane reads `10`, not `1`). -/
theorem eval_oneModulus_mod (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam)
    (inner keyBits : List (List ℕ)) (trans : List (List TransitionData)) :
    S.eval lam (.key ⟨[3], inner, keyBits, trans⟩) ⟨1, idCircuit⟩ [writeBits 4 10] =
      pure ((List.replicate (S.prm lam).nu 1).flatMap (writeBits (4 * (S.prm lam).t))) ∧
    (List.replicate (S.prm lam).nu 1).flatMap (writeBits (4 * (S.prm lam).t)) ≠
      (List.replicate (S.prm lam).nu 10).flatMap (writeBits (4 * (S.prm lam).t)) := by
  have ht : 64 ≤ (S.prm lam).t := h.t_ge
  have hν : 0 < (S.prm lam).nu := by have := nu_ge S lam; omega
  have hread : readInputResidue (S.prm lam).t 3 (writeBits 4 10) = 1 := by
    unfold readInputResidue
    rw [List.take_of_length_le (by simp [writeBits]; omega)]
    decide
  refine ⟨by rw [eval_oneModulus S lam h, hread], fun heq => ?_⟩
  have h1 := lane_replicate (4 * (S.prm lam).t) (S.prm lam).nu 1 0 hν
  have h10 := lane_replicate (4 * (S.prm lam).t) (S.prm lam).nu 10 0 hν
  rw [heq, h10] at h1
  have := congrArg natOfBits h1
  have hlt : ∀ c, c ≤ 10 → c < 2 ^ (4 * (S.prm lam).t) := fun c hc =>
    lt_of_lt_of_le (by omega : c < 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [natOfBits_writeBits (hlt 10 le_rfl), natOfBits_writeBits (hlt 1 (by norm_num))] at this
  omega

/-- **Dec on an output of Eval at `L = 0`**: under the setup tests, with `sk = (p, q)`, `pq ≠ 0` and
`(pq)² ≤ 2^{4t}`, Dec of the output of `eval_oneModulus` (key `[pq]`) is the bit of the lane
`[w]_{(pq)²}`: Dec reads `ν` lanes of `4t` bits at the offsets `4tk`, each is that lane, and the
majority of `ν ≥ 1` equal bits is that bit. A Dec reading lanes of another width or at other
offsets than the `4t`-bit blocks Eval writes, or decrypting under another modulus than `pq`, would
fail this for some `p, q, w` (no such mutant is separated on an explicit instance here: the lane
bits of a real key are not computed). -/
theorem dec_eval_oneModulus (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) (p q : ℕ)
    (hpq : p * q ≠ 0) (hpq2 : (p * q) ^ 2 ≤ 2 ^ (4 * (S.prm lam).t))
    (inner keyBits : List (List ℕ)) (trans : List (List TransitionData)) (w : List Bool) :
    S.dec lam (.factors p q) ((List.replicate (S.prm lam).nu (readInputResidue (S.prm lam).t (p * q) w)).flatMap
        (writeBits (4 * (S.prm lam).t))) =
      laneBit (p * q) (decExpOfFactors p q) (readInputResidue (S.prm lam).t (p * q) w) ∧
    S.eval lam (.key ⟨[p * q], inner, keyBits, trans⟩) ⟨1, idCircuit⟩ [w] =
      pure ((List.replicate (S.prm lam).nu (readInputResidue (S.prm lam).t (p * q) w)).flatMap
        (writeBits (4 * (S.prm lam).t))) := by
  refine ⟨?_, eval_oneModulus S lam h _ inner keyBits trans w⟩
  have hc : readInputResidue (S.prm lam).t (p * q) w < 2 ^ (4 * (S.prm lam).t) :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpq2
  simp only [LevelledSetup.dec, h, ite_true, hpq, ite_false]
  rw [lanes_replicate _ _ _ hc, majorityBit_replicate _ (by have := nu_ge S lam; omega)]

/-- **Eval on a dummy key** (`evk = 0`): under the setup tests, `4tν` zero bits, for every circuit and
input words. Negative control: this is not the `4t` zeros of one lane (Enc's output on a dummy key),
since `t ≥ 64` and `ν ≥ 4096`; an Eval writing one lane would break `thm:levelled-correct`(ii). -/
theorem eval_dummy (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam)
    (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    S.eval lam .zero C cs = pure (List.replicate (4 * (S.prm lam).t * (S.prm lam).nu) false) ∧
      4 * (S.prm lam).t * (S.prm lam).nu ≠ 4 * (S.prm lam).t := by
  refine ⟨by simp [LevelledSetup.eval, h], fun heq => ?_⟩
  have ht : 64 ≤ (S.prm lam).t := h.t_ge
  have hν := nu_ge S lam
  nlinarith

/-- **Dec on a dummy key** (`sk = (0, 0)`): under the setup tests, `false` on every word. -/
theorem dec_dummy (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) (c : List Bool) :
    S.dec lam (.factors 0 0) c = false := by
  simp [LevelledSetup.dec, h]

/-- Mutant: Dec without the guard `pq = 0` of a dummy key. -/
noncomputable def decNoGuard (S : LevelledSetup) (lam p q : ℕ) (c : List Bool) : Bool :=
  majorityBit (List.ofFn fun k : Fin (S.prm lam).nu =>
    laneBit (p * q) (decExpOfFactors p q)
      (natOfBits ((c.drop (4 * (S.prm lam).t * k)).take (4 * (S.prm lam).t))))

/-- Modulo `N = 0`, the lane `1` is a "unit" (`gcd(1, 0) = 1`) with decoded bit `1`. -/
theorem laneBit_zero_one : laneBit 0 (decExpOfFactors 0 0) 1 = true := by
  decide

/-- **Negative control: the guard of a dummy key is needed.** Under the setup tests, on the word of
`ν` copies of `1` (`ν` lanes of `4t` bits, each the number `1`), Dec with `sk = (0, 0)` outputs
`false`
(`dec_dummy`), while the mutant without the guard (`decNoGuard`) outputs `true`. -/
theorem mutant_decNoGuard (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) :
    decNoGuard S lam 0 0
        ((List.replicate (S.prm lam).nu 1).flatMap (writeBits (4 * (S.prm lam).t))) = true ∧
      S.dec lam (.factors 0 0)
        ((List.replicate (S.prm lam).nu 1).flatMap (writeBits (4 * (S.prm lam).t))) = false := by
  have ht : 64 ≤ (S.prm lam).t := h.t_ge
  refine ⟨?_, dec_dummy S lam h _⟩
  have h1 : 1 < 2 ^ (4 * (S.prm lam).t) := Nat.one_lt_two_pow (by omega)
  rw [decNoGuard, lanes_replicate _ _ 1 h1, laneBit_zero_one,
    majorityBit_replicate _ (by have := nu_ge S lam; omega)]

/-! ### Dec on a mixed word (gate 1b external audit, group 2, finding 7 and instance A2) -/

/-- **The `k`-bit blocks of a word of `k`-bit numbers**: in `xs.flatMap (writeBits k)`, the `k` bits
from position `k i` (`i < |xs|`) are the `i`-th number written with `k` bits, for any list `xs`. -/
theorem lane_flatMap (k : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    ((xs.flatMap (writeBits k)).drop (k * i)).take k = writeBits k (xs.getD i 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [List.take_left' (length_writeBits k x)]
    | succ i =>
      rw [show k * (i + 1) = (writeBits k x).length + k * i by rw [length_writeBits]; ring,
        List.drop_length_add_append]
      simpa using ih i (by simpa using hi)

/-- Reading the `n = |xs|` lanes of `k` bits of the word of `xs` (numbers below `2^k`), as Dec does,
gives the numbers of `xs`, in order. -/
theorem lanes_flatMap (k n : ℕ) (xs : List ℕ) (hn : xs.length = n) (hxs : ∀ c ∈ xs, c < 2 ^ k)
    (f : ℕ → Bool) :
    (List.ofFn fun i : Fin n =>
      f (natOfBits (((xs.flatMap (writeBits k)).drop (k * i)).take k))) = xs.map f := by
  apply List.ext_getElem (by simp [hn])
  intro m h1 h2
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, List.getElem_map]
  rw [lane_flatMap k xs m (by omega), List.getD_eq_getElem _ _ (by omega),
    natOfBits_writeBits (hxs _ (List.getElem_mem _))]

/-- `D_15 = 16` from the factors `(3, 5)`. -/
theorem decExpOfFactors_3_5 : decExpOfFactors 3 5 = 16 := by
  show (3 - 1) * (5 - 1) * ((((3 - 1) * (5 - 1) : ℕ) : ZMod (3 * 5))⁻¹).val = 16
  rw [show (3 - 1) * (5 - 1) = 8 from rfl, show 3 * 5 = 15 from rfl, inv_eight_15]
  rfl

/-- Mutant: Dec reading the block at offset `0` (the first lane) for every lane. -/
noncomputable def decOffsetZero (S : LevelledSetup) (lam p q : ℕ) (c : List Bool) : Bool :=
  majorityBit (List.ofFn fun _ : Fin (S.prm lam).nu =>
    laneBit (p * q) (decExpOfFactors p q) (natOfBits (c.take (4 * (S.prm lam).t))))

/-- **Dec reads every lane at its own offset** (gate 1b external audit, group 2, finding 7): under the
setup tests, with `sk = (3, 5)` (`N = 15`, `D = 16`; a valid input of the algorithm, not a key of
KeyGen), on the word whose first lane is `16 = 1 + 15` (plaintext `1`, decoded bit `0`) and whose
other `ν - 1` lanes are `106 = [(1+15)^7]_{225}` (plaintext `7`, decoded bit `1`), Dec outputs `1`
(`ν - 1 > ν/2`); the mutant reading offset `0` for every lane outputs `0`. On the repeated words of
`dec_eval_oneModulus` the two agree. -/
theorem dec_mixed (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam) :
    S.dec lam (.factors 3 5)
        ((16 :: List.replicate ((S.prm lam).nu - 1) 106).flatMap (writeBits (4 * (S.prm lam).t))) =
      true ∧
    decOffsetZero S lam 3 5
        ((16 :: List.replicate ((S.prm lam).nu - 1) 106).flatMap (writeBits (4 * (S.prm lam).t))) =
      false := by
  have ht : 64 ≤ (S.prm lam).t := h.t_ge
  have hν := nu_ge S lam
  have hlt : ∀ c ∈ 16 :: List.replicate ((S.prm lam).nu - 1) 106,
      c < 2 ^ (4 * (S.prm lam).t) := by
    intro c hc
    have hc' : c ≤ 106 := by
      simp only [List.mem_cons, List.mem_replicate] at hc
      omega
    exact lt_of_lt_of_le (by omega : c < 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen : (16 :: List.replicate ((S.prm lam).nu - 1) 106).length = (S.prm lam).nu := by
    simp; omega
  refine ⟨?_, ?_⟩
  · simp only [LevelledSetup.dec, h, ite_true, show (3 : ℕ) * 5 ≠ 0 by norm_num, ite_false]
    rw [lanes_flatMap _ _ _ hlen hlt, decExpOfFactors_3_5]
    simp only [List.map_cons, List.map_replicate, show laneBit (3 * 5) 16 16 = false by decide,
      show laneBit (3 * 5) 16 106 = true by decide]
    simp [majorityBit]
    omega
  · have hb := lane_flatMap (4 * (S.prm lam).t) (16 :: List.replicate ((S.prm lam).nu - 1) 106) 0
      (by omega)
    rw [Nat.mul_zero, List.drop_zero] at hb
    rw [decOffsetZero, hb,
      show (16 :: List.replicate ((S.prm lam).nu - 1) 106).getD 0 0 = 16 from rfl,
      natOfBits_writeBits (hlt 16 List.mem_cons_self), decExpOfFactors_3_5,
      show laneBit (3 * 5) 16 16 = false by decide]
    simp [majorityBit, List.count_replicate]

/-! ### Lane and encrypted key bits -/

private def fixedLaneAnswers : SamplerRequest → Option ℕ
  | .bits _ => some 0
  | _ => none

private def markedTransition (N N' marker : ℕ) : TransitionData := ⟨N, N', [], [], [marker]⟩

private def markedKey : EvalKey :=
  ⟨[3, 5, 7], [],
    [[10], [12], [14]],
    [[markedTransition 11 13 17], [markedTransition 23 29 31, markedTransition 29 7 37],
      [markedTransition 41 43 47]]⟩

/-- With the fixed oracle selecting `19` on every draw, the second transition layer passes
modulus `5` to the circuit generator and supplies `laneRun` with encrypted input bits `[12]`
and the transition row marked `31` and `37`. -/
private theorem lane_uses_layer (S : LevelledSetup) (lam : ℕ) :
    let t := (S.prm lam).t
    let powers := List.ofFn fun i : Fin (4 * t) => squarings 5 (19 : ZMod (5 ^ 2)) i
    OracleComp.interpret (m := Id) fixedLaneAnswers (S.lane lam markedKey 1 .ident [[19]]) =
      OracleComp.interpret (m := Id) fixedLaneAnswers
        (laneRun (S.tp lam) (S.prm lam).Gamma
          (fun h => (([markedTransition 23 29 31, markedTransition 29 7 37] :
            List TransitionData).getD h default).toPublic (S.tp lam))
          (S.identGen (t, 5, List.replicate 33 powers)) [12]) := by
  have selected : OracleComp.interpret (m := Id) fixedLaneAnswers
      (([[19]] : List (List ℕ)).mapM fun B => (List.range 33).mapM fun _ => selectLane B) =
        [List.replicate 33 19] := by
    rfl
  dsimp only
  rw [LevelledSetup.lane, OracleComp.interpret_bind, selected]
  generalize laneRun (S.tp lam) (S.prm lam).Gamma = run
  rfl

/-- In a depth-two key, layer one's encrypted bits come from the exponent of the middle
boundary modulus and use the first encryption modulus of layer one. This pins both positions
when the boundary moduli and inner layers differ. -/
private theorem keyGen_uses_boundary_exponent (S : LevelledSetup) (lam : ℕ) (h : S.Tests lam)
    (possible : SamplerRequest → Set (Option ℕ)) (keys : Keys)
    (hkeys : keys ∈ OracleComp.supportWith possible (S.keyGen lam 2))
    (ek : EvalKey) (hek : keys.evk = .key ek) :
    let Γ := (S.prm lam).Gamma
    let N := if 0 < Γ then (ek.inner.getD 1 []).headD 0 else ek.boundary.getD 2 0
    ek.keyBits.getD 1 [] ∈ OracleComp.supportWith possible
      (drawKeyBits (S.prm lam).t N fun i => (decExpOne (ek.boundary.getD 1 0)).testBit i) := by
  simp only [LevelledSetup.keyGen, ite_eq_left h, OracleComp.mem_supportWith_bind_iff] at hkeys
  obtain ⟨_, -, _, -, hkeys⟩ := hkeys
  split at hkeys
  · next boundary inner _ _ =>
    simp only [show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil, pure_bind,
      bind_assoc, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hkeys
    obtain ⟨_, _, bits, hbits, _, _, _, _, rfl⟩ := hkeys
    cases hek
    simp only [show List.range (2 + 1) = [0, 1, 2] from rfl, List.map_cons,
      List.getD_cons_succ, List.getD_cons_zero]
    let Γ := (S.prm lam).Gamma
    let M (i : ℕ) := modOf (boundary.getD i (0, 0))
    let modulusAt (j : ℕ) := if j < Γ then modOf ((inner.getD 1 []).getD j (0, 0)) else M 2
    change bits ∈ OracleComp.supportWith possible
      (drawKeyBits (S.prm lam).t (if 0 < Γ then ((List.range Γ).map modulusAt).headD 0 else M 2)
        fun i => (decExpOne (M 1)).testBit i)
    have hdraw : bits ∈ OracleComp.supportWith possible
        (drawKeyBits (S.prm lam).t (modulusAt 0) fun i => (decExpOne (M 1)).testBit i) := hbits
    by_cases hp : 0 < Γ
    · have hN : ((List.range Γ).map modulusAt).headD 0 = modulusAt 0 := by
        simp [List.headD_eq_head?_getD, List.head?_range, Nat.ne_of_gt hp]
      simpa only [hp, ite_true, hN] using hdraw
    · simpa only [modulusAt, hp, ite_false] using hdraw
  · have hdummy : keys = Keys.dummy := hkeys
    subst keys
    cases hek

/-! ### KeyGen's secret key (gate 1b external audit, group 2, finding 10) -/

/-- **KeyGen's secret key factors the last boundary modulus**: under the setup tests, in every output
of KeyGen with an evaluation key `ek` and `sk = (p, q)`, with any answers to the requests (so for
the capped and the exact runs), `ek` has `L + 1` boundary moduli `M_0, …, M_L` and `M_L = p q`. A
KeyGen that kept the factors of `M_0`, or of another boundary modulus, fails this at `L ≥ 1` on the
outputs where the two moduli differ; the checks at `L = 0` above cannot tell. -/
theorem keyGen_boundary_factors (S : LevelledSetup) (lam L : ℕ) (h : S.Tests lam)
    (possible : SamplerRequest → Set (Option ℕ)) (keys : Keys)
    (hk : keys ∈ OracleComp.supportWith possible (S.keyGen lam L)) (ek : EvalKey) (p q : ℕ)
    (hevk : keys.evk = .key ek) (hsk : keys.sk = .factors p q) :
    ek.boundary.length = L + 1 ∧ ek.boundary.getD L 0 = p * q := by
  simp only [LevelledSetup.keyGen, ite_eq_left h, OracleComp.mem_supportWith_bind_iff] at hk
  obtain ⟨bnd, -, inn, -, hk⟩ := hk
  split at hk
  · next bnd' inn' _ _ =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hk
    obtain ⟨keyBits, -, trans, -, rfl⟩ := hk
    simp only [EvaluationKey.key.injEq] at hevk
    simp only [SecretKey.factors.injEq] at hsk
    subst hevk
    obtain ⟨rfl, rfl⟩ := hsk
    simp [modOf]
  · have : keys = _ := hk
    subst this
    cases hevk

/-- The same for the scheme's run (capped samplers). -/
theorem keyGen_run_boundary_factors (S : LevelledSetup) (lam L : ℕ) (h : S.Tests lam) (keys : Keys)
    (hk : keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support) (ek : EvalKey) (p q : ℕ)
    (hevk : keys.evk = .key ek) (hsk : keys.sk = .factors p q) :
    ek.boundary.length = L + 1 ∧ ek.boundary.getD L 0 = p * q := by
  rw [Sanity.Samplers.support_run] at hk
  exact keyGen_boundary_factors S lam L h _ keys hk ek p q hevk hsk

/-! ### The input word boundary of the ordinary evaluator -/

theorem input_truncation : readInputResidue 1 3 [false, false, false, false, true] = 0 := by decide

example : readInputResidue 1 3 [true, true, true, true] = 6 := by decide

theorem layer_zero_inputs (S : LevelledSetup) (lam L ℓ : ℕ) (ek : EvalKey)
    (C : Circuit nandSignature ℓ 1) (cs : List (List Bool)) :
    S.evalLayers lam ek L C cs 0 = pure (fun w => match w with
      | .input i => [readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i [])]
      | .gate _ => []) := rfl

theorem depth_zero_inputs (S : LevelledSetup) (lam : ℕ) (tests : S.Tests lam) (ek : EvalKey)
    (hdepth : ek.boundary.length = 1) (C : Σ ℓ, Circuit nandSignature ℓ 1)
    (i : Fin C.1) (hout : outWire C.2 = .input i) (cs : List (List Bool)) :
    S.eval lam (.key ek) C cs =
      pure ((List.replicate (S.prm lam).nu
        (readInputResidue (S.prm lam).t (ek.boundary.getD 0 0) (cs.getD i []))).flatMap
          (writeBits (4 * (S.prm lam).t))) := by
  simp only [LevelledSetup.eval, ite_eq_left tests, hdepth, Nat.sub_self, ite_true, hout]

/-- Each field clips its own draws, after sampling its matrix and dense noise coordinates. -/
theorem masked_draw_schedule (P : SchemeParams) (x : ℕ → Bool) :
    drawMasked P x = (do
      let π := P.toTransitionParams
      let rows ← (rList π).mapM fun r => do
        let A ← (List.range (4 * π.t)).mapM fun _ =>
          (List.range (π.d r)).mapM fun _ => drawField π.t r
        let mask ← (List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)
        let f := capMask (P.w r) mask
        pure (A, f, maskedExponent π.t r A f x)
      pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))) := rfl

end LevelledHE.Sanity.Levelled

end
