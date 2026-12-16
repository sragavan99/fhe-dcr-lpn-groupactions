module

public import LevelledHE.Defs.AppCircuit
public import LevelledHE.Statements.lem_adder
public import LevelledHE.Statements.lem_levelize
public import LevelledHE.Statements.lem_multiplier
public import LevelledHE.Statements.lem_decoder
public import LevelledHE.Statements.lem_majority
public import LevelledHE.Statements.lem_dec_circuit
public import LevelledHE.Statements.lem_primorial
public import LevelledHE.Statements.lem_dyadic_primes
public import CslibFrontier.Foundations.Data.BitString.Binary
public import LevelledHE.Sanity.Moduli
public import LevelledHE.Sanity.Paillier

/-!
# Sanity checks for `Defs/AppCircuit.lean`

For each definition of `Defs/AppCircuit.lean`: a check on a small instance. Most also have a
negative control, showing that a plausible wrong definition gives a different answer:
`nandInterpretation`, the constant wires of `NandCircuit.eval`, `NandCircuit.depth`, `bitsOf`,
`paramΓ`, `IsDecList`, `dec`, `encLeveledCircuit`, `encNandCircuitMulti`, `encLaneCircuitInput`,
the inputs of the comparison and levelizer generators, `laneNandFn`, `laneIdentFn` and
`IsLaneCircuitGenerator`. `NandOp`, `nandSignature`, `encLevelGate`, `encNandCircuit`,
`encDecoderInput`, `paramΛ`, `paramH` and `selectedProduct` are checked by explicit values only (the
last also through the controls of `dec`).

- `nandInterpretation`: the NAND truth table; it is not AND.
- `NandCircuit.eval` and the constant wires: wire `m` carries `0`, wire `m + 1` carries `1`, at no
  gate and depth `0`; a gate may read a constant wire.
- `NandCircuit.depth`: counts every path, also through dead gates, unlike cslib's `Circuit.depth`.
- `bitsOf`: least significant bit first (not most significant first); every input word is the
  representation of a number below `2^u`, so "for all `ξ < 2^u`" ranges over all inputs.
- A half adder: the clauses of `lem:adder` hold at `u = 1` (the bounds and correctness asked of
  the generators' outputs are satisfiable, with the constant wires used in part (b));
  `lem:levelize`'s clauses hold for the one-gate circuit at `D = 2`. The polynomial-time
  certificates of the generators are not checked: exhibiting a machine for a family of circuits is
  the fills' work, too heavy for a sanity check.
- The uniform forms of `lem:adder`, `lem:multiplier` and `lem:levelize` give a circuit with the
  required bounds and correctness for each width, comparison threshold or levelization input.
- `paramΓ`, `paramΛ`, `paramH` at `t = 64`. The ceiling gives `Γ(64) = 19774`. The floor of the
  logarithm would give `15553`.
- `IsDecList`, `selectedProduct`, `dec`: on the toy modulus `N = 35 = 5·7` (for `t = 3`, not an
  admissible `t ≥ 64`; only to exercise the definitions), with `c_i = [(1+N)^{2^i}]_{N²}` and `x`
  the bits of `μ`, the selected product (an integer, not reduced: `36 · 281 = 10116` at `μ = 9`) is
  congruent to `(1+N)^μ` modulo `N²`, and `dec` is the decoded bit of `μ` for every `μ < 35`; with
  `⌊N/4⌋` in place of `⌈N/4⌉`, with the bits reversed, or without the reduction modulo `N²`, it is
  not.
- `encLevelGate`, `encLeveledCircuit`, `encNandCircuit`, `encNandCircuitMulti`, `encDecoderInput`,
  `encLaneCircuitInput`: explicit code words (two for `encLaneCircuitInput`, which differ when the
  outer list is reversed); the number of inputs (and of outputs) is in unary;
  on admissible inputs the generators' input lengths lie between `t` and `32(t+1)²` (decoder) or
  `4224(t+1)²` (lane circuits), so polynomial time in the input length is polynomial time in `t`.
  The comparison's input `(u, ϖ)` has length between `u` and `3u + 2` for `ϖ ≤ 2^u`, and the
  levelizer's input is at least as long as `D`, the input wires and the gate count of the circuit.
- `laneNandFn`, `laneIdentFn`: on the toy modulus `N = 35` at `t = 3`, with halves that decode
  differently, the NAND-type lane function is `NAND(1, 0) = 1`, and `NAND(1, 1) = 0` on halves
  that both decode to `1`; the identity-type one is the majority of the first `33` decryptions.
  With AND in place of NAND, with both majorities over the first half, or with the threshold `16`
  (on a half with `16` decryptions `1`) or `18` (on halves with exactly `17` decryptions `1`, the
  `17`th in the last position of each half) in place of the majority of `33`, they are not; the
  identity-type function is also checked on exactly `33` lists, the input of its generator.
- `IsLaneCircuitGenerator`: its spec with the named lane functions is equivalent to the spec with
  the functions written out, by unpacking the fields of the structure and unfolding the two
  functions (the named functions are equal to the written-out ones by `rfl`). Negative control:
  generators of empty circuits do not satisfy it (using the modulus for `t = 64` of
  `Sanity/Moduli.lean`, which also shows that every hypothesis set of the form
  `64 ≤ t ∧ IsModulus t N` is satisfiable).
- The uniform statements `lem_adder`, `lem_multiplier`, `lem_levelize`: transcription checks
  (`Iff.rfl` against the statements written out), which pin the input encodings: `u` and `D` in
  unary (a binary `D` would make `lem_levelize` false: `D` levels cannot be written in time
  polynomial in `log D`), `ϖ` in binary (needed by `lem:decoder`, whose thresholds exceed
  `2^{4t-6}`).
- `lem_decoder`, `lem_majority`, `lem_dec_circuit`, `lem_primorial`, `lem_dyadic_primes`:
  transcription checks too (gate 1a external audit, group 4), with `Λ` and the majority written
  out, the powers parenthesized (`c ^ (2 ^ i)`) and the real exponents written with explicit casts.
  The exponent of `lem:dec-circuit`(a) is pinned numerically: on the toy modulus (outside
  `t ≥ 64`; only to show that the formula discriminates) its equation holds at `c = 386`, of
  plaintext `11`, and fails with `(c ^ 2) ^ i` in place of `c ^ (2 ^ i)`. The prime products of
  `lem:primorial` and `lem:dyadic-primes` at small arguments, against an interval with its left end
  included.
-/

@[expose] public section

namespace LevelledHE.Sanity.AppCircuit

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM LevelledHE

/-! ### The NAND gate -/

/-- The NAND truth table. -/
example : ∀ a b : Bool, nandInterpretation NandOp.nand ![a, b] = !(a && b) := by decide

/-- Negative control: NAND is not AND. -/
example : nandInterpretation NandOp.nand ![true, true] ≠ (true && true) := by decide

/-! ### Small circuits: evaluation, constant wires, size and depth -/

/-- `¬x = NAND(x, x)`: one gate. -/
def notGate : NandCircuit 1 1 :=
  { program := Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 0]⟩
    outputs := ![.gate 0] }

example : ∀ x : Fin 1 → Bool, notGate.eval x 0 = !x 0 := by decide
example : notGate.size = 1 ∧ notGate.depth = 1 := by decide

/-- The constant wire for `b`, as the output of a circuit with no input and no gate. -/
def constWire (b : Bool) : NandCircuit 0 1 :=
  { program := Program.empty
    outputs := ![.input (if b then 1 else 0)] }

/-- Wire `m` carries `0`, wire `m + 1` carries `1`, and they cost no gate and have depth `0`. -/
example : ∀ b : Bool, (constWire b).eval ![] 0 = b ∧ (constWire b).size = 0 ∧
    (constWire b).depth = 0 := by decide

/-- Negative control: the constant wire `m` does not carry `1`. -/
example : (constWire false).eval ![] 0 ≠ true := by decide

/-- A gate reading a constant wire: `NAND(x, 1) = ¬x`. -/
def notViaConst : NandCircuit 1 1 :=
  { program := Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 2]⟩
    outputs := ![.gate 0] }

example : ∀ x : Fin 1 → Bool, notViaConst.eval x 0 = !x 0 := by decide

/-- A dead chain of two gates; the output is the input wire itself. -/
def deadChain : NandCircuit 1 1 :=
  { program := (Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 0]⟩).gate
      ⟨NandOp.nand, ![.gate 0, .gate 0]⟩
    outputs := ![.input 0] }

/-- `NandCircuit.depth` is the largest number of gates on any path: here `2`. -/
example : deadChain.depth = 2 ∧ deadChain.size = 2 := by decide

/-- Negative control: cslib's `Circuit.depth` counts only paths to the output, here `0`. -/
example : Circuit.depth deadChain = 0 := by decide

/-! ### Numbers as wires -/

/-- `6 = 0·1 + 1·2 + 1·4`: least significant bit first. -/
example : bitsOf 3 6 = ![false, true, true] := by decide

/-- Negative control: not most significant bit first. -/
example : bitsOf 3 6 ≠ ![true, true, false] := by decide

/-- Every input word is the representation of a number below `2^u`, so a statement for all
`ξ < 2^u` covers every input. -/
theorem exists_bitsOf_eq {u : ℕ} (x : Fin u → Bool) : ∃ ξ < 2 ^ u, bitsOf u ξ = x :=
  ⟨BitString.equivFin u x, (BitString.equivFin u x).isLt,
    funext fun i => BitString.testBit_equivFin x i⟩

/-! ### The clauses of `lem:adder` at `u = 1`, and those of `lem:levelize` on one gate

`lem:adder`, `lem:multiplier` and `lem:levelize` ask for generators with polynomial-time
certificates. A check of the full uniform form would exhibit a machine for a family of circuits,
which is the fills' work; the checks here are weaker: the bounds and correctness asked of a
generator's output at one admissible input are satisfiable. -/

/-- A half adder: `s₀ = ξ₀ ⊕ ζ₀` (four gates, depth `3`) and `c₁ = ξ₀ ∧ ζ₀` (sharing the first
gate). -/
def halfAdder : NandCircuit (1 + 1) (1 + 1) :=
  { program :=
      ((((Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 1]⟩).gate
        ⟨NandOp.nand, ![.input 0, .gate 0]⟩).gate
        ⟨NandOp.nand, ![.input 1, .gate 0]⟩).gate
        ⟨NandOp.nand, ![.gate 1, .gate 2]⟩).gate
        ⟨NandOp.nand, ![.gate 0, .gate 0]⟩
    outputs := ![.gate 3, .gate 4] }

/-- The clauses of `lem:adder` at `u = 1` are satisfiable (what the generators must output at
`u = 1` and at `(1, ϖ)` exists): part (a) by the half adder, part (b) by a bare wire, the input for
`ϖ = 1` and the constant `0` for `ϖ = 2`. Weaker than the uniform form: no machine is exhibited. -/
theorem lem_adder_one :
    (∃ C : NandCircuit (1 + 1) (1 + 1),
      C.size ≤ 3 * 1 ^ 2 + 10 * 1 ∧ C.depth ≤ 2 * Nat.clog 2 1 + 6 ∧
      ∀ ξ ζ : ℕ, ξ < 2 ^ 1 → ζ < 2 ^ 1 →
        C.eval (Fin.append (bitsOf 1 ξ) (bitsOf 1 ζ)) = bitsOf (1 + 1) (ξ + ζ)) ∧
    (∀ ϖ : ℕ, 1 ≤ ϖ → ϖ ≤ 2 ^ 1 →
      ∃ C : NandCircuit 1 1,
        C.size ≤ 3 * 1 ^ 2 + 10 * 1 ∧ C.depth ≤ 2 * Nat.clog 2 1 + 6 ∧
        ∀ ξ : ℕ, ξ < 2 ^ 1 → C.eval (bitsOf 1 ξ) 0 = decide (ϖ ≤ ξ)) := by
  refine ⟨⟨halfAdder, by decide, by decide, fun ξ ζ hξ hζ => ?_⟩, fun ϖ h1 h2 => ?_⟩
  · interval_cases ξ <;> interval_cases ζ <;> decide
  obtain rfl | rfl : ϖ = 1 ∨ ϖ = 2 := by omega
  · exact ⟨⟨Program.empty, ![.input 0]⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨Program.empty, ![.input 1]⟩, by decide, by decide, by decide⟩

/-- Negative control: the half adder does not output the bits most significant first. -/
example : halfAdder.eval (Fin.append (bitsOf 1 1) (bitsOf 1 0)) ≠ ![false, true] := by decide

/-- One NAND gate on two inputs. -/
def oneNand : NandCircuit 2 1 :=
  { program := Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 1]⟩
    outputs := ![.gate 0] }

/-- `oneNand` with `2` levels: level `1` holds the identities of the inputs and the two constant
gates (as in the paper's proof of `lem:levelize`), level `2` the NAND. -/
def oneNandLevelled : LeveledCircuit :=
  ⟨2, [[.id 0, .id 1, .const false, .const true], [.nand 0 1]]⟩

/-- The clauses of `lem:levelize` for `oneNand` (depth `1 = D - 1`) at `D = 2`: what the levelizer
must output at `(2, ⟨2 + 2, oneNand⟩)` exists. Weaker than the uniform form: no machine is
exhibited. -/
example : oneNand.depth ≤ 2 - 1 ∧ oneNandLevelled.levels = 2 ∧ oneNandLevelled.inputs = 2 ∧
    oneNandLevelled.size ≤ (oneNand.size + 2 + 2) * 2 ∧
    oneNandLevelled.Computes fun x => oneNand.eval (fun i => x.getD i false) 0 := by
  refine ⟨by decide, rfl, rfl, by decide, by unfold LeveledCircuit.WellFormed; decide, rfl,
    fun x hx => ?_⟩
  match x, hx with
  | [a, b], _ => cases a <;> cases b <;> rfl

/-- Negative control: with the two levels swapped, the circuit is not well formed (the identities
of level `2` read wire `1` of a level with one wire), and its top level has four wires; so it does
not compute `oneNand`. Each of the two clauses of `Computes` rejects it. -/
example : ¬ (⟨2, [[.nand 0 1], [.id 0, .id 1, .const false, .const true]]⟩ :
      LeveledCircuit).WellFormed ∧
    (⟨2, [[.nand 0 1], [.id 0, .id 1, .const false, .const true]]⟩ : LeveledCircuit).width 2 = 4 ∧
    ¬ (⟨2, [[.nand 0 1], [.id 0, .id 1, .const false, .const true]]⟩ : LeveledCircuit).Computes
      fun x => oneNand.eval (fun i => x.getD i false) 0 := by
  refine ⟨by unfold LeveledCircuit.WellFormed; decide, rfl, ?_⟩
  rintro ⟨_, hw, _⟩
  exact absurd hw (by decide)

/-- Negative control isolating the well-formedness clause: `⟨2, [[NAND(0, 1)], [id 1]]⟩` has one wire
at its top level, and that wire reads wire `1` of a level with one wire (a default read, `false` on
every input). It is not well formed, and only that clause of `Computes` rejects it: the other two
hold for the constant function `false`. -/
example : ¬ (⟨2, [[.nand 0 1], [.id 1]]⟩ : LeveledCircuit).WellFormed ∧
    (⟨2, [[.nand 0 1], [.id 1]]⟩ : LeveledCircuit).width 2 = 1 ∧
    (∀ x : List Bool, (⟨2, [[.nand 0 1], [.id 1]]⟩ : LeveledCircuit).valuesAt x 2 = [false]) ∧
    ¬ (⟨2, [[.nand 0 1], [.id 1]]⟩ : LeveledCircuit).Computes fun _ => false := by
  refine ⟨by unfold LeveledCircuit.WellFormed; decide, rfl, fun x => rfl, ?_⟩
  rintro ⟨hw, _, _⟩
  revert hw; unfold LeveledCircuit.WellFormed; decide

/-! ### Pointwise consequences of the uniform gadget statements

Paper-v2 gives polynomial-time constructions for all three lemmas in `app_circuit.tex`. L12′
records the choice to formalize the uniform forms. The checks below omit the uniformity clauses
and retain the bounds and correctness of each generated circuit. -/

/-- The uniform `lem:adder` gives, for each `u ≥ 1`, a circuit for (a) and, for each `ϖ`, a
circuit for (b), with the paper's bounds. -/
theorem lem_adder_pointwise (h : Statements.lem_adder) : ∀ u : ℕ, 1 ≤ u →
    (∃ C : NandCircuit (u + u) (u + 1),
      C.size ≤ 3 * u ^ 2 + 10 * u ∧ C.depth ≤ 2 * Nat.clog 2 u + 6 ∧
      ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
        C.eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf (u + 1) (ξ + ζ)) ∧
    (∀ ϖ : ℕ, 1 ≤ ϖ → ϖ ≤ 2 ^ u →
      ∃ C : NandCircuit u 1,
        C.size ≤ 3 * u ^ 2 + 10 * u ∧ C.depth ≤ 2 * Nat.clog 2 u + 6 ∧
        ∀ ξ : ℕ, ξ < 2 ^ u → C.eval (bitsOf u ξ) 0 = decide (ϖ ≤ ξ)) := by
  obtain ⟨⟨adder, -, hadder⟩, cmp, -, hcmp⟩ := h
  exact fun u hu => ⟨⟨adder u, hadder u hu⟩, fun ϖ h1 h2 => ⟨cmp (u, ϖ), hcmp u ϖ hu h1 h2⟩⟩

/-- The uniform `lem:multiplier` gives, for each `u ≥ 8`, a circuit with the paper's bounds. -/
theorem lem_multiplier_pointwise (h : Statements.lem_multiplier) : ∀ u : ℕ, 8 ≤ u →
    ∃ C : NandCircuit (u + u) u,
      C.size ≤ 4 * u ^ 3 ∧ C.depth ≤ 2 + Nat.clog 2 u * (2 * Nat.clog 2 u + 6) ∧
      ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
        C.eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf u (ξ * ζ % 2 ^ u) := by
  obtain ⟨mult, -, hmult⟩ := h
  exact fun u hu => ⟨mult u, hmult u hu⟩

/-- The uniform `lem:levelize` gives, for each `D ≥ 2` and each circuit of depth at most `D - 1`,
a circuit with levels with the paper's bounds. -/
theorem lem_levelize_pointwise (h : Statements.lem_levelize) :
    ∀ D m : ℕ, 2 ≤ D → ∀ C : NandCircuit m 1, C.depth ≤ D - 1 →
      ∃ L : LeveledCircuit, L.levels = D ∧ L.inputs = m ∧ L.size ≤ (C.size + m + 2) * D ∧
        L.Computes fun x => C.eval (fun i => x.getD i false) 0 := by
  obtain ⟨levelize, -, hlev⟩ := h
  exact fun D m hD C hC => ⟨levelize (D, ⟨m + 2, C⟩), hlev D m hD C hC⟩

/-! ### Parameters -/

private theorem clog_4160 : Nat.clog 2 4160 = 13 :=
  le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num))
    (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)))

/-- The tighter depth bound uses the ceiling and includes the output identity layer. -/
theorem paramGamma64 : paramΓ 64 = 19774 := by
  simp only [paramΓ, show 64 * (64 + 1) = 4160 from rfl, clog_4160]
  decide

example : 9 * Nat.log 2 (64 * (64 + 1)) ^ 3 + 1 = 15553 ∧ paramΓ 64 ≠ 15553 := by
  rw [paramGamma64]; decide

/-- The depth bound is included in the shared size budget. -/
theorem paramH64 : paramH 64 = 427835860241692409460608 := by
  rw [paramH, paramGamma64]
  decide

example : Nat.clog 2 6 = 3 ∧ Nat.clog 2 1 = 0 ∧ Nat.clog 2 8 = 3 := by decide

example : paramΛ 64 = 65537 := rfl

/-! ### `dec_{N,c}` on a toy modulus -/

/-- The toy modulus `35 = 5 · 7` for `t = 3`: two distinct primes in `[4, 8)`. -/
example : IsModulus 3 35 :=
  ⟨5, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- `c_i = [(1 + 35)^{2^i}]_{35²} = 1 + 35 [2^i]_{35}` for `i < 12`. -/
def list35 : List ℕ := [36, 71, 141, 281, 561, 1121, 1016, 806, 386, 771, 316, 631]

example : list35 = List.ofFn fun i : Fin 12 => 1 + 35 * (2 ^ (i : ℕ) % 35) := by decide

/-- `list35` is a list of `4t = 12` integers in `[0, 35²)`. -/
example : IsDecList 3 35 list35 := by unfold IsDecList; decide

/-- Negative control: an entry equal to `N²` is not allowed. -/
example : ¬ IsDecList 3 35 (1225 :: list35.tail) := by unfold IsDecList; decide

/-- With `x` the bits of `μ`, the selected product is congruent to `(1 + N)^μ ≡ 1 + Nμ` modulo `N²`,
so `dec` is the decoded bit of the plaintext `μ`, for every `μ < 35`. -/
example : ∀ μ < 35, dec 3 35 list35 (bitsOf (4 * 3) μ) = decodeBit 35 μ := by decide

/-- The selected product is an integer, not reduced: at `μ = 9 = 2^0 + 2^3` it is
`c_0 c_3 = 36 · 281 = 10116`, which is congruent to `(1 + 35)^9 ≡ 1 + 35 · 9 = 316` modulo `35²`
without being equal to it. -/
example : selectedProduct 3 list35 (bitsOf (4 * 3) 9) = 36 * 281 ∧ 36 * 281 = 10116 ∧
    10116 % 35 ^ 2 = 1 + 35 * 9 ∧ (1 + 35) ^ 9 % 35 ^ 2 = 1 + 35 * 9 := by decide

/-- The boundary cases: `μ = 9 = ⌈35/4⌉` and `μ = 26 = ⌊3·35/4⌋` decode to `1`, `μ = 8` and
`μ = 27` to `0`. -/
example : dec 3 35 list35 (bitsOf (4 * 3) 9) = true ∧ dec 3 35 list35 (bitsOf (4 * 3) 26) = true ∧
    dec 3 35 list35 (bitsOf (4 * 3) 8) = false ∧ dec 3 35 list35 (bitsOf (4 * 3) 27) = false := by
  decide

/-- Negative control: with `⌊N/4⌋` in place of `⌈N/4⌉`, `μ = 8` would decode to `1`. -/
example : decide (1 + 35 * (35 / 4) ≤ selectedProduct 3 list35 (bitsOf (4 * 3) 8) % 35 ^ 2 ∧
    selectedProduct 3 list35 (bitsOf (4 * 3) 8) % 35 ^ 2 ≤ 1 + 35 * (3 * 35 / 4)) = true := by
  decide

/-- Negative control: reading the bits of `μ = 9` most significant first gives `0`, not its decoded
bit `1`. -/
example : dec 3 35 list35 (fun i => bitsOf (4 * 3) 9 i.rev) ≠ decodeBit 35 9 := by decide

/-- Negative control: without the reduction modulo `N²`, `μ = 9` would decode to `0`. -/
example : decide (1 + 35 * ((35 + 3) / 4) ≤ selectedProduct 3 list35 (bitsOf (4 * 3) 9) ∧
    selectedProduct 3 list35 (bitsOf (4 * 3) 9) ≤ 1 + 35 * (3 * 35 / 4)) = false := by
  decide

/-- Selecting the first entry of a valid decoder list gives `350 ∈ [316, 911]`, so `dec` accepts.
A unit guard rejects the same residue because `gcd(350, 1225) = 175`. -/
theorem dec_accepts_nonunit :
    let c := 350 :: List.replicate 11 1
    let x := bitsOf (4 * 3) 1
    IsDecList 3 35 c ∧ selectedProduct 3 c x = 350 ∧ dec 3 35 c x = true ∧
      (decide (Nat.Coprime (selectedProduct 3 c x % 35 ^ 2) (35 ^ 2)) && dec 3 35 c x) = false := by
  unfold IsDecList
  decide

/-! ### Encodings -/

/-- Gates: a tag (`false`; `true, false`; `true, true`) and the fields. -/
example : encLevelGate (.nand 0 1) = [false, false, true] ∧
    encLevelGate (.id 2) = [true, false, false, true] ∧
    encLevelGate (.const true) = [true, true, true] := by decide

/-- A circuit with levels: the number of inputs in unary (framed), then the levels. -/
example : encLeveledCircuit ⟨2, [[.nand 0 1]]⟩ =
    [true, true, true, true, false, true, true, true, false, true, true, true, false, true, true,
      true, true, true, false, false] := by decide

/-- Negative control: the number of inputs is in unary, not binary: `5` inputs and no level take
`2 · 5 + 1` bits. -/
example : (encLeveledCircuit ⟨5, []⟩).length = 2 * 5 + 1 ∧
    (encLeveledCircuit ⟨5, []⟩).length ≠ 2 * (encNat 5).length + 1 := by decide

/-- An appendix circuit: its `1 + 2` input wires in unary (framed), its gate (empty operation word,
two framed binary wire numbers, all framed), its output wire. -/
example : encNandCircuit ⟨1 + 2, notGate⟩ =
    [true, true, true, true, true, true, false, true, true, true, false, true, true, true, false,
      true, true, true, false, true, false, false, true, true, true, true, false] := by decide

/-- The decoder's input `(t, N, c) = (2, 5, [3])`: `t` in unary, `N` and `c` in binary. -/
example : encDecoderInput (2, 5, [3]) =
    [true, true, true, true, false, true, true, true, false, true, true, false, true, true, true,
      true, false] := by decide

/-- The lane-circuit generators' input `(t, N, cs) = (2, 0, [[], [0]])`: `t` in unary (framed:
`11110`), `N = 0` in binary (the empty word, framed: `0`), then the list of lists, each list framed
(`[]` as `0`; `[0]`, the framed empty word `0`, framed as `100`). Negative control: reversing the
outer list keeps the length but changes the word (`… 0 100 0` against `… 0 0 100`), so the order of
the lists is in the code. -/
example : encLaneCircuitInput (2, 0, [[], [0]]) =
      [true, true, true, true, false, false, false, true, false, false] ∧
    encLaneCircuitInput (2, 0, [[0], []]) =
      [true, true, true, true, false, false, true, false, false, false] := by decide

/-- An appendix circuit with any number of outputs: the number of outputs in unary (framed), then
the circuit's code with that many outputs; for `notGate`, `1` output, then the code above. -/
example : encNandCircuitMulti ⟨1, 1 + 2, notGate⟩ =
    [true, true, false, true, true, true, true, true, true, false, true, true, true, false, true,
      true, true, false, true, true, true, false, true, false, false, true, true, true, true,
      false] := by decide

example : encNandCircuitMulti ⟨1, 1 + 2, notGate⟩ =
    [true, true, false] ++ encNandCircuit ⟨1 + 2, notGate⟩ := rfl

/-- The half adder as the adder generator's output at `u = 1` (`⟨u + 1, u + u + 2, _⟩`): its code
starts with its `2` outputs in unary, framed. -/
example : (encNandCircuitMulti ⟨1 + 1, 1 + 1 + 2, halfAdder⟩).take 5 =
    [true, true, true, true, false] := by decide

/-- A circuit with no input and no gate whose `5` outputs are the constant wire `0`. -/
def zeros5 : NandCircuit 0 5 := Circuit.wiring nandSignature fun _ => 0

example : zeros5.eval ![] = fun _ => false := by decide

/-- Negative control: the number of outputs is in unary, not binary: `5` outputs take `2 · 5 + 1`
bits before the circuit's code. -/
example : (encNandCircuitMulti ⟨5, 0 + 2, zeros5⟩).length =
      2 * 5 + 1 + (Circuit.encCircuit encNandOp 5 ⟨0 + 2, zeros5⟩).length ∧
    (encNandCircuitMulti ⟨5, 0 + 2, zeros5⟩).length ≠
      2 * (encNat 5).length + 1 + (Circuit.encCircuit encNandOp 5 ⟨0 + 2, zeros5⟩).length := by
  decide

/-- The comparison generator's input `(u, ϖ) = (2, 3)`: `u` in unary (framed), `ϖ` in binary. -/
example : encProd encUnary encNat (2, 3) = [true, true, true, true, false, true, true] := by decide

/-- The levelizer's input `(D, ⟨m + 2, C⟩) = (2, ⟨2 + 2, oneNand⟩)`: `D` in unary (framed), then the
circuit's code. -/
example : encProd encUnary encNandCircuit (2, ⟨2 + 2, oneNand⟩) =
    [true, true, true, true, false] ++ encNandCircuit ⟨2 + 2, oneNand⟩ := rfl

/-- Negative control: `D` is in unary, not binary: `D = 5` takes `2 · 5 + 1` bits before the
circuit's code. -/
example : (encProd encUnary encNandCircuit (5, ⟨2 + 2, oneNand⟩)).length =
      2 * 5 + 1 + (encNandCircuit ⟨2 + 2, oneNand⟩).length ∧
    (encProd encUnary encNandCircuit (5, ⟨2 + 2, oneNand⟩)).length ≠
      2 * (encNat 5).length + 1 + (encNandCircuit ⟨2 + 2, oneNand⟩).length := by decide

private theorem length_encNat_le {a n : ℕ} (h : a < 2 ^ n) : (encNat a).length ≤ n := by
  change a.bits.length ≤ n
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 h

private theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

private theorem lt_of_isModulus {t N : ℕ} (h : IsModulus t N) : N < 2 ^ (2 * t) := by
  obtain ⟨p, q, -, -, -, -, hp, -, hq, rfl⟩ := h
  calc p * q < 2 ^ t * 2 ^ t := Nat.mul_lt_mul'' hp hq
    _ = 2 ^ (2 * t) := by rw [← pow_add]; ring_nf

private theorem length_encList_decList_le {t N : ℕ} {c : List ℕ} (hN : IsModulus t N)
    (hc : IsDecList t N c) : (encList encNat c).length ≤ 4 * t * (2 * (4 * t) + 1) := by
  have hN2 : N ^ 2 ≤ 2 ^ (4 * t) := by
    have := lt_of_isModulus hN
    calc N ^ 2 ≤ (2 ^ (2 * t)) ^ 2 := Nat.pow_le_pow_left this.le 2
      _ = 2 ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have := length_encList_le encNat c (4 * t) fun a ha =>
    length_encNat_le (lt_of_lt_of_le (hc.2 a ha) hN2)
  rwa [hc.1] at this

/-- On every admissible input, the decoder generator's input has length between `t` and
`32 (t + 1)²`. -/
theorem length_encDecoderInput {t N : ℕ} {c : List ℕ} (hN : IsModulus t N) (hc : IsDecList t N c) :
    t ≤ (encDecoderInput (t, N, c)).length ∧
      (encDecoderInput (t, N, c)).length ≤ 32 * (t + 1) ^ 2 := by
  have h1 := length_encNat_le (lt_of_isModulus hN)
  have h2 := length_encList_decList_le hN hc
  simp only [Cslib.Encoding.encProd_apply, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate]
  constructor
  · omega
  · nlinarith

/-- On every admissible input with at most `66` lists, the lane-circuit generators' input has length
between `t` and `4224 (t + 1)²`. -/
theorem length_encLaneCircuitInput {t N : ℕ} {cs : List (List ℕ)} (hN : IsModulus t N)
    (hlen : cs.length ≤ 66) (hcs : ∀ c ∈ cs, IsDecList t N c) :
    t ≤ (encLaneCircuitInput (t, N, cs)).length ∧
      (encLaneCircuitInput (t, N, cs)).length ≤ 4224 * (t + 1) ^ 2 := by
  have h1 := length_encNat_le (lt_of_isModulus hN)
  have h2 := length_encList_le (encList encNat) cs (4 * t * (2 * (4 * t) + 1)) fun c hc =>
    length_encList_decList_le hN (hcs c hc)
  have h3 : cs.length * (2 * (4 * t * (2 * (4 * t) + 1)) + 1) ≤
      66 * (2 * (4 * t * (2 * (4 * t) + 1)) + 1) := Nat.mul_le_mul_right _ hlen
  simp only [Cslib.Encoding.encProd_apply, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate]
  constructor
  · omega
  · nlinarith

/-- On every admissible input (`ϖ ≤ 2^u`), the comparison generator's input `(u, ϖ)` has length
between `u` and `3u + 2`, so polynomial time in the input length is polynomial time in `u`. -/
theorem length_encComparisonInput {u ϖ : ℕ} (h : ϖ ≤ 2 ^ u) :
    u ≤ (encProd encUnary encNat (u, ϖ)).length ∧
      (encProd encUnary encNat (u, ϖ)).length ≤ 3 * u + 2 := by
  have hu : 0 < 2 ^ u := Nat.two_pow_pos u
  have h1 : (encNat ϖ).length ≤ u + 1 := length_encNat_le (by rw [pow_succ]; omega)
  simp only [Cslib.Encoding.encProd_apply, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate]
  omega

/-- The levelizer's input `(D, ⟨n, C⟩)` is at least as long as `D`, as the number `n` of input wires
and as the gate count of `C`. So the bound `(G₀ + m + 2) D` of `lem:levelize` on the output's gate
count is at most the square of the input length: a polynomial-time levelizer has the time to write
its output. -/
theorem le_length_encLevelizeInput (D : ℕ) (c : Σ n, Circuit nandSignature n 1) :
    D ≤ (encProd encUnary encNandCircuit (D, c)).length ∧
      c.1 ≤ (encProd encUnary encNandCircuit (D, c)).length ∧
      c.2.size ≤ (encProd encUnary encNandCircuit (D, c)).length := by
  have h1 : c.1 ≤ (encNandCircuit c).length := by
    have := Circuit.le_length_encCircuit encNandOp c
    exact this
  have h2 : c.2.size ≤ (encNandCircuit c).length := by
    have := Circuit.size_le_length_encCircuit encNandOp c
    exact this
  simp only [Cslib.Encoding.encProd_apply, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate]
  omega

/-! ### The lane functions on the toy modulus

At `t = 3` and `N = 35` (not admissible; only to exercise the definitions), with `list35` (which
decodes the bits `x` of `9` to `1`) and `ones35` (selected product `1`, which decodes every `x` to
`0`). -/

/-- `12` entries `1`: a list of `4t = 12` integers in `[0, 35²)` whose selected product is `1`. -/
def ones35 : List ℕ := List.replicate 12 1

/-- The input `x`: the `12` bits of `9`, least significant first. -/
def bits9 : List Bool := List.ofFn (bitsOf 12 9)

example : bits9 = [true, false, false, true, false, false, false, false, false, false, false,
    false] := by decide

example : dec 3 35 list35 (fun i => bits9.getD i false) = true ∧
    dec 3 35 ones35 (fun i => bits9.getD i false) = false := by decide

/-- Halves that decode differently: `33` copies of `list35` (decode `1`), then `33` of `ones35`
(decode `0`). -/
def mixedLists : List (List ℕ) := List.replicate 33 list35 ++ List.replicate 33 ones35

/-- `16` copies of `list35`, `17` of `ones35`, then `33` of `list35`: the first half has `16`
decryptions `1`, one short of a majority of `33`. -/
def split16Lists : List (List ℕ) :=
  List.replicate 16 list35 ++ List.replicate 17 ones35 ++ List.replicate 33 list35

/-- All the lists are lists of `4t = 12` integers in `[0, 35²)`. -/
example : (∀ c ∈ mixedLists, IsDecList 3 35 c) ∧ ∀ c ∈ split16Lists, IsDecList 3 35 c := by
  simp only [IsDecList]; decide

/-- The NAND-type lane function on halves that decode differently: `NAND(1, 0) = 1`. -/
example : laneNandFn 3 35 mixedLists bits9 = true := by decide

/-- On `66` copies of `list35`: `NAND(1, 1) = 0`. -/
example : laneNandFn 3 35 (List.replicate 66 list35) bits9 = false := by decide

/-- The identity-type lane function: `1` on `33` copies of `list35`, `0` on `33` of `ones35`. -/
example : laneIdentFn 3 35 (List.replicate 33 list35) bits9 = true ∧
    laneIdentFn 3 35 (List.replicate 33 ones35) bits9 = false := by decide

/-- Negative control: with AND in place of NAND, the mixed halves give `0`, not `1`. -/
example : (majority 33 (fun k : Fin 33 => dec 3 35 (mixedLists.getD k []) fun i =>
      bits9.getD i false) &&
    majority 33 (fun k : Fin 33 => dec 3 35 (mixedLists.getD (33 + k) []) fun i =>
      bits9.getD i false)) ≠ laneNandFn 3 35 mixedLists bits9 := by decide

/-- Negative control: with both majorities over the first half (lists `0, …, 32` twice), the mixed
halves give `NAND(1, 1) = 0`, not `1`. -/
example : (!(majority 33 (fun k : Fin 33 => dec 3 35 (mixedLists.getD k []) fun i =>
      bits9.getD i false) &&
    majority 33 (fun k : Fin 33 => dec 3 35 (mixedLists.getD k []) fun i => bits9.getD i false))) ≠
    laneNandFn 3 35 mixedLists bits9 := by decide

/-- Negative control: with the threshold `16` in place of the majority of `33` (at least `17`), a
first half with `16` decryptions `1` would count as `1`: the NAND-type function would be
`NAND(1, 1) = 0` instead of `NAND(0, 1) = 1`, and the identity-type function `1` instead of `0`. -/
example : laneNandFn 3 35 split16Lists bits9 = true ∧
    (!(threshold 33 16 (fun k : Fin 33 => dec 3 35 (split16Lists.getD k []) fun i =>
        bits9.getD i false) &&
      threshold 33 16 (fun k : Fin 33 => dec 3 35 (split16Lists.getD (33 + k) []) fun i =>
        bits9.getD i false))) = false ∧
    laneIdentFn 3 35 split16Lists bits9 = false ∧
    threshold 33 16 (fun k : Fin 33 => dec 3 35 (split16Lists.getD k []) fun i =>
      bits9.getD i false) = true := by decide

/-- A half of `33` lists with exactly `17` decryptions `1`, the `17`th in the last position of the
half: `16` copies of `list35`, `16` of `ones35`, then `list35`. -/
def half17 : List (List ℕ) := List.replicate 16 list35 ++ List.replicate 16 ones35 ++ [list35]

/-- The same half with its last list decrypting to `0`: `16` decryptions `1`. -/
def half16 : List (List ℕ) := List.replicate 16 list35 ++ List.replicate 17 ones35

example : half17.length = 33 ∧ half16.length = 33 ∧ (∀ c ∈ half17, IsDecList 3 35 c) ∧
    ∀ c ∈ half16, IsDecList 3 35 c := by
  simp only [IsDecList]; decide

/-- The other side of the cutoff (exactly `17` of `33`, the decisive decryption in the last position
of each half, list `32` and list `65`): two halves with `17` decryptions `1` give `NAND(1, 1) = 0`;
changing only the last list of either half to one decrypting to `0` gives `NAND(1, 0) = 1` or
`NAND(0, 1) = 1`. On exactly `33` lists (the identity-type generator's input), the identity-type
function is `1` on `17` decryptions `1` and `0` on `16`. -/
example : laneNandFn 3 35 (half17 ++ half17) bits9 = false ∧
    laneNandFn 3 35 (half17 ++ half16) bits9 = true ∧
    laneNandFn 3 35 (half16 ++ half17) bits9 = true ∧
    laneIdentFn 3 35 half17 bits9 = true ∧ laneIdentFn 3 35 half16 bits9 = false := by decide

/-- Negative control: with the threshold `18` in place of the majority of `33` (at least `17`), the
halves with `17` decryptions `1` would count as `0`: the NAND-type function would be
`NAND(0, 0) = 1` instead of `NAND(1, 1) = 0`, and the identity-type function `0` instead of `1`
(this is the side of the cutoff that the control with threshold `16` does not test). -/
example : (!(threshold 33 18 (fun k : Fin 33 => dec 3 35 ((half17 ++ half17).getD k []) fun i =>
        bits9.getD i false) &&
      threshold 33 18 (fun k : Fin 33 => dec 3 35 ((half17 ++ half17).getD (33 + k) []) fun i =>
        bits9.getD i false))) = true ∧
    threshold 33 18 (fun k : Fin 33 => dec 3 35 (half17.getD k []) fun i =>
      bits9.getD i false) = false := by decide

/-! ### `IsLaneCircuitGenerator` -/

/-- The named lane functions are the functions written out (equal by `rfl`). -/
example (t N : ℕ) (cs : List (List ℕ)) : laneNandFn t N cs = fun x =>
    !(majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false) &&
      majority 33 (fun k : Fin 33 => dec t N (cs.getD (33 + k) []) fun i => x.getD i false)) :=
  rfl

example (t N : ℕ) (cs : List (List ℕ)) : laneIdentFn t N cs = fun x =>
    majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false) := rfl

/-- `IsLaneCircuitGenerator`, whose spec uses the named lane functions, is equivalent to the
predicate with the functions written out (its form before the lane functions were named): the
structure is repackaged as a nested conjunction (its four fields, in both directions), and the two
functions unfold by `rfl`. So naming the functions did not change its meaning. -/
example (nandGen identGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit) :
    IsLaneCircuitGenerator nandGen identGen ↔
      ComputableInPolyTime nandGen encLaneCircuitInput encLeveledCircuit ∧
      ComputableInPolyTime identGen encLaneCircuitInput encLeveledCircuit ∧
      (∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ cs : List (List ℕ), cs.length = 66 →
        (∀ c ∈ cs, IsDecList t N c) →
          (nandGen (t, N, cs)).levels = paramΓ t ∧ (nandGen (t, N, cs)).inputs = 4 * t ∧
          (nandGen (t, N, cs)).size ≤ paramH t ∧
          (nandGen (t, N, cs)).Computes fun x =>
            !(majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false) &&
              majority 33 (fun k : Fin 33 => dec t N (cs.getD (33 + k) []) fun i =>
                x.getD i false))) ∧
      (∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ cs : List (List ℕ), cs.length = 33 →
        (∀ c ∈ cs, IsDecList t N c) →
          (identGen (t, N, cs)).levels = paramΓ t ∧ (identGen (t, N, cs)).inputs = 4 * t ∧
          (identGen (t, N, cs)).size ≤ paramH t ∧
          (identGen (t, N, cs)).Computes fun x =>
            majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

private theorem pos_of_isModulus {t N : ℕ} (h : IsModulus t N) : 0 < N := by
  obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := h
  exact Nat.mul_pos hp.pos hq.pos

/-- **Negative control:** generators of empty circuits (no level) are not lane-circuit generators:
at the modulus for `t = 64` of `Sanity/Moduli.lean`, the NAND-type circuit must have `Γ > 0`
levels. -/
theorem not_isLaneCircuitGenerator_empty :
    ¬ IsLaneCircuitGenerator (fun _ => ⟨0, []⟩) (fun _ => ⟨0, []⟩) := by
  intro h
  have hN := Sanity.Moduli.isModulus_64
  have hdec : ∀ c ∈ List.replicate 66 (List.replicate 256 0),
      IsDecList 64 (Sanity.Moduli.p₁ * Sanity.Moduli.p₂) c := by
    intro c hc
    rw [List.eq_of_mem_replicate hc]
    refine ⟨List.length_replicate .., fun a ha => ?_⟩
    rw [List.eq_of_mem_replicate ha]
    exact pow_pos (pos_of_isModulus hN) 2
  have := (h.nand_spec 64 _ le_rfl hN _ (List.length_replicate ..) hdec).1
  simp only [LeveledCircuit.levels, List.length_nil, paramΓ, show 64 * (64 + 1) = 4160 from rfl,
    clog_4160] at this
  norm_num at this

/-! ### Transcription checks of the uniform gadget statements (gate 1a pre-pass, round 2) -/

/-- `lem_adder` is the statement written out: the adder generator from `u` in **unary**
(`encUnary`) to `encNandCircuitMulti`, the comparison generator from `(u, ϖ)` with `u` in unary and
`ϖ` in **binary** (`encProd encUnary encNat`) to `encNandCircuit`. -/
theorem lem_adder_iff : Statements.lem_adder ↔
    ((∃ adder : (u : ℕ) → NandCircuit (u + u) (u + 1),
      ComputableInPolyTime
        (fun u => (⟨u + 1, u + u + 2, adder u⟩ : Σ k, Σ n, Circuit nandSignature n k))
        encUnary encNandCircuitMulti ∧
      ∀ u : ℕ, 1 ≤ u →
        (adder u).size ≤ 3 * u ^ 2 + 10 * u ∧ (adder u).depth ≤ 2 * Nat.clog 2 u + 6 ∧
        ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
          (adder u).eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf (u + 1) (ξ + ζ)) ∧
    ∃ cmp : (p : ℕ × ℕ) → NandCircuit p.1 1,
      ComputableInPolyTime (fun p => (⟨p.1 + 2, cmp p⟩ : Σ n, Circuit nandSignature n 1))
        (encProd encUnary encNat) encNandCircuit ∧
      ∀ u ϖ : ℕ, 1 ≤ u → 1 ≤ ϖ → ϖ ≤ 2 ^ u →
        (cmp (u, ϖ)).size ≤ 3 * u ^ 2 + 10 * u ∧ (cmp (u, ϖ)).depth ≤ 2 * Nat.clog 2 u + 6 ∧
        ∀ ξ : ℕ, ξ < 2 ^ u → (cmp (u, ϖ)).eval (bitsOf u ξ) 0 = decide (ϖ ≤ ξ)) :=
  Iff.rfl

/-- `lem_multiplier` is the statement written out: the generator from `u` in **unary**. -/
theorem lem_multiplier_iff : Statements.lem_multiplier ↔
    ∃ mult : (u : ℕ) → NandCircuit (u + u) u,
      ComputableInPolyTime
        (fun u => (⟨u, u + u + 2, mult u⟩ : Σ k, Σ n, Circuit nandSignature n k))
        encUnary encNandCircuitMulti ∧
      ∀ u : ℕ, 8 ≤ u →
        (mult u).size ≤ 4 * u ^ 3 ∧ (mult u).depth ≤ 2 + Nat.clog 2 u * (2 * Nat.clog 2 u + 6) ∧
        ∀ ξ ζ : ℕ, ξ < 2 ^ u → ζ < 2 ^ u →
          (mult u).eval (Fin.append (bitsOf u ξ) (bitsOf u ζ)) = bitsOf u (ξ * ζ % 2 ^ u) :=
  Iff.rfl

/-- `lem_levelize` is the statement written out: the levelizer from `D` in **unary** and the NAND
circuit by `encNandCircuit`. -/
theorem lem_levelize_iff : Statements.lem_levelize ↔
    ∃ levelize : ℕ × (Σ n, Circuit nandSignature n 1) → LeveledCircuit,
      ComputableInPolyTime levelize (encProd encUnary encNandCircuit) encLeveledCircuit ∧
      ∀ D m : ℕ, 2 ≤ D → ∀ C : NandCircuit m 1, C.depth ≤ D - 1 →
        (levelize (D, ⟨m + 2, C⟩)).levels = D ∧ (levelize (D, ⟨m + 2, C⟩)).inputs = m ∧
        (levelize (D, ⟨m + 2, C⟩)).size ≤ (C.size + m + 2) * D ∧
        (levelize (D, ⟨m + 2, C⟩)).Computes fun x => C.eval (fun i => x.getD i false) 0 :=
  Iff.rfl

/-! ### Transcription checks of the other group 4 statements (gate 1a external audit, group 4)

Each statement against its text written out, with the abbreviations unfolded (`Λ = 16t² + 1`, the
majority of `33` as "at least `17`", the decoder's input encoding), the powers parenthesized and
the real exponents written with explicit casts. -/

/-- `lem_decoder` is the statement written out: the generator from `(t, N, c)` with `t` in **unary**
and `N` and the entries of `c` in binary, `Λ = 16t² + 1`. -/
theorem lem_decoder_iff : Statements.lem_decoder ↔
    ∃ decoder : (p : ℕ × ℕ × List ℕ) → NandCircuit (4 * p.1) 1,
      ComputableInPolyTime (fun p => (⟨4 * p.1 + 2, decoder p⟩ : Σ n, Circuit nandSignature n 1))
        (encProd encUnary (encProd encNat (encList encNat))) encNandCircuit ∧
      ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : List ℕ, IsDecList t N c →
        (decoder (t, N, c)).depth ≤ 8 * (Nat.clog 2 (64 * (t + 1))) ^ 3 ∧
        (decoder (t, N, c)).size ≤ 17 * t * (16 * t ^ 2 + 1) ^ 3 ∧
        ∀ x : Fin (4 * t) → Bool, (decoder (t, N, c)).eval x 0 = dec t N c x :=
  Iff.rfl

/-- `lem_majority` is the statement written out: the majority of `33` bits is "at least `17` of
them are `1`" (cslib's `majority 33` is the threshold `(33 + 1) / 2 = 17`). -/
theorem lem_majority_iff : Statements.lem_majority ↔
    ∃ C : NandCircuit 33 1, C.size ≤ 5544 ∧ C.depth ≤ 84 ∧
      ∀ x : Fin 33 → Bool, C.eval x 0 = decide (17 ≤ BitString.weight x) :=
  Iff.rfl

/-- `lem_dec_circuit` is the statement written out, with the power of (a) parenthesized: the entry
`c_i` is the value of `c ^ (2 ^ i)` (not `(c ^ 2) ^ i = c^{2i}`), and `x_i` is bit `i` of `D_N`. -/
theorem lem_dec_circuit_iff : Statements.lem_dec_circuit ↔
    (∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : ZMod (N ^ 2), IsUnit c →
      dec t N (List.ofFn fun i : Fin (4 * t) => (c ^ (2 ^ (i : ℕ))).val)
        (fun i => (decExpOne N).testBit i) = decodedBit N c) ∧
    ∃ nandGen identGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit,
      IsLaneCircuitGenerator nandGen identGen :=
  Iff.rfl

/-- `lem_primorial` is the statement written out: the primes at most `x` (`range (x + 1)`). -/
theorem lem_primorial_iff : Statements.lem_primorial ↔
    ∀ x : ℕ, 1 ≤ x → ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p ≤ 4 ^ (x - 1) :=
  Iff.rfl

/-- `lem_dyadic_primes` is the statement written out, with the real exponents `2n/3` and
`√(2n) + 1` cast explicitly, and the primes in the half-open interval `(n, 2n]`. -/
theorem lem_dyadic_primes_iff : Statements.lem_dyadic_primes ↔
    ∀ n : ℕ, 3 ≤ n →
      (2 : ℝ) ^ ((2 * (n : ℝ)) / 3) / (2 * (n : ℝ)) ^ (Real.sqrt (2 * (n : ℝ)) + 1) ≤
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ) :=
  Iff.rfl

/-- The prime products at small arguments: the primes at most `1` have product `1 = 4^0`, those at
most `3` product `6`; the primes in `(5, 10]` have product `7`. Negative control: with the left end
included (`[5, 10]`), the product would be `35`. -/
example : ∏ p ∈ (Finset.range (1 + 1)).filter Nat.Prime, p = 4 ^ (1 - 1) ∧
    ∏ p ∈ (Finset.range (3 + 1)).filter Nat.Prime, p = 6 ∧
    ∏ p ∈ (Finset.Ioc 5 (2 * 5)).filter Nat.Prime, p = 7 ∧
    ∏ p ∈ (Finset.Icc 5 (2 * 5)).filter Nat.Prime, p = 35 := by decide

/-! ### The exponent of `lem:dec-circuit`(a) on the toy modulus

At `t = 3`, `N = 35` (outside `t ≥ 64`; only to show that the formula discriminates):
`D_35 = 456 = 2^3 + 2^6 + 2^7 + 2^8` (`Sanity/Paillier.lean`, `decExpOne_35`), and `c = 386 =
1 + 35 · 11 = (1 + 35)^11` modulo `35²`, of plaintext `11` (decoded bit `1`). With `c_i = [c^{2^i}]`
the selected product is congruent to `c^{456} ≡ 1 + 35 · [11 · 456]_{35} = 386`; with the mutant
`c_i = [(c^2)^i] = [c^{2i}]` it is congruent to `c^{2(3+6+7+8)} = c^{48} ≡ 1 + 35 · 3 = 106`, which
decodes to `0`. -/

/-- `386 = (1 + 35)^11` modulo `35²` (randomizer `1`). -/
theorem isPlaintext_35_386 : IsPlaintext 35 386 11 :=
  ⟨by norm_num, 1, isUnit_one, by decide⟩

/-- A ciphertext of plaintext `μ` under `35` has `c^{24} = (1 + 35)^{24 μ}`: the randomizer's part
`ρ^{35 · 24} = ρ^{φ(35²)}` is `1`. -/
theorem pow_24_of_isPlaintext {c : ZMod (35 ^ 2)} {μ : ℕ} (h : IsPlaintext 35 c μ) :
    c ^ 24 = (1 + ((35 : ℕ) : ZMod (35 ^ 2))) ^ (24 * μ) := by
  obtain ⟨-, ρ, hρ, rfl⟩ := h
  have htot : Nat.totient (35 ^ 2) = 840 := by
    rw [show (35 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by norm_num)]
    norm_num
  have h1 : ρ ^ (35 * 24) = 1 := by
    have := ZMod.pow_totient hρ.unit
    rw [htot] at this
    rw [show 35 * 24 = 840 from rfl, ← IsUnit.unit_spec hρ, ← Units.val_pow_eq_pow_val, this,
      Units.val_one]
  rw [mul_pow, ← pow_mul, ← pow_mul, h1, mul_one, mul_comm]

/-- **The plaintext of `386` under `35` is `11`**: no `μ < 11` has `386^{24} = (1 + 35)^{24 μ}`. -/
theorem plaintext_35_386 : plaintext 35 386 = 11 := by
  classical
  have hex : ∃ μ, IsPlaintext 35 386 μ := ⟨11, isPlaintext_35_386⟩
  simp only [plaintext, hex, dite_true]
  rw [Nat.find_eq_iff]
  refine ⟨isPlaintext_35_386, fun μ hμ h => ?_⟩
  have key : ∀ μ < 11,
      (386 : ZMod (35 ^ 2)) ^ 24 ≠ (1 + ((35 : ℕ) : ZMod (35 ^ 2))) ^ (24 * μ) := by
    decide
  exact key μ hμ (pow_24_of_isPlaintext h)

/-- **The equation of `lem:dec-circuit`(a) at `t = 3`, `N = 35`, `c = 386`**: `dec_{N,c}` at the
bits of `D_35` is the decoded bit of `386`. -/
theorem dec_circuit_a_35_386 :
    dec 3 35 (List.ofFn fun i : Fin (4 * 3) => ((386 : ZMod (35 ^ 2)) ^ (2 ^ (i : ℕ))).val)
      (fun i => (decExpOne 35).testBit i) = decodedBit 35 386 := by
  rw [decodedBit, plaintext_35_386]; decide +kernel

/-- **Negative control: the exponent `(c ^ 2) ^ i`** in place of `c ^ (2 ^ i)` gives `0`, not the
decoded bit `1` of `386`; so a statement with that exponent differs from `lem_dec_circuit`, which
`lem_dec_circuit_iff` pins. -/
theorem dec_circuit_a_35_386_square_mutant :
    dec 3 35 (List.ofFn fun i : Fin (4 * 3) => (((386 : ZMod (35 ^ 2)) ^ 2) ^ (i : ℕ)).val)
      (fun i => (decExpOne 35).testBit i) ≠ decodedBit 35 386 := by
  rw [decodedBit, plaintext_35_386]; decide +kernel

end LevelledHE.Sanity.AppCircuit

end
