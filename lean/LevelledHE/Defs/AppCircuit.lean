module

public import LevelledHE.Defs.Circuits
public import LevelledHE.Defs.Paillier
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log

/-!
# The Boolean decryption circuit

`lem:dec-circuit`, paper-v2 p1_levelled.tex at f8b6d4a6, and `lem:levelize`, `lem:adder`,
`lem:multiplier`, `lem:decoder` and `lem:majority`, paper-v2 app_circuit.tex at f8b6d4a6.

A gadget circuit `NandCircuit m k` is a cslib NAND circuit with `m + 2` input wires and `k`
outputs. `NandCircuit.eval` supplies the last two input wires with zero and one. Its gate count
is `Circuit.size`, and `NandCircuit.depth` measures depth over paths to any gate via
`Program.depth`. The main scheme uses `Circuit.depth`, which measures paths to the output.
`bitsOf` gives the binary representation with the least significant bit first.

`dec` is the Boolean decoder for a list in `IsDecList`. `paramΛ`, `paramΓ` and `paramH` give
the product width, level count and gate bound of `def:params`. `IsLaneCircuitGenerator` requires
uniform generators for the NAND and identity lane circuits of `lem:dec-circuit`(b), used by
`cons:levelled` under L10′.

Decoder and lane-circuit inputs use unary `t` and binary `N` and list entries. On admissible
inputs these encodings have length between `t` and a polynomial in `t`. Gadget circuits are
encoded by `encNandCircuit` or `encNandCircuitMulti`, with the fixed constant wires included
among the inputs. `encLeveledCircuit` records the layers and the binary wire positions read by
their gates. The adder, comparison, multiplier and levelizer have uniform generator statements
under L12′.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

/-! ### The appendix's circuits: NAND gates and two constant wires -/

/-- The one operation symbol of the appendix's circuits: a NAND gate. -/
inductive NandOp where
  /-- The NAND gate. -/
  | nand
  deriving DecidableEq, Fintype

instance : Subsingleton NandOp := ⟨fun a b => by cases a; cases b; rfl⟩

/-- The signature of the appendix's circuits: one operation, NAND, of fan-in two (its two
argument wires may be the same wire, as in the gadget `¬x = NAND(x, x)`). -/
abbrev nandSignature : Signature where
  Op := NandOp
  Arity _ := 2

/-- The Boolean meaning of the NAND gate: `NAND(a, b) = ¬(a ∧ b)`. -/
def nandInterpretation : Interpretation nandSignature Bool :=
  fun _ x => !(x 0 && x 1)

/-- **A circuit of the appendix** with `m` inputs and `k` outputs (appendix "The Boolean decryption
circuit", "Setup"): a cslib circuit over `nandSignature` with `m + 2` input wires, of which the
first `m` are the inputs and the last two are the constant wires carrying `0` (wire `m`) and `1`
(wire `m + 1`). Its gate count `gc` (Lean: `size`) is cslib's `Circuit.size`, the number of
gates. -/
abbrev NandCircuit (m k : ℕ) : Type := Circuit nandSignature (m + 2) k

namespace NandCircuit

variable {m k : ℕ}

/-- The values of the `k` outputs of `C` on the input `x`, with the two constant wires carrying
`0` and `1`. -/
def eval (C : NandCircuit m k) (x : Fin m → Bool) : Fin k → Bool :=
  Circuit.eval C nandInterpretation (Fin.append x ![false, true])

/-- **The depth** of `C`: the largest number of gates on a path, that is, the largest depth of a
gate of its program (cslib's `Program.depth`: inputs and constant wires have depth `0`, a gate one
more than its deepest argument). Not cslib's `Circuit.depth`, which only counts paths to a
designated output. -/
def depth (C : NandCircuit m k) : ℕ := C.program.depth

end NandCircuit

/-- The `k` wires representing the number `ξ`: wire `i` carries the bit `ξ_i`, so that
`ξ = Σ_{i<k} ξ_i 2^i` when `ξ < 2^k` (appendix, "Setup"). -/
def bitsOf (k ξ : ℕ) : Fin k → Bool := fun i => ξ.testBit i

/-- The operation encoding of the appendix's circuits: the empty word, since there is one
operation. -/
def encNandOp : NandOp ↪ List Bool := encSubsingleton NandOp

/-- **Binary encoding of the appendix's circuits with one output**: cslib-frontier's
`Circuit.encCircuit` over `nandSignature`, that is, the number of input wires (`m + 2` for a
`NandCircuit m 1`, constant wires included) in unary, then the gates in program order, each as the
(empty) operation word and the framed binary numbers of its two argument wires, then the framed
binary number of the output wire. -/
abbrev encNandCircuit : (Σ n, Circuit nandSignature n 1) ↪ List Bool :=
  Circuit.encCircuit encNandOp 1

/-- **Binary encoding of the appendix's circuits with any number of outputs** (the outputs of the
adder and the multiplier, `lem:adder`(a), `lem:multiplier`): a circuit with `n` input wires and `k`
outputs is the triple `⟨k, n, C⟩`, encoded as `k` in unary, framed, then `C` by cslib-frontier's
`Circuit.encCircuit encNandOp k` (as in `encNandCircuit`: `n` in unary, the gates, then the `k`
framed binary output wires). This is cslib's dependent-pair encoding `encSigma`. -/
abbrev encNandCircuitMulti : (Σ k, Σ n, Circuit nandSignature n k) ↪ List Bool :=
  encSigma encUnary fun k => Circuit.encCircuit encNandOp k

/-! ### Parameters -/

/-- `Λ = 16t² + 1`, the width of the decoder's product (appendix "The Boolean decryption circuit",
"Setup"). -/
def paramΛ (t : ℕ) : ℕ := 16 * t ^ 2 + 1

/-- `Γ = 9a^3 + 1`, where `a = ⌈log₂(64(t+1))⌉` in `def:params`(5). -/
def paramΓ (t : ℕ) : ℕ := 9 * Nat.clog 2 (64 * (t + 1)) ^ 3 + 1

/-- `H = 1201tΛ³Γ`, the slot bound after levelization in `def:params`(5). -/
def paramH (t : ℕ) : ℕ := 1201 * t * paramΛ t ^ 3 * paramΓ t

/-! ### The decryption function `dec_{N,c}` -/

/-- `c = (c_0, …, c_{4t-1})` is **a list of integers in `[0, N²)`** of length `4t`
(`lem:dec-circuit`; `lem:decoder` writes `c ∈ [0, N²)^{4t}`). -/
def IsDecList (t N : ℕ) (c : List ℕ) : Prop :=
  c.length = 4 * t ∧ ∀ ci ∈ c, ci < N ^ 2

/-- The selected product `∏_{i<4t} c_i^{x_i}` of the list `c` by the bits `x` (an integer, not
reduced). Entries of `c` beyond its length count as `0`; on a list of length `4t` there are none. -/
def selectedProduct (t : ℕ) (c : List ℕ) (x : Fin (4 * t) → Bool) : ℕ :=
  ∏ i : Fin (4 * t), c.getD i 0 ^ (x i).toNat

/-- **`dec_{N,c}(x)`** (`lem:dec-circuit`, section "The levelled scheme", "The decryption
circuit"): `1` if `1 + N⌈N/4⌉ ≤ [∏_{i<4t} c_i^{x_i}]_{N²} ≤ 1 + N⌊3N/4⌋`, and `0` otherwise, for a
list `c = (c_0, …, c_{4t-1})` and `x ∈ {0,1}^{4t}`. Here `⌈N/4⌉ = (N + 3) / 4` and
`⌊3N/4⌋ = 3N / 4` in natural-number division, as in `decodeBit`. -/
def dec (t N : ℕ) (c : List ℕ) (x : Fin (4 * t) → Bool) : Bool :=
  decide (1 + N * ((N + 3) / 4) ≤ selectedProduct t c x % N ^ 2 ∧
    selectedProduct t c x % N ^ 2 ≤ 1 + N * (3 * N / 4))

/-! ### Encodings of circuits with levels and of the generators' inputs -/

/-- **Binary encoding of a gate of a circuit with levels**: a tag (`nand`, `id`, `const`) followed
by its fields, wire positions in binary and the constant as one bit (`enc_inductive`). -/
enc_inductive encLevelGate : LevelGate where
  | nand : encNat, encNat
  | id : encNat
  | const : encBool

attribute [nolint defsWithUnderscore] encLevelGate_toSum encLevelGate_elim

/-- **Binary encoding of a circuit with levels**: the number of inputs in **unary** (so that the
code is at least as long as the number of inputs), framed, then the list of levels `1, 2, …`, each
a framed list of framed gates (`encLevelGate`). The code is at least as long as the number of
gates. -/
enc_structure encLeveledCircuit : LeveledCircuit where
  inputs : encUnary,
  layers : (encList (encList encLevelGate))

/-- **The input of the decoder generator** (`lem:decoder`): the triple `(t, N, c)`, encoded as `t`
in **unary**, framed, then `N` in binary, framed, then the list `c`, each entry in binary and
framed. `t` is given in unary so that the input length is at least `t`; on admissible inputs
(`N < 2^{2t}`, `4t` entries below `N²`) it is also at most a polynomial in `t`. -/
abbrev encDecoderInput : ℕ × ℕ × List ℕ ↪ List Bool :=
  encProd encUnary (encProd encNat (encList encNat))

/-- **The input of the lane-circuit generators** (`lem:dec-circuit`(b)): the triple
`(t, N, (c^{(1)}, c^{(2)}, …))`, encoded as `t` in **unary**, framed, then `N` in binary, framed,
then the list of lists, each list framed and each entry in binary and framed. -/
abbrev encLaneCircuitInput : ℕ × ℕ × List (List ℕ) ↪ List Bool :=
  encProd encUnary (encProd encNat (encList (encList encNat)))

/-! ### The lane circuits of `lem:dec-circuit`(b) -/

/-- **The function of the NAND-type lane circuit** (`lem:dec-circuit`(b)):
`x ↦ NAND(Maj_{1≤k≤33} dec_{N,c^{(k)}}(x), Maj_{34≤k≤66} dec_{N,c^{(k)}}(x))`, for the lists
`cs = (c^{(1)}, c^{(2)}, …)`. The list `c^{(k)}` is entry `k - 1` of `cs`, so the first majority
reads entries `0, …, 32` and the second entries `33, …, 65` (`33 + k` is a natural number, not an
element of `Fin 33`). `Maj` is cslib's `majority 33` (at least `17` of the `33` bits), and the
input `x` is read as `x_i = x.getD i false`. -/
def laneNandFn (t N : ℕ) (cs : List (List ℕ)) (x : List Bool) : Bool :=
  !(majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false) &&
    majority 33 (fun k : Fin 33 => dec t N (cs.getD (33 + k) []) fun i => x.getD i false))

/-- **The function of the identity-type lane circuit** (`lem:dec-circuit`(b)):
`x ↦ Maj_{1≤k≤33} dec_{N,c^{(k)}}(x)`, for the lists `cs = (c^{(1)}, c^{(2)}, …)`, reading entries
`0, …, 32` of `cs`; `Maj` and `x` as in `laneNandFn`. -/
def laneIdentFn (t N : ℕ) (cs : List (List ℕ)) (x : List Bool) : Bool :=
  majority 33 (fun k : Fin 33 => dec t N (cs.getD k []) fun i => x.getD i false)

/-- **Generators of the lane circuits** (`lem:dec-circuit`(b)): `nandGen` and `identGen` are
computable in polynomial time on `encLaneCircuitInput` and `encLeveledCircuit`, and for every
`t ≥ 64`, every modulus `N` for `t` and lists `c^{(k)}` of `4t` integers in `[0, N²)`:
- on `66` lists, `nandGen (t, N, (c^{(1)}, …, c^{(66)}))` is a circuit with `Γ` levels, `4t`
  inputs and gate count at most `H` (Lean: `size`) that computes `laneNandFn`,
  `x ↦ NAND(Maj_{1≤k≤33} dec_{N,c^{(k)}}(x), Maj_{34≤k≤66} dec_{N,c^{(k)}}(x))`;
- on `33` lists, `identGen (t, N, (c^{(1)}, …, c^{(33)}))` is a circuit with the same bounds that
  computes `laneIdentFn`, `x ↦ Maj_{1≤k≤33} dec_{N,c^{(k)}}(x)`.

`Maj` is cslib's `majority 33` (at least `17` of the `33` bits). The list `c^{(k)}` is entry
`k - 1` of the list of lists. A circuit with levels computes `f` in the sense of
`LeveledCircuit.Computes` (well formed, one wire at the top level, carrying `f x` on every input
`x` of length `4t`); the input `x` is read as `x_i = x.getD i false`. -/
structure IsLaneCircuitGenerator (nandGen identGen : ℕ × ℕ × List (List ℕ) → LeveledCircuit) :
    Prop where
  /-- The NAND-type generator runs in polynomial time. -/
  nand_polyTime : ComputableInPolyTime nandGen encLaneCircuitInput encLeveledCircuit
  /-- The identity-type generator runs in polynomial time. -/
  ident_polyTime : ComputableInPolyTime identGen encLaneCircuitInput encLeveledCircuit
  /-- The NAND-type circuit: `Γ` levels, `4t` inputs, gate count at most `H`, and it computes the
  NAND of the two majorities of decryptions (`laneNandFn`). -/
  nand_spec : ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ cs : List (List ℕ), cs.length = 66 →
    (∀ c ∈ cs, IsDecList t N c) →
      (nandGen (t, N, cs)).levels = paramΓ t ∧ (nandGen (t, N, cs)).inputs = 4 * t ∧
      (nandGen (t, N, cs)).size ≤ paramH t ∧
      (nandGen (t, N, cs)).Computes (laneNandFn t N cs)
  /-- The identity-type circuit: the same bounds, and it computes the majority of decryptions
  (`laneIdentFn`). -/
  ident_spec : ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ cs : List (List ℕ), cs.length = 33 →
    (∀ c ∈ cs, IsDecList t N c) →
      (identGen (t, N, cs)).levels = paramΓ t ∧ (identGen (t, N, cs)).inputs = 4 * t ∧
      (identGen (t, N, cs)).size ≤ paramH t ∧
      (identGen (t, N, cs)).Computes (laneIdentFn t N cs)

end LevelledHE

end
