module

public import LevelledHE.Defs.LevelledMachines
public import CslibFrontier.Tactic.EncLen

/-!
# Sanity checks for `Defs/LevelledMachines.lean`

Paper: section "The levelled scheme", `lem:slot-cost`, `lem:efficiency`. Each check is a theorem on a
small instance; most have a negative control, a plausible wrong variant that the check separates
from the real definition. The ordinary branch of the scheme needs astronomically large `λ` (the
setup tests ask `t ≥ 64`), so the supported sets are checked on the clear branch at `λ = 0`, and the
coin maps, `coeffsOn` and the slot computations on toy transition parameters.

- **The Eval bound on a circuit with dead gates** (gate 1b pre-pass, group 3, finding 1 and its fix).
  The dead chain `deadChain s` (one input, `s` dead gates, output the input wire) has depth `0`, so
  `(0, empty, deadChain s, [[b]])` is a supported input of Eval at `L = 0` for every setup, every `s`
  and every bit; the two inputs `b = 0, 1` share a prefix as long as the circuit's encoding, and Eval
  outputs `[b]`. The bound shape `p((L+1)²(|C|+1)(λ+1))` accommodates this family: the whole input
  word has length at most `200 X²` evaluated at `(0+1)²(|C|+1)(0+1)`, for every `s`
  (`encEvalInput_deadChain_le`), from a bound on the encoding of every NAND circuit
  (`length_encNandCircuit_le`, `37 (|C|+1)²`). Negative control: a shape without `|C|`, such as
  `p((L+1)²(λ+1))`, is constant along the family while the shared prefix grows without bound
  (`deadChain_prefix_unbounded`).
- **The round-1 Eval shape `(L+1)²|C| p(λ)` is separated** (gate 1b, round 2, group 3, M2): the
  framed gate list of `deadChain s` has at least `8 (m+1) 2^m` bits at `s = 2^{m+1}` (each gate's two
  wire numbers in binary), so the encoding has at least `s log s` bits at `s = 2^m`
  (`deadChain_log_le`), and for every `B` some `s` has a shared prefix of the two supported inputs
  longer than `B (s + 2) ≥ (s + 1) p(0)` (`deadChain_prefix_superlinear`; the step "a machine within
  `T` steps reads at most `T` cells" is not formalised). The exact length (gate 1b external audit,
  group 3, finding 7 and instance D): the encoding of `deadChain s` is `2 G(s) + 5` bits, `G(s)` the
  framed gate list (`length_encNandCircuit_deadChain`; `389` bits at `s = 8`, `G(8) = 192`); so the
  `8 s log s` leading term is the gate list's and the circuit's is twice it. This is the worst case:
  a dead chain whose gates all read the input wire `0` has a linear encoding.
- **Dec's ciphertext is last and undelimited** (`encDecInput_suffix`): `encDecInput (λ, sk, c)` is a
  prefix depending on `λ` and `sk` only, followed by `c` itself, which is why Dec's bound `p(λ)` can
  hold on any word.
- **Supported sets** on the clear branch at `λ = 0`: `(0, empty, b) ∈ EncSupported L`,
  `(0, empty, c) ∈ DecSupported L` for **every** word `c` (a three-bit word included, which is not an
  output of Eval there; the earlier, narrower set of Eval outputs excludes it), and Eval inputs of
  depth at most `L`; negative controls: a public key or secret key that KeyGen does not output, a
  circuit of depth `1 > L = 0`, and a word longer than a ciphertext (`4t + 1` bits), are not supported (decision L17; the `4t`-bit boundary and Enc outputs in `Sanity/Delta.lean`).
  On two words (gate 1 delta external audit, group 1, finding 3; `evalSupported_projTwo`, the
  depth-`0` two-input circuit `projTwo` at `λ = 0`, `L = 0`): the word lengths `(0, 4t)` are
  accepted and `(0, 4t + 1)` rejected (the second word counts, not only the first), one word or
  three words are rejected (the number of words is the arity), and the dummy key's evaluation key
  `.zero` in place of `.empty` is rejected.
- **Coin maps**: `decCoinsOf` puts the value listed for the key `(P, r, v)` on the variable `v` of the
  read `(P, r)` and `0` on the variables of other primes; the run of `drawDecCoins` with any
  answer function (a stateless one: the same answer for every request of a prime) is `decCoinsOf`
  of the answers to the field requests of the keys' primes; `readCoinsOf` likewise for one read.
  Negative control: indexing by the variable alone gives the reads of two CRT primes the same coins.
  Fresh coins (gate 1b external audit, group 3, finding 5 and instance B): run with a stateful
  interpreter (each request takes the next answer of a list), `drawDecCoins` consumes exactly the
  `K V = 12` answers, in the order of `decCoinKeys`, and gives the reads `(2, 5)` and `(7, 5)` the
  coins `1` and `4`; a sampler drawing one field element per small prime and reusing it agrees with
  `drawDecCoins` under every stateless answer function, but consumes `2` answers and gives both reads
  the same coin.
- **`coeffsOn`**: the coefficients of `3 + 5 z_{3,0,1}` on the three sets of at most one variable
  of a toy parameter set (`∅, {z_{3,0,1}}, {z_{3,0,2}}`) are `[3, 5, 0]`; negative control: the
  values at the indicator points, `[3, 8, 3]`, are not.
- **`paramTable`**: it depends on `λ` only through `v = ⌈log(λ+2)⌉`, so the function `f` of
  `EfficiencyBounds` exists; negative control: `λ` itself, or `⌊log(λ+2)⌋`, does not factor through
  `v`.
- **`TransitionData.WellFormed`** on a toy key at `t = 3` (`N = N' = 35`, one prime `r = 3`, `J = 1`);
  negative controls, each a single change: an entry of `𝐀_3` equal to `r`, `t` rows instead of `4t`
  (in `𝐀_3` and `𝐲_3`), `N = 15` (not a modulus), two residues for one set; and (gate 1b external
  audit, group 3, finding 6) `N' = 15`, one row of two entries, one entry of `𝐲_3` equal to `3`, a
  `𝐲_3` of `11` entries, and the out-of-range integer `1225 = N'²` (zero modulo `1225`, not a unit).
  Each is rejected. For two fields, the aligned matrix and vector blocks are accepted and swapping
  either pair is rejected. The last clause asks a range only, not a unit (gate 1 delta external
  audit, group 1, finding 6): the
  nonunit `0` is accepted, and `1226`, coprime to `35` (a unit modulo `35²` after reduction) but not
  below `35²`, is rejected (`wellFormed_monomial_zero`, `not_wellFormed_monomial_1226`); so neither
  "a unit" nor "a unit after reduction" is what the clause asks.
- **`TimedOn`** (gate 1b external audit, group 3, finding 3): one fair bit on the encoded inputs of
  `Bool`, with two indices whose input sets overlap: the bounds `1` and `1` hold, the bounds `1` and
  `0` do not (every index's bound must dominate the one schedule; a supported output bit takes a
  step), while a variant asking the bound of some index only accepts them. `DetTimedOn`'s analogue
  is not checked (it needs a deterministic machine with an output-length bound, in modules not built
  here).
- **`Γ ≥ 1` for every `t`** (`lem:one-lane` needs no hypothesis that `N_0` is a modulus, gate 1b
  pre-pass, group 3, note 8; round 2, note N3: no setup tests needed); `Γ ≥ 19774` for
  `t ≥ 64`.
- **`slotComputation`**: an identity slot uses only the first coin list, so it is the slot output with
  the coins the scheme draws for an identity slot (`![c₀, zeroDecCoins]`); with no coins it is the
  slot output with zero coins, and so is a constant slot. Negative control at the level of the
  coins only: one listed coin is not the zero coins. Not checked: that the output of an identity slot
  depends on its first coin list (the external audit's example E, outputs `1222` and `1` at a toy key
  with one pair of variables): it needs the residue polynomials of a read with a nonempty `ℛ`, the
  least generator and discrete logarithms, and the Möbius coefficients of the slot, beyond a quick
  check (the slot computations of `Sanity/Gates.lean` are at `ℛ = ∅`).
-/

@[expose] public section

namespace LevelledHE.Sanity.LevelledMachines

open Cslib Cslib.Circuits Cslib.Probability LevelledHE Turing.MultiTapeTM

/-! ### The clear branch at `λ = 0` -/

/-- At `λ = 0` the setup tests fail for every setup: `t = ⌈⌈log 2⌉^θ⌉ = 1 < 64`. -/
theorem not_tests_zero (S : LevelledSetup) : ¬ S.Tests 0 := fun h => by
  have ht := h.t_ge
  have hv : logLam 0 = 1 := by
    simpa [logLam] using Nat.clog_pow 2 1 (by norm_num)
  have : (params S.alpha S.theta S.delta' 0).t =
      ⌈((logLam 0 : ℕ) : ℝ) ^ ((S.theta : ℚ) : ℝ)⌉₊ := rfl
  change 64 ≤ (params S.alpha S.theta S.delta' 0).t at ht
  rw [this, hv] at ht
  norm_num at ht

/-- On the clear branch KeyGen outputs the empty keys only. -/
theorem keyGen_support_zero (S : LevelledSetup) (L : ℕ) :
    (ProbComp.eval (S.keyGen 0 L).run).support = {Keys.clear} := by
  simp [LevelledSetup.keyGen, not_tests_zero S, DrawComp.run, cappedRun]

/-! ### The Eval bound on a circuit with dead gates -/

/-- A program over one input with `s` dead gates in a chain: gate `0` is `NAND(x₀, x₀)`, gate `j` is
`NAND(gate j-1, gate j-1)`. -/
def deadChainProg : (s : ℕ) → Program nandSignature 1 s
  | 0 => .empty
  | 1 => Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 0]⟩
  | (k + 2) => (deadChainProg (k + 1)).gate
      ⟨NandOp.nand, ![.gate ⟨k, (by omega)⟩, .gate ⟨k, (by omega)⟩]⟩

/-- The circuit whose output is the input wire `0`, with the dead chain of `s` gates. -/
def deadChain (s : ℕ) : Circuit nandSignature 1 1 :=
  { program := deadChainProg s, outputs := ![.input 0] }

/-- cslib's `Circuit.depth` ignores the dead gates: depth `0` for every `s`. -/
theorem deadChain_depth (s : ℕ) : (deadChain s).depth = 0 := by
  simp [Circuit.depth, Circuit.outputDepths, deadChain, Fin.foldl_succ]

/-- ... while its gate count is `s` (checked at `s = 7`) and its program has depth `s` (at `s = 5`). -/
theorem deadChain_size_depth : (deadChain 7).size = 7 ∧ (deadChain 5).program.depth = 5 :=
  ⟨rfl, by decide⟩

/-- The `t` of the parameters is at least `1` at every `λ`: `t = ⌈v^θ⌉₊` with `v = ⌈log(λ+2)⌉ ≥ 1`. -/
theorem one_le_t (S : LevelledSetup) (lam : ℕ) : 1 ≤ (S.prm lam).t := by
  have hv : 1 ≤ logLam lam := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hpos : (0 : ℝ) < (logLam lam : ℝ) ^ (S.theta : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hv) _
  simp only [LevelledSetup.prm, params]
  exact Nat.one_le_ceil_iff.mpr hpos

/-- **The dead-chain input is supported** at `L = 0`, for every setup, `s` and bit `b`, and Eval
outputs `[b]` on it: the output depends on the last component of the input word, after the
circuit's encoding. -/
theorem deadChain_supported (S : LevelledSetup) (s : ℕ) (b : Bool) :
    S.eval 0 .empty ⟨1, deadChain s⟩ [[b]] = pure [b] ∧
    ((0 : ℕ), EvaluationKey.empty, (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) ∈
      S.EvalSupported 0 := by
  refine ⟨by simp [LevelledSetup.eval, not_tests_zero S, deadChain, Circuit.eval],
    Keys.clear, by rw [keyGen_support_zero]; rfl, rfl, by simp [deadChain_depth], rfl, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  have := one_le_t S 0
  simp only [List.length_singleton]
  omega

/-- **The encoding of a NAND circuit is quadratic in its size**: with `x = ℓ + (gates) + 1`
(`|C| + 1`), at most `37 x²` bits. Every wire number is below `x` (binary, at most `x` bits), a gate
is an empty operation word and two framed wire numbers, and there is one framed output wire. -/
theorem length_encNandCircuit_le (C : Σ ℓ, Circuit nandSignature ℓ 1) :
    (encNandCircuit C).length ≤ 37 * (C.1 + C.2.size + 1) ^ 2 := by
  obtain ⟨n, c⟩ := C
  set x := n + c.size + 1 with hx
  have hwire : ∀ w : Wire n c.size, (encNat w.toNat).length ≤ x := fun w =>
    (length_encNat_le_self _).trans ((Wire.toNat_lt w).le.trans (by omega))
  have hgate : ∀ g ∈ c.code.1, (Circuit.encGate encNandOp g).length ≤ 4 * x + 3 := by
    intro g hg
    rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    have hargs : (encList encNat (c.program.lines j).code.2).length ≤ 2 * (2 * x + 1) := by
      have h := length_encList_le encNat (c.program.lines j).code.2 (b := x) fun a ha => by
        simp [Line.code] at ha
        rcases ha with rfl | rfl <;> exact hwire _
      have hlen : (c.program.lines j).code.2.length = 2 := by simp [Line.length_code_snd]
      rwa [hlen] at h
    have hop : (encNandOp (c.program.lines j).code.1).length = 0 := rfl
    simp only [Circuit.encGate, length_encProd, hop]
    omega
  have hgates : (encList (Circuit.encGate encNandOp) c.code.1).length ≤
      c.size * (2 * (4 * x + 3) + 1) := by
    have h := length_encList_le (Circuit.encGate encNandOp) c.code.1 hgate
    rwa [Circuit.length_code_fst] at h
  have houts : (encList encNat c.code.2).length ≤ 1 * (2 * x + 1) := by
    have h := length_encList_le encNat c.code.2 (b := x) fun a ha => by
      simp [Circuit.code] at ha
      subst ha
      exact hwire _
    simpa [Circuit.code] using h
  have hs : c.size * (2 * (4 * x + 3) + 1) ≤ x * (8 * x + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : x * (8 * x + 7) = 8 * x ^ 2 + 7 * x := by ring
  have hx1 : x ≤ x ^ 2 := by nlinarith
  show (Circuit.encCircuit encNandOp 1 ⟨n, c⟩).length ≤ 37 * x ^ 2
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  omega

/-- **The input word of the dead-chain family is within the new Eval bound shape** for the explicit
polynomial `p = 200 X²`: at `λ = 0`, `L = 0`, its length is at most
`p((0+1)²(|C|+1)(0+1))` with `|C| = 1 + s`, for every `s` and bit `b`. So the finding's family is no
counterexample to `EfficiencyBounds` after the fix (gate 1b pre-pass, group 3, finding 1): a
machine may read the whole word within the bound. -/
theorem encEvalInput_deadChain_le (s : ℕ) (b : Bool) :
    (encEvalInput ((0 : ℕ), EvaluationKey.empty,
        (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]])).length ≤
      (200 * Polynomial.X ^ 2 : Polynomial ℕ).eval
        ((0 + 1) ^ 2 * (1 + (deadChain s).size + 1) * (0 + 1)) := by
  have hC := length_encNandCircuit_le ⟨1, deadChain s⟩
  have hevk : (encEvaluationKey EvaluationKey.empty).length ≤ 10 := by decide
  have hcs : (encList encBits [[b]]).length ≤ 10 := by cases b <;> decide
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
    zero_add, one_pow, one_mul, mul_one]
  simp only [encEvalInput, length_encProd, encUnary_apply, List.length_replicate]
  dsimp only at hC
  have hy : 2 ≤ 1 + (deadChain s).size + 1 := by omega
  generalize 1 + (deadChain s).size + 1 = y at hC hy ⊢
  nlinarith

/-- The two supported inputs `b = 0, 1` of the dead-chain family share a prefix at least as long as
the circuit's encoding (only the final ciphertext list differs), and that encoding has at least `s`
bits. -/
theorem deadChain_prefix (s : ℕ) :
    ∃ pre : List Bool, s ≤ pre.length ∧
      ∀ b : Bool, ∃ suf, encEvalInput ((0 : ℕ), EvaluationKey.empty,
        (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) = pre ++ suf := by
  refine ⟨Encoding.delimit (encUnary 0) ++ (Encoding.delimit (encEvaluationKey .empty) ++
      Encoding.delimit (encNandCircuit ⟨1, deadChain s⟩)), ?_,
    fun b => ⟨encList encBits [[b]], ?_⟩⟩
  · have h1 := Circuit.size_le_length_encCircuit encNandOp
      (⟨1, deadChain s⟩ : Σ n, Circuit nandSignature n 1)
    have h2 : (⟨1, deadChain s⟩ : Σ n, Circuit nandSignature n 1).2.size = s := rfl
    have h3 : (encNandCircuit ⟨1, deadChain s⟩).length =
        (Circuit.encCircuit encNandOp 1 ⟨1, deadChain s⟩).length := rfl
    simp only [List.length_append, Encoding.length_delimit]
    omega
  · simp only [encEvalInput, Encoding.encProd_apply, List.append_assoc]

/-- **Negative control: a bound shape without `|C|` fails on the family.** For a shape that keeps
`λ` and `L` but drops `|C|` (such as `p((L+1)²(λ+1))`), the bound at `λ = 0`, `L = 0` is one number
`B`, the same for every `s`; but at `s = B + 1` the two supported inputs `b = 0, 1` agree on their
first `B + 1` bits, on which Eval's outputs `[0]` and `[1]` differ. A machine within `B` steps reads
at most `B` input cells, so it cannot compute Eval there (that last step, about machines, is not
formalised here). -/
theorem deadChain_prefix_unbounded (S : LevelledSetup) (B : ℕ) :
    ∃ s : ℕ, ∃ pre : List Bool, B < pre.length ∧
      (∀ b : Bool, ((0 : ℕ), EvaluationKey.empty,
          (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) ∈ S.EvalSupported 0 ∧
        S.eval 0 .empty ⟨1, deadChain s⟩ [[b]] = pure [b] ∧
        ∃ suf, encEvalInput ((0 : ℕ), EvaluationKey.empty,
          (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) = pre ++ suf) := by
  obtain ⟨pre, hlen, hpre⟩ := deadChain_prefix (B + 1)
  exact ⟨B + 1, pre, by omega, fun b =>
    ⟨(deadChain_supported S (B + 1) b).2, (deadChain_supported S (B + 1) b).1, hpre b⟩⟩

/-! ### The round-1 Eval shape is separated (gate 1b, round 2, group 3, M2) -/

/-- The length of the framed gate list in the encoding of the dead chain of `s` gates. -/
noncomputable def gateWords (s : ℕ) : ℕ :=
  (encList (Circuit.encGate encNandOp) (deadChainProg s).code).length

/-- Gate `k + 1` of the dead chain reads the wire `k + 1` (gate `k`, after the one input) twice. -/
theorem deadChainProg_code_succ (k : ℕ) :
    (deadChainProg (k + 2)).code =
      (deadChainProg (k + 1)).code ++ [(NandOp.nand, [k + 1, k + 1])] := by
  rw [deadChainProg, Program.code_gate]
  simp [Line.code, Wire.toNat, add_comm]

/-- A number in binary has `Nat.size` bits. -/
theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [← Nat.size_eq_bits_len]
  rfl

/-- Each further gate adds `8 size(k + 1) + 7` bits: its two framed wire numbers in binary. -/
theorem gateWords_succ (k : ℕ) :
    gateWords (k + 2) = gateWords (k + 1) + 8 * (k + 1).size + 7 := by
  unfold gateWords
  rw [deadChainProg_code_succ, encList_append, List.length_append]
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Circuit.encGate, length_encProd, length_encNat_eq_size, List.length_cons,
    List.length_nil]
  simp [encNandOp]
  omega

/-- The gates `2^m, …, 2^m + d - 1` read wire numbers of at least `m + 1` bits, so the framed gate
list of the dead chain of `2^m + d` gates has at least `8 (m + 1) d` bits. -/
theorem gateWords_ge (m d : ℕ) : 8 * (m + 1) * d ≤ gateWords (2 ^ m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ m + d = k + 1 := ⟨2 ^ m + d - 1, by omega⟩
    have hs : m + 1 ≤ (k + 1).size := Nat.lt_size.2 (by omega)
    rw [show 2 ^ m + (d + 1) = k + 2 by omega, gateWords_succ k]
    rw [hk] at ih
    nlinarith

/-- The encoding of the dead chain contains its framed gate list. -/
theorem gateWords_le_length (s : ℕ) :
    gateWords s ≤ (encNandCircuit ⟨1, deadChain s⟩).length := by
  show _ ≤ (Circuit.encCircuit encNandOp 1 ⟨1, deadChain s⟩).length
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
  unfold gateWords
  simp only [Circuit.code, deadChain]
  omega

/-- **The encoding of the dead chain is superlinear in `|C| + 1 = s + 2`**: for every `B` there is
an `s` (`s = 2^{B+1}`) with `B (s + 2) < |encNandCircuit (deadChain s)|`. Its framed gate list grows
like `8 s log s` and the encoding, `2 G(s) + 5` bits (`length_encNandCircuit_deadChain`), like
`16 s log s`; `deadChain_log_le` gives the lower bound `s log s`. -/
theorem deadChain_encoding_superlinear (B : ℕ) :
    ∃ s, B * (s + 2) < (encNandCircuit ⟨1, deadChain s⟩).length := by
  refine ⟨2 ^ (B + 1), ?_⟩
  have h := gateWords_ge B (2 ^ B)
  rw [show 2 ^ B + 2 ^ B = 2 ^ (B + 1) by ring] at h
  have h2 := gateWords_le_length (2 ^ (B + 1))
  have hB : B < 2 ^ B := Nat.lt_two_pow_self
  rw [pow_succ] at h h2 ⊢
  nlinarith

/-- The explicit lower bound: at `s = 2^m`, the encoding has at least `s log s` bits. -/
theorem deadChain_log_le (m : ℕ) :
    2 ^ m * Nat.log 2 (2 ^ m) ≤ (encNandCircuit ⟨1, deadChain (2 ^ m)⟩).length := by
  rw [Nat.log_pow (by norm_num)]
  rcases m with _ | m
  · simp
  · have h := gateWords_ge m (2 ^ m)
    rw [show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring] at h
    have h2 := gateWords_le_length (2 ^ (m + 1))
    rw [pow_succ] at h h2 ⊢
    nlinarith

/-- **The exact length of the dead chain's encoding** (gate 1b external audit, group 3, finding 7 and
instance D): `2 G(s) + 5` bits, with `G(s) = gateWords s` the framed gate list: the unary input count
`1` framed (`3` bits), the framed gate list (`2 G(s) + 1`), and the framed output wire `0` (`1` bit). -/
theorem length_encNandCircuit_deadChain (s : ℕ) :
    (encNandCircuit ⟨1, deadChain s⟩).length = 2 * gateWords s + 5 := by
  show (Circuit.encCircuit encNandOp 1 ⟨1, deadChain s⟩).length = _
  rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
  unfold gateWords
  simp only [Circuit.code, deadChain]
  simp [encUnary_apply, Wire.toNat]
  omega

/-- At `s = 8`: the gate list has `G(8) = Σ_{j<8} (8 size(j) + 7) = 192` bits and the encoding `389`
(the external audit's count). -/
example : gateWords 8 = 192 ∧ (encNandCircuit ⟨1, deadChain 8⟩).length = 389 := by
  have h1 : gateWords 1 = 7 := by
    unfold gateWords
    decide
  have h : gateWords 8 = 192 := by
    have e := fun k => gateWords_succ k
    have hs : (1 : ℕ).size = 1 ∧ (2 : ℕ).size = 2 ∧ (3 : ℕ).size = 2 ∧ (4 : ℕ).size = 3 ∧
        (5 : ℕ).size = 3 ∧ (6 : ℕ).size = 3 ∧ (7 : ℕ).size = 3 := by decide
    have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6
    simp only [zero_add, Nat.reduceAdd] at *
    omega
  exact ⟨h, by rw [length_encNandCircuit_deadChain, h]⟩

/-- **Negative control: the round-1 Eval shape is separated** (gate 1b, round 2, group 3, M2). The
round-1 shape `(L+1)² |C| p(λ)` is, at `λ = 0`, `L = 0` and `|C| = 1 + s`, the number
`(s + 1) p(0) ≤ B (s + 2)` with `B = p(0)`. For every `B` there is a dead chain whose two supported
inputs `b = 0, 1` (on which Eval outputs `[0]` and `[1]`) share a prefix longer than `B (s + 2)` (the
circuit's encoding, superlinear in `s`, `deadChain_encoding_superlinear`), so a machine within that
many steps, which reads at most that many input cells, cannot compute Eval on both (that last step,
about machines, is not formalised here). The current shape `p((L+1)²(|C|+1)(λ+1))` is not
separated (`encEvalInput_deadChain_le`). -/
theorem deadChain_prefix_superlinear (S : LevelledSetup) (B : ℕ) :
    ∃ s : ℕ, ∃ pre : List Bool, B * (s + 2) < pre.length ∧
      (∀ b : Bool, ((0 : ℕ), EvaluationKey.empty,
          (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) ∈ S.EvalSupported 0 ∧
        S.eval 0 .empty ⟨1, deadChain s⟩ [[b]] = pure [b] ∧
        ∃ suf, encEvalInput ((0 : ℕ), EvaluationKey.empty,
          (⟨1, deadChain s⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) = pre ++ suf) := by
  obtain ⟨s, hs⟩ := deadChain_encoding_superlinear B
  refine ⟨s, Encoding.delimit (encUnary 0) ++ (Encoding.delimit (encEvaluationKey .empty) ++
      Encoding.delimit (encNandCircuit ⟨1, deadChain s⟩)), ?_, fun b =>
    ⟨(deadChain_supported S s b).2, (deadChain_supported S s b).1,
      encList encBits [[b]], ?_⟩⟩
  · simp only [List.length_append, Encoding.length_delimit]
    omega
  · simp only [encEvalInput, Encoding.encProd_apply, List.append_assoc]

/-! ### Supported inputs on the clear branch -/

/-- **Enc**: the empty public key, the only one KeyGen outputs at `λ = 0`, is supported at every `L`. -/
theorem encSupported_zero (S : LevelledSetup) (L : ℕ) (b : Bool) :
    ((0 : ℕ), PublicKey.empty, b) ∈ S.EncSupported L :=
  ⟨Keys.clear, by rw [keyGen_support_zero]; rfl, rfl⟩

/-- Negative control: a public key that KeyGen does not output at `λ = 0` is not supported (the set
is not all inputs). -/
theorem not_encSupported_zero (S : LevelledSetup) (L : ℕ) (b : Bool) :
    ((0 : ℕ), PublicKey.modulus 15, b) ∉ S.EncSupported L := by
  rintro ⟨keys, hk, hpk⟩
  rw [keyGen_support_zero, Set.mem_singleton_iff] at hk
  subst hk
  cases hpk

/-- **Dec**: with the empty secret key, **every** word is a supported ciphertext (gate 1b pre-pass,
group 3, finding 2: Dec takes any list of `ν` integers). -/
theorem decSupported_zero (S : LevelledSetup) (L : ℕ) (c : List Bool) :
    ((0 : ℕ), SecretKey.empty, c) ∈ S.DecSupported L :=
  ⟨Keys.clear, by rw [keyGen_support_zero]; rfl, rfl⟩

/-- Negative control: a secret key that KeyGen does not output at `λ = 0` is not supported. -/
theorem not_decSupported_zero (S : LevelledSetup) (L : ℕ) (c : List Bool) :
    ((0 : ℕ), SecretKey.factors 3 5, c) ∉ S.DecSupported L := by
  rintro ⟨keys, hk, hsk⟩
  rw [keyGen_support_zero, Set.mem_singleton_iff] at hk
  subst hk
  cases hsk

/-- **Dec's ciphertext is the last, undelimited component of its input** (gate 1b, round 2,
group 3, M2): for every `λ` and secret key there is a prefix `pre` (`1^λ` and the secret key, both
framed) with `encDecInput (λ, sk, c) = pre ++ c` for **every** word `c`. This is why the bound
"`p(λ)` on any word" of `EfficiencyBounds` can hold for Dec (`DecSupported` takes any word): the input
tape is read-only, so a machine reads `pre` and then at most the first `4tν` bits of `c`, and never
has to scan the rest of `c`. It would fail for an encoding that framed the ciphertext (`delimit c`
is not `c` behind a prefix) or put it before the key. -/
theorem encDecInput_suffix (lam : ℕ) (sk : SecretKey) :
    ∃ pre : List Bool, ∀ c : List Bool, encDecInput (lam, sk, c) = pre ++ c :=
  ⟨Encoding.delimit (encUnary lam) ++ Encoding.delimit (encSecretKey sk), fun c => by
    simp [encDecInput, Encoding.encProd_apply, encBits]⟩

/-- **The earlier, narrower supported set of Dec**: the outputs of Eval, under the evaluation key of
the same output of KeyGen, on a circuit of depth at most `L` (gate 1b pre-pass, group 3, finding 2). -/
def DecSupportedEvalOutputs (S : LevelledSetup) (L : ℕ) : Set (ℕ × SecretKey × List Bool) :=
  {a | match a with
    | (lam, sk, c) => ∃ keys ∈ (ProbComp.eval (S.keyGen lam L).run).support, keys.sk = sk ∧
      ∃ (C : Σ ℓ, Circuit nandSignature ℓ 1) (cs : List (List Bool)), C.2.depth ≤ L ∧
        c ∈ (ProbComp.eval (S.eval lam keys.evk C cs).run).support}

/-- Negative control: the three-bit word `101` is a supported input of Dec at `λ = 0`, but not of the
narrower set, since every output of Eval on the clear branch is one bit. -/
theorem decSupported_separates (S : LevelledSetup) (L : ℕ) :
    ((0 : ℕ), SecretKey.empty, [true, false, true]) ∈ S.DecSupported L ∧
      ((0 : ℕ), SecretKey.empty, [true, false, true]) ∉ DecSupportedEvalOutputs S L := by
  refine ⟨decSupported_zero S L _, ?_⟩
  rintro ⟨keys, hk, -, C, cs, -, hc⟩
  rw [keyGen_support_zero, Set.mem_singleton_iff] at hk
  subst hk
  simp [LevelledSetup.eval, not_tests_zero S, DrawComp.run, cappedRun] at hc

/-- A circuit with one input and one gate `NAND(x₀, x₀)`, its output: depth `1`. -/
def oneGate : Circuit nandSignature 1 1 :=
  { program := Program.empty.gate ⟨NandOp.nand, ![.input 0, .input 0]⟩, outputs := ![.gate 0] }

/-- `oneGate` has depth `1` (its gate is live, unlike the dead chain's). -/
theorem oneGate_depth : oneGate.depth = 1 := by decide

/-- **Eval**: the circuit `oneGate` on a fresh ciphertext is supported at `L = 1`; negative controls:
not at `L = 0` (depth `1 > 0`), and a word longer than a ciphertext (`4t + 1` bits) is not supported
(since the gate 1b external audit, any word of at most `4t` bits is, not only outputs of Enc). -/
theorem evalSupported_oneGate (S : LevelledSetup) (b : Bool) :
    ((0 : ℕ), EvaluationKey.empty, (⟨1, oneGate⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) ∈
        S.EvalSupported 1 ∧
      ((0 : ℕ), EvaluationKey.empty, (⟨1, oneGate⟩ : Σ ℓ, Circuit nandSignature ℓ 1), [[b]]) ∉
        S.EvalSupported 0 ∧
      ((0 : ℕ), EvaluationKey.empty, (⟨1, deadChain 0⟩ : Σ ℓ, Circuit nandSignature ℓ 1),
        [List.replicate (4 * (S.prm 0).t + 1) b]) ∉ S.EvalSupported 0 := by
  refine ⟨⟨Keys.clear, by rw [keyGen_support_zero]; rfl, rfl, by rw [oneGate_depth], rfl, ?_⟩,
    ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    have := one_le_t S 0
    simp only [List.length_singleton]
    omega
  · rintro ⟨-, -, -, hd, -⟩
    rw [oneGate_depth] at hd
    omega
  · rintro ⟨keys, -, -, -, -, hcs⟩
    have := hcs (List.replicate (4 * (S.prm 0).t + 1) b) (by simp)
    simp only [List.length_replicate] at this
    omega

/-- A circuit with two inputs and no gate, its output the first input wire: depth `0`. -/
def projTwo : Circuit nandSignature 2 1 :=
  { program := .empty, outputs := ![.input 0] }

/-- `projTwo` has depth `0`. -/
theorem projTwo_depth : projTwo.depth = 0 := by decide

/-- The Eval input `(0, evk, projTwo, cs)` at `λ = 0` (the clear branch). -/
abbrev projTwoInput (evk : EvaluationKey) (cs : List (List Bool)) :
    ℕ × EvaluationKey × (Σ ℓ, Circuit nandSignature ℓ 1) × List (List Bool) :=
  ((0 : ℕ), evk, ⟨2, projTwo⟩, cs)

/-- **`EvalSupported` on two input words** (gate 1 delta external audit, group 1, finding 3), at
`λ = 0`, `L = 0`, with the depth-`0` two-input circuit `projTwo`: each conjunct of the definition
is isolated by a single change.
- Positive control: the word lengths `(0, 4t)` are accepted (the empty word and a `4t`-bit word).
- The **later entries** of `∀ c ∈ cs`: the lengths `(0, 4t + 1)` are rejected (only the second word
  is too long; a check of the first word only, which `evalSupported_boundary` and
  `evalSupported_oneGate` with their single word do not exclude, would accept it).
- The **number of words** `cs.length = C.1`: one word (a missing word) and three words (an extra
  word), all of them empty and so within the width, are rejected.
- The **evaluation key**: `EvaluationKey.zero` (a dummy key's) in place of `EvaluationKey.empty`,
  with the accepted words, is rejected (KeyGen outputs only the empty keys at `λ = 0`). -/
theorem evalSupported_projTwo (S : LevelledSetup) (b : Bool) :
    projTwoInput .empty [[], List.replicate (4 * (S.prm 0).t) b] ∈ S.EvalSupported 0 ∧
      projTwoInput .empty [[], List.replicate (4 * (S.prm 0).t + 1) b] ∉ S.EvalSupported 0 ∧
      projTwoInput .empty [[]] ∉ S.EvalSupported 0 ∧
      projTwoInput .empty [[], [], []] ∉ S.EvalSupported 0 ∧
      projTwoInput .zero [[], List.replicate (4 * (S.prm 0).t) b] ∉ S.EvalSupported 0 := by
  refine ⟨⟨Keys.clear, by rw [keyGen_support_zero]; rfl, rfl, by rw [projTwo_depth], rfl, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  · rintro ⟨keys, -, -, -, -, hcs⟩
    have := hcs (List.replicate (4 * (S.prm 0).t + 1) b) (by simp)
    simp only [List.length_replicate] at this
    omega
  · rintro ⟨keys, -, -, -, hl, -⟩
    simp at hl
  · rintro ⟨keys, -, -, -, hl, -⟩
    simp at hl
  · rintro ⟨keys, hk, he, -⟩
    rw [keyGen_support_zero, Set.mem_singleton_iff] at hk
    subst hk
    cases he

/-! ### Coin maps (`decCoinsOf`, `readCoinsOf`, `drawDecCoins`) -/

/-- Toy transition parameters with two CRT primes and two small primes: `𝒫 = {2, 7}`,
`ℛ = {3, 5}`, `d_r = 1`; the variables are `z_{3,0,a}` (`a = 1, 2`) and `z_{5,0,a}` (`a = 1..4`), and
a decryption polynomial has `K V = 2 · 6 = 12` coins. -/
def coinπ : TransitionParams :=
  { t := 64, Kstar := 2, T := 0, w := fun _ => 1, P := {2, 7}, R := {3, 5}, d := fun _ => 1,
    W := fun _ => 3 }

/-- The CRT primes in increasing order. -/
theorem pList_coinπ : pList coinπ = [2, 7] := by
  simp only [pList, coinπ]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

/-- The small primes in increasing order. -/
theorem rList_coinπ : rList coinπ = [3, 5] := by
  simp only [rList, coinπ]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

/-- The twelve keys `(P, r, v)` of one decryption polynomial, by `P`, then `r`, then `v`. -/
theorem decCoinKeys_coinπ : decCoinKeys coinπ =
    [(2, 3, (3, 0, 1)), (2, 3, (3, 0, 2)), (2, 5, (5, 0, 1)), (2, 5, (5, 0, 2)), (2, 5, (5, 0, 3)),
      (2, 5, (5, 0, 4)), (7, 3, (3, 0, 1)), (7, 3, (3, 0, 2)), (7, 5, (5, 0, 1)), (7, 5, (5, 0, 2)),
      (7, 5, (5, 0, 3)), (7, 5, (5, 0, 4))] := by
  rw [decCoinKeys, pList_coinπ, rList_coinπ]
  rfl

/-- The CRT prime `2`. -/
def P2 : coinπ.P := ⟨2, by decide⟩
/-- The CRT prime `7`. -/
def P7 : coinπ.P := ⟨7, by decide⟩
/-- The small prime `3`. -/
def R3 : coinπ.R := ⟨3, by decide⟩
/-- The small prime `5`. -/
def R5 : coinπ.R := ⟨5, by decide⟩
/-- The variable `z_{3,0,1}`. -/
def w301 : Var coinπ := ⟨(3, 0, 1), by decide⟩
/-- The variable `z_{5,0,1}`. -/
def w501 : Var coinπ := ⟨(5, 0, 1), by decide⟩

/-- Coins in range, listed in the order of `decCoinKeys` (each below its prime). -/
def coinVals : List ℕ := [1, 2, 1, 2, 3, 4, 2, 1, 4, 3, 2, 1]

/-- **`decCoinsOf` puts the coin listed for `(P, r, v)` on the variable `v` of the read `(P, r)`, and
`0` on the variables of other primes**: the read `(2, 5)` gets `1` on `z_{5,0,1}` (entry `2`), the
read `(7, 5)` gets `4` (entry `8`), the read `(7, 3)` gets `2` on `z_{3,0,1}` (entry `6`), and the
read `(2, 3)` gets `0` on `z_{5,0,1}`, a variable of `5`. -/
theorem decCoinsOf_coinπ :
    (decCoinsOf coinπ coinVals P2 R5 w501 : ℕ) = 1 ∧ (decCoinsOf coinπ coinVals P7 R5 w501 : ℕ) = 4 ∧
      (decCoinsOf coinπ coinVals P7 R3 w301 : ℕ) = 2 ∧
      (decCoinsOf coinπ coinVals P2 R3 w501 : ℕ) = 0 := by
  simp only [decCoinsOf, decCoinKeys_coinπ]
  decide

/-- A plausible wrong coin map: index the coins by the variable alone (its position in
`varTriples`), ignoring the CRT prime `P`. -/
noncomputable def decCoinsByVar (π : TransitionParams) (vals : List ℕ) : DecCoins π :=
  fun _ r v => ⟨(vals.getD ((varTriples π).idxOf v.1) 0) % max r.1 1,
    Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

/-- Negative control: indexing by the variable gives the reads of the two CRT primes the same coin on
`z_{5,0,1}`, where `decCoinsOf` gives them independent entries (`1` and `4`). -/
theorem decCoinsByVar_coinπ :
    decCoinsByVar coinπ coinVals P2 R5 w501 = decCoinsByVar coinπ coinVals P7 R5 w501 ∧
      decCoinsOf coinπ coinVals P2 R5 w501 ≠ decCoinsOf coinπ coinVals P7 R5 w501 := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrArg Fin.val h
  rw [decCoinsOf_coinπ.1, decCoinsOf_coinπ.2.1] at this
  omega

/-- The run of a program of the scheme with **deterministic answers** to its requests, mapped over a
list. -/
theorem interpret_id_mapM {α β : Type} (answer : SamplerRequest → Option ℕ) (f : α → DrawComp β)
    (l : List α) :
    OracleComp.interpret (m := Id) answer (l.mapM f) =
      l.map fun a => OracleComp.interpret (m := Id) answer (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, OracleComp.interpret_bind]
    simp only [OracleComp.interpret_bind, ih, OracleComp.interpret_pure, List.map_cons]
    rfl

/-- **`drawDecCoins` agrees with `decCoinsOf`**: with any answer function (stateless: a request is
answered by a function of the request), it is `decCoinsOf` of the answers to one field request **for
the prime `r` of each key** `(P, r, v)`, in the order of `decCoinKeys` (an exhausted sampler counting
as `0`). A stateless answer cannot tell fresh draws from reused ones (`drawDecCoinsPerPrime` below);
`run_interpret_pop_drawDecCoins` uses a stateful interpreter. -/
theorem interpret_drawDecCoins (π : TransitionParams) (answer : SamplerRequest → Option ℕ) :
    OracleComp.interpret (m := Id) answer (drawDecCoins π) =
      decCoinsOf π ((decCoinKeys π).map fun k => (answer (.field π.t k.2.1)).getD 0) := by
  rw [drawDecCoins, OracleComp.interpret_bind, interpret_id_mapM]
  rfl

/-- On the toy parameters, with the field sampler for `r` answering `r - 1`, every coin of the read
`(P, r)` is `r - 1`: `4` on `z_{5,0,1}` for the read `(2, 5)`, `2` on `z_{3,0,1}` for the read
`(7, 3)`. -/
theorem drawDecCoins_coinπ :
    let answer : SamplerRequest → Option ℕ := fun q => match q with
      | .field _ r => some (r - 1)
      | _ => none
    (OracleComp.interpret (m := Id) answer (drawDecCoins coinπ) P2 R5 w501 : ℕ) = 4 ∧
      (OracleComp.interpret (m := Id) answer (drawDecCoins coinπ) P7 R3 w301 : ℕ) = 2 := by
  intro answer
  rw [interpret_drawDecCoins]
  simp only [decCoinsOf, decCoinKeys_coinπ]
  decide

/-- **`readCoinsOf`** (one read at `r`): the coin listed for the `i`-th variable of `r` goes to that
variable, and `0` to the variables of other primes (read at `5`: `3` on `z_{5,0,3}` (entry `2`),
`0` on `z_{3,0,1}`). -/
theorem readCoinsOf_coinπ :
    (readCoinsOf coinπ 5 [1, 2, 3, 4] ⟨(5, 0, 3), by decide⟩ : ℕ) = 3 ∧
      (readCoinsOf coinπ 5 [1, 2, 3, 4] w301 : ℕ) = 0 := by
  decide

/-- **A stateful interpreter of the requests**: each request takes the next answer of a list (`none`
when the list is used up), so repeated requests get successive answers. -/
def popAnswer : SamplerRequest → StateM (List ℕ) (Option ℕ) := fun _ s => (s.head?, s.tail)

/-- One field request takes the next answer. -/
theorem run_interpret_pop_drawField (t r a : ℕ) (s : List ℕ) :
    (OracleComp.interpret popAnswer (drawField t r)).run (a :: s) = (a, s) := rfl

/-- Field requests mapped over a list of keys take one answer each, in order. -/
theorem run_interpret_pop_mapM_field (t : ℕ) (keys : List (ℕ × ℕ × (ℕ × ℕ × ℕ))) (s : List ℕ)
    (h : keys.length ≤ s.length) :
    (OracleComp.interpret popAnswer (keys.mapM fun k => drawField t k.2.1)).run s =
      (s.take keys.length, s.drop keys.length) := by
  induction keys generalizing s with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a, s', rfl⟩ : ∃ a s', s = a :: s' := by
      cases s with
      | nil => simp at h
      | cons a s' => exact ⟨a, s', rfl⟩
    have := ih s' (by simpa using h)
    rw [List.mapM_cons, OracleComp.interpret_bind, StateT.run_bind, run_interpret_pop_drawField]
    show (OracleComp.interpret popAnswer ((ks.mapM fun k => drawField t k.2.1) >>= fun xs =>
      pure (a :: xs))).run s' = _
    rw [OracleComp.interpret_bind, StateT.run_bind, this]
    rfl

/-- **`drawDecCoins` draws fresh coins** (gate 1b external audit, group 3, finding 5 and instance B):
run with the stateful interpreter on the twelve answers `coinVals`, it consumes all of them, one per
key in the order of `decCoinKeys`, and returns `decCoinsOf coinVals` (so the reads `(2, 5)` and
`(7, 5)` get `1` and `4` on `z_{5,0,1}`, `decCoinsOf_coinπ`). -/
theorem run_interpret_pop_drawDecCoins :
    (OracleComp.interpret popAnswer (drawDecCoins coinπ)).run coinVals =
      (decCoinsOf coinπ coinVals, []) := by
  rw [drawDecCoins, OracleComp.interpret_bind, StateT.run_bind,
    run_interpret_pop_mapM_field _ _ _ (by rw [decCoinKeys_coinπ]; rfl)]
  rw [decCoinKeys_coinπ]
  rfl

/-- Mutant: draw one field element per small prime `r` and reuse it for every key `(P, r, v)` of `r`. -/
noncomputable def drawDecCoinsPerPrime (π : TransitionParams) : DrawComp (DecCoins π) := do
  let vs ← (rList π).mapM fun r => drawField π.t r
  pure (decCoinsOf π ((decCoinKeys π).map fun k => vs.getD ((rList π).idxOf k.2.1) 0))

/-- The mutant agrees with `drawDecCoins` under every stateless answer function, so
`interpret_drawDecCoins` cannot tell it apart. -/
theorem interpret_drawDecCoinsPerPrime (answer : SamplerRequest → Option ℕ) :
    OracleComp.interpret (m := Id) answer (drawDecCoinsPerPrime coinπ) =
      OracleComp.interpret (m := Id) answer (drawDecCoins coinπ) := by
  rw [interpret_drawDecCoins, drawDecCoinsPerPrime, OracleComp.interpret_bind, interpret_id_mapM,
    decCoinKeys_coinπ, rList_coinπ]
  rfl

/-- **Negative control: the reusing mutant is told apart by the stateful interpreter**: on the same
answers it consumes only two of them and gives the reads `(2, 5)` and `(7, 5)` the same coin on
`z_{5,0,1}` (where `drawDecCoins` gives `1` and `4`). -/
theorem drawDecCoinsPerPrime_reuses :
    let c := ((OracleComp.interpret popAnswer (drawDecCoinsPerPrime coinπ)).run coinVals).1
    c P2 R5 w501 = c P7 R5 w501 ∧
      ((OracleComp.interpret popAnswer (drawDecCoinsPerPrime coinπ)).run coinVals).2 ≠ [] := by
  intro c
  have h : (OracleComp.interpret popAnswer (drawDecCoinsPerPrime coinπ)).run coinVals =
      (decCoinsOf coinπ ((decCoinKeys coinπ).map fun k => [1, 2].getD ([3, 5].idxOf k.2.1) 0),
        coinVals.drop 2) := by
    rw [drawDecCoinsPerPrime, OracleComp.interpret_bind, StateT.run_bind, rList_coinπ]
    rfl
  rw [show c = _ from congrArg Prod.fst h, h]
  refine ⟨?_, by decide⟩
  simp only [decCoinsOf, decCoinKeys_coinπ]
  decide

/-! ### `coeffsOn` -/

/-- Toy transition parameters with one prime `r = 3`, `d_3 = 1` and `g = 1`: the variables
`z_{3,0,1}`, `z_{3,0,2}`, and the sets of at most one of them `∅, {z_{3,0,1}}, {z_{3,0,2}}`. -/
def coefπ : TransitionParams :=
  { t := 64, Kstar := 2, T := 0, w := fun _ => 1, P := {2}, R := {3}, d := fun _ => 1,
    W := fun _ => 3 }

/-- The variable `z_{3,0,1}` of `coefπ`. -/
def u301 : Var coefπ := ⟨(3, 0, 1), by decide⟩
/-- The variable `z_{3,0,2}` of `coefπ`. -/
def u302 : Var coefπ := ⟨(3, 0, 2), by decide⟩

/-- The sets of at most `g = 1` variables, the empty set first (`J = 3`). -/
theorem monomialSets_coefπ : monomialSets coefπ = [∅, {u301}, {u302}] := by
  unfold monomialSets dictionaryList
  rw [show dictionary coefπ = ([∅, {u301}, {u302}] : List (Finset (Var coefπ))).toFinset by decide]
  refine (List.toFinset_sort _ (by decide)).2 ?_
  let varOrder : LinearOrder (Var coefπ) := LinearOrder.lift'
    (fun v => (toLex (v.r, toLex (v.j, v.a)) : ℕ ×ₗ (ℕ ×ₗ ℕ)))
    (fun _ _ h => Subtype.ext h)
  let : LE (Var coefπ) := varOrder.toLE
  change [∅, {u301}, {u302}].Pairwise (fun (I J : Finset (Var coefπ)) => (toLex (I.card, I.sort) : ℕ ×ₗ List (Var coefπ)) ≤
    toLex (J.card, J.sort))
  simp (disch := decide) only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, and_true,
    Finset.sort_empty, Finset.sort_singleton]
  decide

/-- **`coeffsOn` lists coefficients**: `3 + 5 z_{3,0,1}` has the coefficients `[3, 5, 0]` on
`∅, {z_{3,0,1}}, {z_{3,0,2}}`. -/
theorem coeffsOn_coefπ :
    coeffsOn coefπ (MvPolynomial.C 3 + MvPolynomial.C 5 * MvPolynomial.X u301) = [3, 5, 0] := by
  have hne : u301 ≠ u302 := by decide
  simp only [coeffsOn, monomialSets_coefπ, List.map_cons, List.map_nil, Finset.sum_empty,
    Finset.sum_singleton]
  have h1 : ¬ (0 : Var coefπ →₀ ℕ) = Finsupp.single u301 1 := fun h => by simpa using h.symm
  have h2 : ¬ (0 : Var coefπ →₀ ℕ) = Finsupp.single u302 1 := fun h => by simpa using h.symm
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h1, h2, ↓reduceIte, Finsupp.single_left_inj
    one_ne_zero, hne, Finsupp.single_eq_zero]
  norm_num

/-- Negative control: the values at the indicator points `𝟏_I` (a plausible confusion of coefficients
with values) are `[3, 8, 3]`, not the coefficients. -/
theorem valuesOn_coefπ :
    (monomialSets coefπ).map (fun I => MvPolynomial.eval (fun v => if v ∈ I then (1 : ℤ) else 0)
      (MvPolynomial.C 3 + MvPolynomial.C 5 * MvPolynomial.X u301)) = [3, 8, 3] := by
  have hne : u301 ≠ u302 := by decide
  simp [monomialSets_coefπ, hne]

/-! ### `paramTable` depends on `λ` only through `⌈log(λ+2)⌉` -/

/-- The parameters at `λ` depend on `λ` only through `logLam λ`. -/
theorem params_eq_of_logLam (α θ δ' : ℚ) {lam lam' : ℕ} (h : logLam lam = logLam lam') :
    params α θ δ' lam = params α θ δ' lam' := by
  simp only [params, h]

/-- The setup tests at `λ` depend on `λ` only through `logLam λ`. -/
theorem setupTests_of_logLam (α θ δ' : ℚ) {lam lam' : ℕ} (h : logLam lam = logLam lam')
    (hT : SetupTests α θ δ' lam) : SetupTests α θ δ' lam' := by
  have hp := params_eq_of_logLam α θ δ' h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hp]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · rw [← h]; exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

/-- **`paramTable` factors through `v = ⌈log(λ+2)⌉`**: `f v = paramTable (2^v - 2)` satisfies
`f (logLam λ) = paramTable λ` for every `λ`, the factorization that `EfficiencyBounds` asks of the
deterministic machine (which reads `v` in unary). -/
theorem paramTable_factors (S : LevelledSetup) :
    ∃ f : ℕ → ParamTable, ∀ lam, f (logLam lam) = S.paramTable lam := by
  refine ⟨fun v => S.paramTable (2 ^ v - 2), fun lam => ?_⟩
  have hv : 1 ≤ logLam lam := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have h2 : 2 ≤ 2 ^ logLam lam := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ logLam lam := Nat.pow_le_pow_right (by norm_num) hv
  have hl : logLam (2 ^ logLam lam - 2) = logLam lam := by
    rw [logLam, Nat.sub_add_cancel h2, Nat.clog_pow 2 _ (by norm_num)]
  have hp := params_eq_of_logLam S.alpha S.theta S.delta' hl
  have hT : S.Tests (2 ^ logLam lam - 2) ↔ S.Tests lam :=
    ⟨setupTests_of_logLam _ _ _ hl, setupTests_of_logLam _ _ _ hl.symm⟩
  simp only [LevelledSetup.paramTable, LevelledSetup.prm, LevelledSetup.tp, hp]
  congr 1
  exact decide_eq_decide.mpr hT

/-- `logLam 1 = logLam 2 = 2`. -/
theorem logLam_one_two : logLam 1 = 2 ∧ logLam 2 = 2 := by decide

/-- Negative control: a table that recorded `λ` itself, or `⌊log(λ+2)⌋` (the floor in place of the
ceiling), would not factor through `v`: `λ = 1, 2` share `v = 2` but differ there. -/
theorem not_factor_lam :
    (¬ ∃ f : ℕ → ℕ, ∀ lam, f (logLam lam) = lam) ∧
      ¬ ∃ f : ℕ → ℕ, ∀ lam, f (logLam lam) = Nat.log 2 (lam + 2) := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · have h1 := hf 1
    have h2 := hf 2
    rw [logLam_one_two.1] at h1
    rw [logLam_one_two.2] at h2
    omega
  · have h1 := hf 1
    have h2 := hf 2
    rw [logLam_one_two.1] at h1
    rw [logLam_one_two.2] at h2
    have : Nat.log 2 (1 + 2) ≠ Nat.log 2 (2 + 2) := by decide
    exact this (h1.symm.trans h2)

/-! ### `slotComputation` on identity and constant slots -/

/-- No coins listed give the zero coins. -/
theorem decCoinsOf_nil (π : TransitionParams) : decCoinsOf π [] = zeroDecCoins π := by
  funext P r v
  simp [decCoinsOf, zeroDecCoins]

private theorem slotOutput_of_psi {π : TransitionParams} (pub : TransitionPublic π)
    (gate : SlotGate) (coins₀ coins₁ : SlotCoins π)
    (h : slotPsi pub coins₀ gate = slotPsi pub coins₁ gate) :
    slotOutput pub gate coins₀ = slotOutput pub gate coins₁ := by
  simp only [slotOutput, evalMonomials, slotCoeff, h]

/-- **An identity slot uses only its first coin list**: the slot computation is the slot output with
the coins the scheme draws for an identity slot, `![c₀, zeroDecCoins]` (`drawSlotCoins`), whatever
the second list. -/
theorem slotComputation_id (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (c : ℕ)
    (coins₀ coins₁ : List ℕ) :
    S.slotComputation (lam, d, .id c, coins₀, coins₁) =
      slotOutput (d.toPublic (S.tp lam)) (.id c)
        ![decCoinsOf (S.tp lam) coins₀, zeroDecCoins (S.tp lam)] := by
  unfold LevelledSetup.slotComputation
  apply slotOutput_of_psi
  funext z
  simp only [slotPsi, Matrix.cons_val_zero]

/-- The empty tape is represented by zero coins, and a constant gate ignores both tapes. -/
theorem slotComputation_zero (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (c : ℕ) (b : Bool)
    (coins₀ coins₁ : List ℕ) :
    S.slotComputation (lam, d, .id c, [], coins₁) =
        slotOutput (d.toPublic (S.tp lam)) (.id c) (fun _ => zeroDecCoins (S.tp lam)) ∧
      S.slotComputation (lam, d, .const b, coins₀, coins₁) =
        slotOutput (d.toPublic (S.tp lam)) (.const b) (fun _ => zeroDecCoins (S.tp lam)) := by
  refine ⟨?_, ?_⟩
  · rw [slotComputation_id, decCoinsOf_nil]
    apply slotOutput_of_psi
    funext z
    simp only [slotPsi, Matrix.cons_val_zero]
  · unfold LevelledSetup.slotComputation
    exact slotOutput_of_psi _ _ _ _ rfl

/-- Negative control (on the coins, not on the output): one listed coin is not the zero coins, so the
first list of an identity slot is not ignored (`decCoinsOf` of `[1]` puts `1` on `z_{3,0,1}` of
`(2, 3)`). -/
theorem decCoinsOf_one_ne_zero : decCoinsOf coinπ [1] ≠ zeroDecCoins coinπ := by
  intro h
  have := congrArg Fin.val (congrFun (congrFun (congrFun h P2) R3) w301)
  revert this
  simp only [decCoinsOf, decCoinKeys_coinπ, zeroDecCoins]
  decide

/-! ### `TransitionData.WellFormed` on a toy key (gate 1b, round 2, group 3, M2) -/

/-- Toy transition parameters: `t = 3` (moduli `35 = 5 · 7`), `ℛ = {3}`, `d_3 = 1`, `g = 0`. -/
def wfπ : TransitionParams :=
  { t := 3, Kstar := 0, T := 0, w := fun _ => 0, P := {2}, R := {3}, d := fun _ => 1,
    W := fun _ => 0 }

/-- A public part with the shapes of the scheme at `wfπ`: `N = N' = 35`, `𝐀_3` with `4t = 12` rows of
one entry below `3`, `𝐲_3` with `12` entries below `3`, and one residue below `35²` (`J = 1`; here
`1`, a unit, but `WellFormed` asks only the range: `wellFormed_monomial_zero`). -/
def wfData : TransitionData := ⟨35, 35, [List.replicate 12 [1]], [List.replicate 12 2], [1]⟩

/-- `ℛ = {3}` in increasing order. -/
theorem rList_wfπ : rList wfπ = [3] := by simp [rList, wfπ]

/-- With `g = 0` there is one set of variables, the empty one (`J = 1`). -/
theorem monomialSets_wfπ : (monomialSets wfπ).length = 1 := by
  rw [monomialSets, dictionaryList, Finset.length_sort]
  decide

/-- `35 = 5 · 7` is a modulus for `t = 3`. -/
theorem isModulus_three_35 : IsModulus 3 35 :=
  ⟨5, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `15 = 3 · 5` is not a modulus for `t = 3` (`3 ∉ [4, 8)`). -/
theorem not_isModulus_three_15 : ¬ IsModulus 3 15 := by
  rintro ⟨p, q, hp, hq, -, h1, h2, h3, h4, h⟩
  norm_num at h1 h2 h3 h4
  interval_cases p <;> interval_cases q <;> omega

/-- **`WellFormed` holds on a key with the scheme's shapes** (`wfData` at `wfπ`). -/
theorem wellFormed_wfData : wfData.WellFormed wfπ := by
  refine ⟨isModulus_three_35, isModulus_three_35, ?_, ?_, ?_, ?_⟩
  · rw [rList_wfπ]
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    intro row hrow
    simp only [List.mem_replicate] at hrow
    rw [hrow.2]
    exact ⟨rfl, by simp⟩
  · rw [rList_wfπ]
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    intro a ha
    simp only [List.mem_replicate] at ha
    omega
  · rw [monomialSets_wfπ]
    rfl
  · intro c hc
    simp only [wfData, List.mem_singleton] at hc
    subst hc
    show 1 < 35 ^ 2
    norm_num

/-- **Negative controls: several clauses of `WellFormed` each reject a nearby key** (a `WellFormed`
without that clause would accept it): an entry of `𝐀_3` equal to `r = 3` (entries must be below `r`);
`t = 3` rows instead of `4t = 12` in `𝐀_3` and `𝐲_3` (a `WellFormed` asking `t` rows, or no row
count); `N = 15`, not a modulus for `t = 3`; two residues for `J = 1` sets. The remaining clauses
are tested one change at a time by `not_wellFormed_isolated`. -/
theorem not_wellFormed_controls :
    ¬ (⟨35, 35, [List.replicate 12 [3]], [List.replicate 12 2], [1]⟩ : TransitionData).WellFormed
        wfπ ∧
      ¬ (⟨35, 35, [List.replicate 3 [1]], [List.replicate 3 2], [1]⟩ : TransitionData).WellFormed
        wfπ ∧
      ¬ (⟨15, 35, [List.replicate 12 [1]], [List.replicate 12 2], [1]⟩ : TransitionData).WellFormed
        wfπ ∧
      ¬ (⟨35, 35, [List.replicate 12 [1]], [List.replicate 12 2], [1, 1]⟩ :
        TransitionData).WellFormed wfπ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => not_isModulus_three_15 h.1, fun h => ?_⟩
  · have hA := h.2.2.1
    rw [rList_wfπ] at hA
    obtain ⟨⟨-, hrows⟩, -⟩ := List.forall₂_cons.mp hA
    have := (hrows [3] (by simp)).2 3 (by simp)
    omega
  · have hA := h.2.2.1
    rw [rList_wfπ] at hA
    obtain ⟨⟨hlen, -⟩, -⟩ := List.forall₂_cons.mp hA
    simp [wfπ] at hlen
  · have := h.2.2.2.2.1
    rw [monomialSets_wfπ] at this
    simp at this

/-- **Negative controls, one change each** (gate 1b external audit, group 3, finding 6): the target
modulus `N' = 15` (not a modulus for `t = 3`); one row of `𝐀_3` with two entries (rows have `d_3 = 1`
entries); one entry of `𝐲_3` equal to `r = 3`; a `𝐲_3` of `11` entries (`4t = 12` asked); and the
out-of-range integer `1225 = N'²` (the residues must be below `N'²`; `1225` is zero modulo `N'²`, not a
unit). Each keeps the other clauses true, so each isolates one clause. -/
theorem not_wellFormed_isolated :
    ¬ (⟨35, 15, [List.replicate 12 [1]], [List.replicate 12 2], [1]⟩ : TransitionData).WellFormed
        wfπ ∧
      ¬ (⟨35, 35, [List.replicate 11 [1] ++ [[1, 1]]], [List.replicate 12 2], [1]⟩ :
        TransitionData).WellFormed wfπ ∧
      ¬ (⟨35, 35, [List.replicate 12 [1]], [List.replicate 11 2 ++ [3]], [1]⟩ :
        TransitionData).WellFormed wfπ ∧
      ¬ (⟨35, 35, [List.replicate 12 [1]], [List.replicate 11 2], [1]⟩ :
        TransitionData).WellFormed wfπ ∧
      ¬ (⟨35, 35, [List.replicate 12 [1]], [List.replicate 12 2], [1225]⟩ :
        TransitionData).WellFormed wfπ := by
  refine ⟨fun h => not_isModulus_three_15 h.2.1, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hA := h.2.2.1
    rw [rList_wfπ] at hA
    obtain ⟨⟨-, hrows⟩, -⟩ := List.forall₂_cons.mp hA
    have := (hrows [1, 1] (by simp)).1
    simp [wfπ] at this
  · have hy := h.2.2.2.1
    rw [rList_wfπ] at hy
    obtain ⟨⟨-, hent⟩, -⟩ := List.forall₂_cons.mp hy
    have := hent 3 (by simp)
    omega
  · have hy := h.2.2.2.1
    rw [rList_wfπ] at hy
    obtain ⟨⟨hlen, -⟩, -⟩ := List.forall₂_cons.mp hy
    simp [wfπ] at hlen
  · have := h.2.2.2.2.2 1225 (by simp)
    simp at this

/-- **The last clause asks a range, not a unit** (gate 1 delta external audit, group 1, finding 6),
positive control: `wfData` with the residue `0`, not a unit modulo `35²`, is well formed. A
`WellFormed` that also asked a unit would reject it. -/
theorem wellFormed_monomial_zero :
    ¬ IsUnit ((0 : ℕ) : ZMod (35 ^ 2)) ∧
      (⟨35, 35, [List.replicate 12 [1]], [List.replicate 12 2], [0]⟩ : TransitionData).WellFormed
        wfπ := by
  refine ⟨by simp; decide, isModulus_three_35, isModulus_three_35, wellFormed_wfData.2.2.1,
    wellFormed_wfData.2.2.2.1, wellFormed_wfData.2.2.2.2.1, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  show 0 < 35 ^ 2
  norm_num

/-- Negative control, one change from `wfData`: the residue `1226`, coprime to `35` (so a unit
modulo `35²` after reduction, `1226 ≡ 1`), is not below `35² = 1225`, and is rejected. A
`WellFormed` that asked "coprime to `N'`" (or a unit after reduction) instead of the range would
accept it. -/
theorem not_wellFormed_monomial_1226 :
    Nat.Coprime 1226 35 ∧
      ¬ (⟨35, 35, [List.replicate 12 [1]], [List.replicate 12 2], [1226]⟩ :
        TransitionData).WellFormed wfπ := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h.2.2.2.2.2 1226 (by simp)
  simp at this

private def twoFieldParams : TransitionParams :=
  { wfπ with R := {3, 5}, d := fun r => if r = 3 then 1 else 2 }

private def twoFieldData : TransitionData :=
  ⟨35, 35, [List.replicate 12 [1], List.replicate 12 [4, 4]],
    [List.replicate 12 2, List.replicate 12 4], [1]⟩

private theorem rList_twoFieldParams : rList twoFieldParams = [3, 5] := by
  simp only [rList, twoFieldParams]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

private theorem monomialSets_twoFieldParams : (monomialSets twoFieldParams).length = 1 := by
  have onlyEmpty : dictionary twoFieldParams = {∅} := by
    ext I
    simp only [dictionary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have cap := h.1 v.r (TransitionParams.mem_varSet.mp v.2).1
      have mem : v ∈ I.filter (fun x => x.r = v.r) := Finset.mem_filter.mpr ⟨hv, rfl⟩
      have pos := Finset.card_pos.mpr ⟨v, mem⟩
      rw [show twoFieldParams.g v.r = 0 by simp [TransitionParams.g, twoFieldParams, wfπ]] at cap
      exact (Nat.not_lt_zero _) (pos.trans_le cap)
    · rintro rfl
      simp
  rw [monomialSets, dictionaryList, Finset.length_sort, onlyEmpty, Finset.card_singleton]

/-- Each matrix and vector block is paired with its field in `rList` order. Reversing either field
association rejects this key. -/
private theorem wellFormed_twoFields : twoFieldData.WellFormed twoFieldParams := by
  refine ⟨isModulus_three_35, isModulus_three_35, ?_, ?_, ?_, ?_⟩
  · rw [rList_twoFieldParams]
    norm_num [twoFieldData, twoFieldParams, wfπ, List.forall₂_cons, List.mem_replicate]
  · rw [rList_twoFieldParams]
    norm_num [twoFieldData, twoFieldParams, wfπ, List.forall₂_cons, List.mem_replicate]
  · rw [monomialSets_twoFieldParams]
    rfl
  · norm_num [twoFieldData]

/-- Swapping only the matrices assigns rows `[4, 4]` to field `3`. Pairing the matrices with a
reversed `rList` would accept the swap. -/
private theorem not_wellFormed_swapped_matrices :
    ¬ ({ twoFieldData with A := twoFieldData.A.reverse }).WellFormed twoFieldParams := by
  intro h
  have matrices := h.2.2.1
  rw [rList_twoFieldParams] at matrices
  norm_num [twoFieldData, twoFieldParams, wfπ, List.forall₂_cons, List.mem_replicate] at matrices

/-- Swapping only the vectors assigns entries `4` to field `3`. Pairing the vectors with a
reversed `rList` would accept the swap. -/
private theorem not_wellFormed_swapped_vectors :
    ¬ ({ twoFieldData with y := twoFieldData.y.reverse }).WellFormed twoFieldParams := by
  intro h
  have vectors := h.2.2.2.1
  rw [rList_twoFieldParams] at vectors
  norm_num [twoFieldData, twoFieldParams, wfπ, List.forall₂_cons, List.mem_replicate] at vectors

/-! ### `TimedOn` with overlapping indices (gate 1b external audit, group 3, finding 3) -/

/-- One fair bit, on the encoded inputs of `Bool`, with two indices whose input sets are the same:
the bounds `1` and `1` hold (one step, `ComputesInTimeOn.uniform_bool`). -/
theorem timedOn_coin : TimedOn encBool encBool (fun _ : Bool => ProbComp.uniform Bool)
    (fun _ : Bool => Set.univ) (fun _ _ => 1) :=
  ⟨fun _ => 1, ComputesInTimeOn.uniform_bool _, fun _ _ _ => le_rfl⟩

/-- **Negative control: every index's bound must dominate the one schedule.** With the bounds `1`
(index `true`) and `0` (index `false`) on the same inputs, `TimedOn` fails: the schedule `T` would
satisfy `T a ≤ 0`, but a supported output bit is one cell written, so `1 ≤ T a`
(`ComputesInTimeOn.length_le`). -/
theorem not_timedOn_coin_zero : ¬ TimedOn encBool encBool (fun _ : Bool => ProbComp.uniform Bool)
    (fun _ : Bool => Set.univ) (fun i _ => if i then 1 else 0) := by
  rintro ⟨T, hT, hb⟩
  have h0 : T true ≤ 0 := hb false true trivial
  obtain ⟨b, hb⟩ := (ProbComp.eval (ProbComp.uniform Bool)).support_nonempty
  have hlen := hT.length_le true hb
  have : (encBool b).length = 1 := by cases b <;> rfl
  omega

/-- Mutant: the bound of **some** index only (an existential in place of `∀ i`). -/
def TimedOnSome {ι α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (program : α → ProbComp β) (S : ι → Set α) (bound : ι → α → ℕ) : Prop :=
  ∃ T : α → ℕ, ComputesInTimeOn encIn encOut T program ∧ ∃ i, ∀ a ∈ S i, T a ≤ bound i a

/-- The mutant accepts the bounds `1` and `0` that `TimedOn` rejects (`not_timedOn_coin_zero`). -/
theorem timedOnSome_coin_zero : TimedOnSome encBool encBool (fun _ : Bool => ProbComp.uniform Bool)
    (fun _ : Bool => Set.univ) (fun i _ => if i then 1 else 0) :=
  ⟨fun _ => 1, ComputesInTimeOn.uniform_bool _, true, fun _ _ => le_rfl⟩

/-! ### `Γ ≥ 1` (`lem:one-lane`, gate 1b pre-pass, group 3, note 8; round 2, note N3) -/

/-- The depth bound is monotone above the setup minimum. -/
theorem paramΓ_ge (t : ℕ) (ht : 64 ≤ t) : 19774 ≤ paramΓ t := by
  have h13 : 13 ≤ Nat.clog 2 (64 * (t + 1)) :=
    calc 13 = Nat.clog 2 (64 * 65) := by decide
      _ ≤ Nat.clog 2 (64 * (t + 1)) := Nat.clog_mono_right 2 (by omega)
  unfold paramΓ
  have h := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h13 3)
  omega

theorem one_le_paramΓ (t : ℕ) : 1 ≤ paramΓ t := by
  unfold paramΓ
  omega

/-- Hence `Γ ≥ 1` in the parameters of every setup at every `λ`. -/
theorem one_le_gamma (S : LevelledSetup) (lam : ℕ) : 1 ≤ (S.prm lam).Gamma :=
  one_le_paramΓ _

theorem paramTable_weight (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).w = (S.prm lam).Rlist.map (S.prm lam).w := by
  simp only [LevelledSetup.paramTable]

theorem paramTable_degree (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).g = (S.prm lam).Rlist.map (S.tp lam).g := by
  simp only [LevelledSetup.paramTable]

theorem paramTable_dictionary (S : LevelledSetup) (lam : ℕ) :
    (S.paramTable lam).J = (dictionary (S.tp lam)).card := by
  simp only [LevelledSetup.paramTable, numMonomials]

theorem paramTable_extra_values (S : LevelledSetup) :
    (S.paramTable 0).Nstar = 1 ∧ (S.paramTable 0).a = 7 ∧ (S.paramTable 0).Lambda = 17 := by
  have ht : (S.prm 0).t = 1 := by
    change ⌈((logLam 0 : ℕ) : ℝ) ^ (S.theta : ℝ)⌉₊ = 1
    rw [show logLam 0 = 1 by decide]
    norm_num
  simp only [LevelledSetup.paramTable, ht]
  decide

private def capTable : ParamTable where
  testsPass := false
  t := 0
  Nstar := 16
  Kstar := 0
  y := 0
  Plist := []
  K := 0
  Q := 0
  T := 0
  y' := 0
  Rlist := []
  nstar := 0
  n := []
  d := []
  tauLog := []
  w := [9, 3]
  V := 0
  a := 13
  Lambda := 65
  Gamma := 0
  H := 0
  B0 := 0
  Xi := 0
  W := []
  g := [4, 1]
  J := 0
  nu := 0

/-- The auxiliary parameters and both cap lists occupy their own framed binary fields. -/
private theorem paramTable_cap_encoding :
    encParamTable capTable = delimit [false] ++ delimit [] ++ delimit (encNat 16) ++
      (List.replicate 12 (delimit [])).flatten ++ delimit (encList encNat [9, 3]) ++
      delimit [] ++ delimit (encNat 13) ++ delimit (encNat 65) ++ (List.replicate 5 (delimit [])).flatten ++
      delimit (encList encNat [4, 1]) ++ delimit [] := by
  decide

/-- A read over the three-element field yields three coefficient lists. -/
theorem read_computation_three (S : LevelledSetup) (d : TransitionData) :
    (S.readComputation (0, d, 3, [1], [])).length = 3 := by
  simp [LevelledSetup.readComputation]

/-- A NAND keeps its two supplied tapes distinct in both returned components. -/
theorem slot_coefficients_and_output (S : LevelledSetup) (d : TransitionData) :
    S.slotComputationWithCoefficients (0, d, .nand 2 2, [2], [0]) =
      ((monomialSets (S.tp 0)).map
        (slotCoeff (d.toPublic (S.tp 0)) (.nand 2 2)
          ![decCoinsOf (S.tp 0) [2], decCoinsOf (S.tp 0) [0]]),
        S.slotComputation (0, d, .nand 2 2, [2], [0])) := by
  unfold LevelledSetup.slotComputationWithCoefficients LevelledSetup.slotComputation
  with_reducible rfl

theorem slot_output_encoding :
    encSlotOutput ([-(1 / 2), 3 / 5], 7) =
      encProd (encList encRat) encNat ([-(1 / 2), 3 / 5], 7) ∧
    encSlotOutput ([-(1 / 2), 3 / 5], 7) ≠
      encProd encNat (encList encRat) (7, [-(1 / 2), 3 / 5]) := by decide +kernel

end LevelledHE.Sanity.LevelledMachines

end
