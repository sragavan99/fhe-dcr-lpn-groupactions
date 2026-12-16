module

public import LevelledHE.Defs.HE

/-!
# Fully homomorphic encryption and adaptive multi-hop correctness

`def:fhe` and `def:multihop`, paper-v2 prelims.tex at f8b6d4a6. The syntax is cslib-frontier's
`Homomorphic.Scheme`, with a public key that carries the evaluation key, as in `def:lhe`. The adaptive
experiment also serves the explicit closed scheme, which uses NAND circuits with constants and
structured keys.
-/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-- `def:fhe`, paper-v2 prelims.tex at f8b6d4a6. Key generation takes just the security parameter,
so both keys, including the public evaluation key, are generated independently of circuit depth.
Every Boolean circuit is permitted. One-hop correctness uses the levelled correctness experiment
for polynomially many gates, with any number of inputs (L29).
Compactness bounds all evaluated ciphertexts, including evaluations on arbitrary input words.
The machine certificates use encoded input lengths (L14′ and L16). On keys from KeyGen and words
of polynomially bounded length, they give the polynomial bounds in `λ` and `|C|` on the
corresponding encoded inputs.
Security is nonuniform IND-CPA for bit messages with the evaluation key public. -/
structure IsFHE (E : Homomorphic.Scheme) (ciphertextWidth : ℕ → ℕ) : Prop where
  /-- All Boolean circuits are permitted, at every security parameter. -/
  permits_all : ∀ n C, E.permitted n C
  /-- One-hop correctness on fresh encryptions, for polynomially many gates and any input arity. -/
  correct : ∀ (C : ℕ → Σ m, Circuit Boolean.signature m 1) (bits : ℕ → List Bool),
    PolynomiallyBounded (fun n => (C n).2.size) →
    (∀ n, (bits n).length = (C n).1) →
    Negligible fun n => (correctnessError E n (C n) (bits n)).succProbability
  /-- The bound on the length of each evaluated ciphertext is polynomial in `n`. -/
  compact : PolynomiallyBounded ciphertextWidth
  /-- All evaluation outputs, including outputs on words supplied by earlier requests, fit in
  the same width bound at `n`. -/
  evaluate_length_le : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ C cs c, c ∈ (ProbComp.eval (E.evaluate n keys.1 C cs)).support →
      c.length ≤ ciphertextWidth n
  /-- `KeyGen(1^n)` is strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) E.keyGen
  /-- Encryption is strict PPT in its encoded input. -/
  encrypt_ppt : IsPPTOn (encKeyedInput encBool) encBits (fun p => E.encrypt p.1 p.2.1 p.2.2)
  /-- Evaluation is strict PPT in its encoded input. -/
  evaluate_ppt : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- Decryption is deterministic and runs in polynomial time in its encoded input. -/
  decrypt_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
    E.decrypt p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBool
  /-- The public key, carrying the evaluation key, is given to the advised IND-CPA adversary. -/
  secure : Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool E.keyGen E.encrypt

/-- A non-stop request of `def:multihop` after `produced` ciphertexts. The operand indices are
occurrences in the transcript. Two distinct occurrences may contain the same word, and selection
may repeat an occurrence. -/
inductive MultiHopRequest (C : ℕ → Type) (produced : ℕ) where
  | encrypt (bit : Bool)
  | evaluate {arity : ℕ} (circuit : C arity) (operands : Fin arity → Fin produced)

/-- A strategy sees the security parameter, all keys (including the secret key), and the ordered
transcript of ciphertexts. `none` means stop. There is no running-time restriction. -/
abbrev MultiHopStrategy (C : ℕ → Type) (Keys : Type) :=
  (n : ℕ) → Keys → (history : List (List Bool)) → Option (MultiHopRequest C history.length)

/-- The challenger's trace, including values used to score the outputs. The strategy sees only the
ciphertext words and the keys. -/
structure MultiHopTrace where
  /-- Produced ciphertexts and their respective values, in chronological order. -/
  outputs : List (List Bool × Bool)
  /-- Number of evaluation requests executed. -/
  evaluations : ℕ
  /-- The strategy stopped on or before this prefix ended. -/
  stopped : Bool

/-- Run the first `fuel` requests, or stop earlier if the strategy stops. The key generation call
and each request are run with fresh randomness. The prefix length is an observation bound and is
independent of the number of evaluations. -/
def runMultiHop {C : ℕ → Type} {Keys : Type}
    (circuitValue : {m : ℕ} → C m → (Fin m → Bool) → Bool)
    (keyGen : ProbComp Keys) (encrypt : Keys → Bool → ProbComp (List Bool))
    (evaluate : Keys → (Σ m, C m) → List (List Bool) → ProbComp (List Bool))
    (n : ℕ) (strategy : MultiHopStrategy C Keys) (fuel : ℕ) :
    ProbComp (Keys × MultiHopTrace) := do
  let keys ← keyGen
  let trace ← go keys fuel ⟨[], 0, false⟩
  pure (keys, trace)
where
  go (keys : Keys) : ℕ → MultiHopTrace → ProbComp MultiHopTrace
    | 0, trace =>
      pure { trace with stopped := (strategy n keys (trace.outputs.map Prod.fst)).isNone }
    | fuel + 1, trace =>
      let history := trace.outputs.map Prod.fst
      match strategy n keys history with
      | none => pure { trace with stopped := true }
      | some (.encrypt bit) => do
        let c ← encrypt keys bit
        go keys fuel { trace with outputs := trace.outputs ++ [(c, bit)] }
      | some (.evaluate (arity := arity) circuit operands) => do
        let operand (i : Fin arity) := trace.outputs[(operands i).val]'(by
          simpa [history] using (operands i).isLt)
        let c ← evaluate keys ⟨arity, circuit⟩ (List.ofFn fun i => (operand i).1)
        let bit := circuitValue circuit fun i => (operand i).2
        go keys fuel
          { trace with
            outputs := trace.outputs ++ [(c, bit)]
            evaluations := trace.evaluations + 1 }

namespace MultiHopTrace

/-- Finite termination with probability one at a security parameter. The event that it has stopped is
the increasing union of the events that it has stopped by each finite prefix. -/
def Stops {Keys : Type} (run : ℕ → ProbComp (Keys × MultiHopTrace)) : Prop :=
  (⨆ fuel, (show Experiment from do pure (← run fuel).2.stopped).succProbability) = 1

/-- All supported prefixes at this security parameter have at most `q` evaluations. Encryption
requests do not count toward the budget. -/
def BoundedEvaluations {Keys : Type} (run : ℕ → ProbComp (Keys × MultiHopTrace)) (q : ℕ) :
    Prop :=
  ∀ fuel result, result ∈ (ProbComp.eval (run fuel)).support → result.2.evaluations ≤ q

/-- Probability that some produced ciphertext decrypts to the wrong value. For deterministic
decryption this is the increasing union over finite prefixes; when the strategy stops, it is the
event of a wrong decryption among the complete transcript. -/
noncomputable def errorProbability {Keys : Type} (run : ℕ → ProbComp (Keys × MultiHopTrace))
    (decrypt : Keys → List Bool → Bool) : ℝ≥0 :=
  ⨆ fuel, (show Experiment from do
    let (keys, trace) ← run fuel
    pure (trace.outputs.any fun (c, bit) => decrypt keys c != bit)).succProbability

end MultiHopTrace

/-- Instantiate the adaptive experiment for cslib-frontier's fully homomorphic syntax. -/
def fheMultiHopRun (E : Homomorphic.Scheme) (n : ℕ)
    (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1)
      (List Bool × List Bool)) (fuel : ℕ) : ProbComp ((List Bool × List Bool) × MultiHopTrace) :=
  runMultiHop (fun c bits => c.eval Boolean.interpretation bits 0) (E.keyGen n)
    (fun keys => E.encrypt n keys.1) (fun keys => E.evaluate n keys.1) n strategy fuel

/-- `def:multihop`, paper-v2 prelims.tex at f8b6d4a6. For every adaptive strategy which stops after
finitely many requests with probability one (L28) and has a polynomial bound on its number of
evaluations, the probability of any wrong decryption is negligible. -/
def MultiHopCorrect (E : Homomorphic.Scheme) : Prop :=
  ∀ (strategy : MultiHopStrategy (fun m => Circuit Boolean.signature m 1)
      (List Bool × List Bool)) (q : ℕ → ℕ), PolynomiallyBounded q →
    (∀ n, MultiHopTrace.Stops (fheMultiHopRun E n strategy)) →
    (∀ n, MultiHopTrace.BoundedEvaluations (fheMultiHopRun E n strategy) (q n)) →
    Negligible fun n => MultiHopTrace.errorProbability (fheMultiHopRun E n strategy)
      (fun keys => E.decrypt n keys.2)

end LevelledHE

end
