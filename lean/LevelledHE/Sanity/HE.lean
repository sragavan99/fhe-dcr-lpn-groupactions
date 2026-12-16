module

public import LevelledHE.Defs.HE
public import CslibFrontier.Tactic.RealizePPT
public import CslibFrontier.Crypto.Negligible.Basic

/-!
# Sanity checks for `Defs/HE.lean`

Paper: `def:lhe`. Checked here:
- `atDepth L` permits exactly the circuits of depth at most `L n`, with cslib's depth (inputs `0`,
  every gate one more, constants included), on small circuits: AND (depth `1`), NOT AND (depth `2`),
  the constant `1` (depth `1`), a projection (depth `0`);
- `NegligiblyCorrect`: the scheme that sends bits in the clear satisfies it at every depth bound,
  and a scheme whose decryption always returns `0` does not;
- `IsLevelledHE` is not met by these degenerate schemes: sending bits in the clear fails security
  (`secure`), and a constant ciphertext, which is secure, fails correctness (`correct`);
- the clear scheme meets every other condition that is checked here: the fixed widths (`0` and
  `1`), compactness, the width bound on every output of `Eval`, and the efficiency of key generation,
  encryption and decryption (`evaluate_ppt` is not checked: it needs cslib-frontier's circuit-value
  evaluator, a module this project does not build); the record `IsLevelledHE` itself is assembled
  from these fields, with `evaluate_ppt` and `secure` as hypotheses (`clear_isLevelledHE_of`);
- a scheme whose `Eval` output grows with the circuit (one padding bit per input) is correct but
  fails `fixedWidth` and `evaluate_length_le` for every width function;
- a scheme that pads `Eval`'s output only on a malformed input (an empty list for a one-input
  circuit) keeps the fixed widths `0` and `1` but fails `evaluate_length_le`: the field that bounds
  every output of `Eval` is separate from `FixedWidth`, which covers fresh inputs only.
-/

@[expose] public section

namespace LevelledHE.Sanity.HE

open LevelledHE Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits Turing.MultiTapeTM

/-! ### Small circuits and their depths -/

/-- `x₀ ∧ x₁`: one gate. -/
def andC : Σ m, Circuit Boolean.signature m 1 :=
  ⟨2, ⟨Program.gate Program.empty ⟨Boolean.Op.and, fun j => Wire.input j⟩, fun _ => Wire.gate 0⟩⟩

/-- `¬(x₀ ∧ x₁)`: two gates on a path. -/
def nandC : Σ m, Circuit Boolean.signature m 1 :=
  ⟨2, ⟨Program.gate (Program.gate Program.empty ⟨Boolean.Op.and, fun j => Wire.input j⟩)
    ⟨Boolean.Op.not, fun _ => Wire.gate 0⟩, fun _ => Wire.gate 1⟩⟩

/-- The constant `1`, with no inputs: one gate. -/
def constTrueC : Σ m, Circuit Boolean.signature m 1 :=
  ⟨0, ⟨Program.gate Program.empty ⟨Boolean.Op.const true, fun j => j.elim0⟩, fun _ => Wire.gate 0⟩⟩

/-- The projection on the first of one input: no gates. -/
def idC : Σ m, Circuit Boolean.signature m 1 := ⟨1, Circuit.wiring _ fun _ => 0⟩

/-- `¬1`: a gate fed by a constant gate. -/
def notConstC : Σ m, Circuit Boolean.signature m 1 :=
  ⟨0, ⟨Program.gate (Program.gate Program.empty ⟨Boolean.Op.const true, fun j => j.elim0⟩)
    ⟨Boolean.Op.not, fun _ => Wire.gate 0⟩, fun _ => Wire.gate 1⟩⟩

/-- cslib's depth (deviation D6): inputs have depth `0` and every gate, constants included, adds `1`
to the deepest of its arguments; the circuit's depth is that of its output. Without constants this is
the paper's "largest number of gates on a path from an input to the output"; a constant gate counts
as one level (`¬1` has depth `2`). -/
theorem depths : andC.2.depth = 1 ∧ nandC.2.depth = 2 ∧ constTrueC.2.depth = 1 ∧ idC.2.depth = 0 ∧
    notConstC.2.depth = 2 := by
  decide

theorem evals : (∀ x : Fin 2 → Bool, andC.2.eval Boolean.interpretation x 0 = (x 0 && x 1)) ∧
    (∀ x : Fin 2 → Bool, nandC.2.eval Boolean.interpretation x 0 = !(x 0 && x 1)) ∧
    (∀ x, constTrueC.2.eval Boolean.interpretation x 0 = true) ∧
    (∀ x : Fin 1 → Bool, idC.2.eval Boolean.interpretation x 0 = x 0) := by
  decide

theorem constTrueC_eval (x : Fin constTrueC.1 → Bool) :
    constTrueC.2.eval Boolean.interpretation x 0 = true :=
  evals.2.2.1 x

/-! ### `atDepth` -/

/-- **`atDepth L` permits exactly the circuits of depth at most `L n`.** -/
theorem atDepth_permitted (E : LevelledScheme) (L : ℕ → ℕ) (n : ℕ)
    (C : Σ m, Circuit Boolean.signature m 1) : (E.atDepth L).permitted n C ↔ C.2.depth ≤ L n :=
  Iff.rfl

/-- Its keys come from `KeyGen(1^n, 1^{L n})`; the other algorithms do not depend on `L`. -/
theorem atDepth_algorithms (E : LevelledScheme) (L : ℕ → ℕ) (n : ℕ) :
    (E.atDepth L).keyGen n = E.keyGen n (L n) ∧ (E.atDepth L).encrypt = E.encrypt ∧
    (E.atDepth L).evaluate = E.evaluate ∧ (E.atDepth L).decrypt = E.decrypt := ⟨rfl, rfl, rfl, rfl⟩

theorem atDepth_examples (E : LevelledScheme) (n : ℕ) :
    (E.atDepth fun _ => 1).permitted n andC ∧ ¬ (E.atDepth fun _ => 0).permitted n andC ∧
    ¬ (E.atDepth fun _ => 1).permitted n nandC ∧ (E.atDepth fun _ => 2).permitted n nandC ∧
    (E.atDepth fun _ => 0).permitted n idC ∧ ¬ (E.atDepth fun _ => 0).permitted n constTrueC := by
  simp only [LevelledScheme.atDepth]; decide

/-- Mutant: `depth < L` (the paper's "depth at most `L`" read strictly): AND is no longer permitted
at `L = 1`. -/
def atDepthStrict (E : LevelledScheme) (L : ℕ → ℕ) : Homomorphic.Scheme :=
  { E.atDepth L with permitted := fun n C => C.2.depth < L n }

theorem mutant_atDepthStrict (E : LevelledScheme) (n : ℕ) :
    ¬ (atDepthStrict E fun _ => 1).permitted n andC ∧ (E.atDepth fun _ => 1).permitted n andC := by
  simp only [atDepthStrict, LevelledScheme.atDepth]; decide

/-! ### Two degenerate schemes -/

/-- Sending bits in the clear: empty keys, `Enc(b) = [b]`, `Eval` computes `C` on the first bits of
the ciphertexts, `Dec` reads the first bit. -/
def clearScheme : LevelledScheme where
  keyGen _ _ := pure ([], [])
  encrypt _ _ b := pure [b]
  evaluate _ _ C cs :=
    pure [C.2.eval Boolean.interpretation (BitString.ofList C.1 (cs.map fun c => c.headD false)) 0]
  decrypt _ _ c := c.headD false

/-- The clear scheme with a decryption that always returns `0`. -/
def falseScheme : LevelledScheme := { clearScheme with decrypt := fun _ _ _ => false }

/-- The clear scheme with a constant (empty) ciphertext. -/
def constScheme : LevelledScheme :=
  { clearScheme with encrypt := fun _ _ _ => pure [], evaluate := fun _ _ _ _ => pure [] }

theorem encryptBits_clear (L : ℕ → ℕ) (n : ℕ) (pk bits : List Bool) :
    (clearScheme.atDepth L).encryptBits n pk bits = pure (bits.map fun b => [b]) := by
  simp only [Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, clearScheme]
  exact List.mapM_pure

/-- **The clear scheme makes no error.** -/
theorem correctnessError_clear (L : ℕ → ℕ) (n : ℕ) (C : Σ m, Circuit Boolean.signature m 1)
    (bits : List Bool) :
    (correctnessError (clearScheme.atDepth L) n C bits).succProbability = 0 := by
  simp only [correctnessError, encryptBits_clear]
  simp [LevelledScheme.atDepth, clearScheme, List.map_map, Function.comp_def,
    Experiment.succProbability, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply]

/-- **The clear scheme is negligibly correct at every depth family.** -/
theorem negligiblyCorrect_clear (L : ℕ → ℕ) : NegligiblyCorrect (clearScheme.atDepth L) := by
  intro C bits _ _ _
  simp only [correctnessError_clear]
  exact negligible_zero

/-- A scheme whose decryption always returns `0` errs with probability `1` on the constant `1`. -/
theorem correctnessError_false (L : ℕ → ℕ) (n : ℕ) :
    (correctnessError (falseScheme.atDepth L) n constTrueC []).succProbability = 1 := by
  simp [correctnessError, Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, falseScheme,
    clearScheme, Experiment.succProbability, ProbComp.eval_pure, Game.succProbability,
    PMF.pure_apply, constTrueC_eval]

/-- **A scheme whose decryption always returns `0` is not negligibly correct**, at every depth family
allowing depth `1` (the constant `1` has depth `1`). -/
theorem not_negligiblyCorrect_false_of (L : ℕ → ℕ) (hL : ∀ n, 1 ≤ L n) :
    ¬ NegligiblyCorrect (falseScheme.atDepth L) := by
  intro h
  have := h (fun _ => constTrueC) (fun _ => []) (PolynomiallyBounded.const 0)
    (fun n => by rw [atDepth_permitted]; exact le_trans (by decide) (hL n)) (fun _ => rfl)
  simp only [correctnessError_false] at this
  exact not_negligible_const one_ne_zero this

/-- The same at the constant depth family `1`. -/
theorem not_negligiblyCorrect_false : ¬ NegligiblyCorrect (falseScheme.atDepth fun _ => 1) := by
  intro h
  have := h (fun _ => constTrueC) (fun _ => []) (PolynomiallyBounded.const 0)
    (fun n => by rw [atDepth_permitted]; decide) (fun _ => rfl)
  simp only [correctnessError_false] at this
  exact not_negligible_const one_ne_zero this

/-- The constant scheme is not negligibly correct either (at the constant depth family `1`; the
argument is the same at every depth family allowing depth `1`). -/
theorem not_negligiblyCorrect_const : ¬ NegligiblyCorrect (constScheme.atDepth fun _ => 1) := by
  intro h
  have := h (fun _ => constTrueC) (fun _ => []) (PolynomiallyBounded.const 0)
    (fun n => by rw [atDepth_permitted]; decide) (fun _ => rfl)
  have hval : ∀ n, (correctnessError (constScheme.atDepth fun _ => 1) n constTrueC []).succProbability
      = 1 := by
    intro n
    simp [correctnessError, Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, constScheme,
      clearScheme, Experiment.succProbability, ProbComp.eval_pure, Game.succProbability,
      PMF.pure_apply, constTrueC_eval]
  simp only [hval] at this
  exact not_negligible_const one_ne_zero this

/-! ### Security -/

/-- **Sending bits in the clear is not IND-CPA**: the adversary that challenges with `(0, 1)` and
reads the first bit of the ciphertext has advantage `1`. -/
theorem not_secure_clear : ¬ Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
    (clearScheme.atDepth fun _ => 0).keyGen clearScheme.encrypt := by
  intro h
  let A : Encryption.AdvisedAdversaryOf Bool :=
    { choose := fun _ => pure ((false, true), [])
      guess := fun _ _ ct => pure (ct.headD false) }
  have hA : A.IsPPT encBool := by
    refine ⟨?_, ?_⟩
    · unfold Encryption.encChoiceOut encAdvisedInput encAdvisedInputWith
      dsimp only [A]
      realize_ppt
    · unfold Encryption.encGuessInput
      dsimp only [A]
      realize_ppt
  refine not_negligible_const one_ne_zero
    ((h (fun _ => []) (PolynomiallyBounded.const 0) A hA).congr fun n => ?_)
  simp [A, Encryption.eval_gameOn, Encryption.AdvisedAdversaryOf.withAdvice, Game.succProbability,
    LevelledScheme.atDepth, clearScheme]

/-- The constant scheme is IND-CPA (both challenge ciphertexts are `[]`). -/
theorem secure_const (L : ℕ → ℕ) : Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool
    (constScheme.atDepth L).keyGen constScheme.encrypt :=
  fun _ _ _ _ => negligible_zero.congr fun n => by
    simp [Encryption.gameOn, Game.advantage, constScheme]

/-- **Neither degenerate scheme is a levelled scheme**: the clear scheme fails `secure`, the constant
scheme fails `correct`. -/
theorem not_isLevelledHE_degenerate (sw cw : ℕ → ℕ) :
    ¬ clearScheme.IsLevelledHE sw cw ∧ ¬ constScheme.IsLevelledHE sw cw :=
  ⟨fun h => not_secure_clear (h.secure _ (PolynomiallyBounded.const 0)),
   fun h => not_negligiblyCorrect_const (h.correct _ (PolynomiallyBounded.const 1))⟩

/-! ### The clear scheme meets the width and efficiency conditions -/

/-- The clear scheme's only keys are `([], [])`. -/
theorem keys_clear (n L : ℕ) (keys : List Bool × List Bool)
    (h : keys ∈ (ProbComp.eval (clearScheme.keyGen n L)).support) : keys = ([], []) := by
  simpa [clearScheme] using h

/-- **The clear scheme has fixed widths** `0` (secret key) and `1` (ciphertexts, fresh and
evaluated), at every depth family. Checks that `fixedWidth` is satisfiable by a scheme whose `Eval`
outputs one bit; it would catch a `FixedWidth` or `atDepth` that no such scheme meets, for instance
one asking the evaluated width to differ from the fresh one or to depend on the depth bound. -/
theorem fixedWidth_clear (L : ℕ → ℕ) :
    (clearScheme.atDepth L).FixedWidth (fun _ => 0) (fun _ => 1) where
  secret_length n keys hk := by
    simp [LevelledScheme.atDepth, clearScheme] at hk; subst hk; rfl
  encrypt_length n keys hk b c hc := by
    simp [LevelledScheme.atDepth, clearScheme] at hc; subst hc; rfl
  evaluate_length n keys hk C _ bits inputs _ _ c hc := by
    simp [LevelledScheme.atDepth, clearScheme] at hc; subst hc; rfl

/-- **Every output of the clear scheme's `Eval` has at most `1` bit**, on any list of words given as
ciphertexts: the field `evaluate_length_le` holds with width `1`. It would catch a field that no
compact scheme can meet, for instance one with `<` in place of `≤`; `not_evaluate_length_le_grow`
below is its negative control. -/
theorem evaluate_length_le_clear : ∀ n L keys,
    keys ∈ (ProbComp.eval (clearScheme.keyGen n L)).support →
    ∀ (C : Σ m, Circuit Boolean.signature m 1), C.2.depth ≤ L → ∀ cs c',
      c' ∈ (ProbComp.eval (clearScheme.evaluate n keys.1 C cs)).support →
        c'.length ≤ (fun _ : ℕ => 1) n := by
  intro n L keys _ C _ cs c' hc
  simp [clearScheme] at hc; subst hc; simp

/-- `KeyGen(1^n, 1^L)` of the clear scheme (the constant `([], [])`) is strict PPT in `(n, L)`: the field
`keyGen_ppt` is satisfiable. It would catch a field stated on encodings or with types that no
machine can realise (the check would not elaborate or not be provable). -/
theorem keyGen_ppt_clear : IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
    (fun p : ℕ × ℕ => clearScheme.keyGen p.1 p.2) := by
  unfold clearScheme
  dsimp only
  realize_ppt

/-- `Enc(pk, μ) = [μ]` is strict PPT in `(1^n, pk, μ)`: the field `encrypt_ppt` is satisfiable. -/
theorem encrypt_ppt_clear : IsPPTOn (encKeyedInput encBool) encBits
    (fun p : ℕ × List Bool × Bool => clearScheme.encrypt p.1 p.2.1 p.2.2) := by
  unfold clearScheme encKeyedInput
  dsimp only
  realize_ppt

/-- `Dec(sk, c) = c₀` runs in polynomial time in `(1^n, sk, c)`: the field `decrypt_polyTime` is
satisfiable. -/
theorem decrypt_polyTime_clear : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
    clearScheme.decrypt p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBool := by
  unfold clearScheme encKeyedInput
  dsimp only
  fun_prop

/-- **The clear scheme meets every condition of `IsLevelledHE` with widths `0` and `1` except
security**, and except `evaluate_ppt`, which is not checked (it needs cslib-frontier's
circuit-value evaluator, `CircuitValue.computableInPolyTime_eval`, in a module this project does
not build). This conjunction restates the fields' propositions; that they are the fields of
`IsLevelledHE` is checked by `clear_isLevelledHE_of` below, which builds the structure itself from
them. So, up to `evaluate_ppt`, the clear scheme fails `IsLevelledHE` in
`not_isLevelledHE_degenerate` only through `secure`. -/
theorem clear_meets_all_but_secure :
    (∀ L : ℕ → ℕ, PolynomiallyBounded L → NegligiblyCorrect (clearScheme.atDepth L)) ∧
    (∀ L : ℕ → ℕ, (clearScheme.atDepth L).FixedWidth (fun _ => 0) (fun _ => 1)) ∧
    PolynomiallyBounded (fun _ : ℕ => 1) ∧
    (∀ n L keys, keys ∈ (ProbComp.eval (clearScheme.keyGen n L)).support →
      ∀ (C : Σ m, Circuit Boolean.signature m 1), C.2.depth ≤ L → ∀ cs c',
        c' ∈ (ProbComp.eval (clearScheme.evaluate n keys.1 C cs)).support →
          c'.length ≤ (fun _ : ℕ => 1) n) ∧
    IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
      (fun p : ℕ × ℕ => clearScheme.keyGen p.1 p.2) ∧
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool => clearScheme.encrypt p.1 p.2.1 p.2.2) ∧
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      clearScheme.decrypt p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBool :=
  ⟨fun L _ => negligiblyCorrect_clear L, fixedWidth_clear, PolynomiallyBounded.const 1,
    evaluate_length_le_clear, keyGen_ppt_clear, encrypt_ppt_clear, decrypt_polyTime_clear⟩

/-- **The record `IsLevelledHE` for the clear scheme, from its two unchecked fields**: the structure
is built with its own constructor, every field but `evaluate_ppt` and `secure` proved above, those
two as hypotheses. A change to the type of any other field that the clear scheme does not meet
(for instance `False ∧ …` added to `keyGen_ppt`) makes this check fail to elaborate, which the
restated conjunction `clear_meets_all_but_secure` alone would not catch. -/
theorem clear_isLevelledHE_of
    (hev : IsPPTOn
      (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun p => clearScheme.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hsec : ∀ L : ℕ → ℕ, PolynomiallyBounded L →
      Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool (clearScheme.atDepth L).keyGen
        clearScheme.encrypt) :
    clearScheme.IsLevelledHE (fun _ => 0) (fun _ => 1) where
  correct L _ := negligiblyCorrect_clear L
  fixedWidth := fixedWidth_clear
  compact := PolynomiallyBounded.const 1
  evaluate_length_le := evaluate_length_le_clear
  keyGen_ppt := keyGen_ppt_clear
  encrypt_ppt := encrypt_ppt_clear
  evaluate_ppt := hev
  decrypt_polyTime := decrypt_polyTime_clear
  secure := hsec

/-! ### A correct scheme that is not compact -/

/-- Negative control for compactness: the clear scheme whose `Eval` appends one padding bit per
input of the circuit, so its output has `C.1 + 1` bits. -/
def growScheme : LevelledScheme :=
  { clearScheme with
    evaluate := fun _ _ C cs =>
      pure (C.2.eval Boolean.interpretation (BitString.ofList C.1 (cs.map fun c => c.headD false)) 0 ::
        List.replicate C.1 false) }

/-- The projection on the first of `m + 1` inputs: no gates, so depth `0`. -/
def projC (m : ℕ) : Σ m, Circuit Boolean.signature m 1 := ⟨m + 1, Circuit.wiring _ fun _ => 0⟩

/-- A projection has depth `0` (cslib's depth is at most the number of gates). -/
theorem projC_depth (m : ℕ) : (projC m).2.depth = 0 :=
  Nat.le_zero.mp (Circuit.depth_le_size _)

/-- The output of the growing scheme's `Eval`: the value of `C` followed by `C.1` padding bits. -/
theorem mem_evaluate_grow (n : ℕ) (pk : List Bool) (C : Σ m, Circuit Boolean.signature m 1)
    (cs : List (List Bool)) :
    (C.2.eval Boolean.interpretation (BitString.ofList C.1 (cs.map fun c => c.headD false)) 0 ::
      List.replicate C.1 false) ∈ (ProbComp.eval (growScheme.evaluate n pk C cs)).support := by
  simp [growScheme]

/-- The growing scheme's key generation outputs `([], [])`. -/
theorem keys_grow (n L : ℕ) :
    (([], []) : List Bool × List Bool) ∈ (ProbComp.eval (growScheme.keyGen n L)).support := by
  simp [growScheme, clearScheme]

/-- The growing scheme is still negligibly correct (it errs with probability `0`), so the two checks
below fail through the width conditions alone. -/
theorem negligiblyCorrect_grow (L : ℕ → ℕ) : NegligiblyCorrect (growScheme.atDepth L) := by
  intro C bits _ _ _
  have h : ∀ n, (correctnessError (growScheme.atDepth L) n (C n) (bits n)).succProbability = 0 := by
    intro n
    have hb (pk : List Bool) : (growScheme.atDepth L).encryptBits n pk (bits n) =
        pure ((bits n).map fun b => [b]) := by
      simp only [Homomorphic.Scheme.encryptBits, LevelledScheme.atDepth, growScheme, clearScheme]
      exact List.mapM_pure
    simp only [correctnessError, hb]
    simp [LevelledScheme.atDepth, growScheme, clearScheme, List.map_map, Function.comp_def,
      Experiment.succProbability, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply]
  simp only [h]
  exact negligible_zero

/-- **A scheme whose `Eval` output grows with the circuit has no fixed ciphertext width**, at any
depth family and for any width functions: the projections with one and with two inputs (depth `0`,
always permitted) give evaluated ciphertexts of `2` and `3` bits on fresh inputs. Would catch a
`FixedWidth` that only bounded fresh ciphertexts. -/
theorem not_fixedWidth_grow (L : ℕ → ℕ) (sw cw : ℕ → ℕ) :
    ¬ (growScheme.atDepth L).FixedWidth sw cw := by
  intro h
  have hk : (([], []) : List Bool × List Bool) ∈
      (ProbComp.eval ((growScheme.atDepth L).keyGen 0)).support := keys_grow 0 (L 0)
  have hperm (m : ℕ) : (growScheme.atDepth L).permitted 0 (projC m) := by
    rw [atDepth_permitted, projC_depth]; exact Nat.zero_le _
  have hf1 : (growScheme.atDepth L).FreshInputs 0 [] [true] [[true]] := by
    simp [Homomorphic.Scheme.FreshInputs, LevelledScheme.atDepth, growScheme, clearScheme]
  have hf2 : (growScheme.atDepth L).FreshInputs 0 [] [true, true] [[true], [true]] := by
    simp [Homomorphic.Scheme.FreshInputs, LevelledScheme.atDepth, growScheme, clearScheme]
  have h1 := h.evaluate_length 0 _ hk (projC 0) (hperm 0) [true] [[true]] rfl hf1 _
    (mem_evaluate_grow 0 [] (projC 0) [[true]])
  have h2 := h.evaluate_length 0 _ hk (projC 1) (hperm 1) [true, true] [[true], [true]] rfl hf2 _
    (mem_evaluate_grow 0 [] (projC 1) [[true], [true]])
  simp [projC] at h1 h2
  omega

/-- **... and no width bounds every output of its `Eval`**: for any width function `cw`, the
projection on `cw 0 + 1` inputs (depth `0`) has an evaluated ciphertext of `cw 0 + 2` bits. -/
theorem not_evaluate_length_le_grow (cw : ℕ → ℕ) : ¬ ∀ n L keys,
    keys ∈ (ProbComp.eval (growScheme.keyGen n L)).support →
    ∀ (C : Σ m, Circuit Boolean.signature m 1), C.2.depth ≤ L → ∀ cs c',
      c' ∈ (ProbComp.eval (growScheme.evaluate n keys.1 C cs)).support → c'.length ≤ cw n := by
  intro h
  have := h 0 0 ([], []) (keys_grow 0 0) (projC (cw 0)) (projC_depth _).le [] _
    (mem_evaluate_grow 0 [] (projC (cw 0)) [])
  simp [projC] at this

/-- Hence the growing scheme is not a levelled scheme, whatever the widths. -/
theorem not_isLevelledHE_grow (sw cw : ℕ → ℕ) : ¬ growScheme.IsLevelledHE sw cw :=
  fun h => not_evaluate_length_le_grow cw h.evaluate_length_le

/-! ### The bound on every output of `Eval` is separate from `FixedWidth` -/

/-- Negative control for `evaluate_length_le` alone (gate 1a external audit, group 1): the clear
scheme whose `Eval`, given the empty list for a circuit with one input (a malformed input: a fresh
input list has one ciphertext), outputs two bits. -/
def padScheme : LevelledScheme :=
  { clearScheme with
    evaluate := fun n pk C cs =>
      if C.1 = 1 ∧ cs = [] then pure [false, false] else clearScheme.evaluate n pk C cs }

/-- **The padding scheme keeps the fixed widths `0` and `1`**: on fresh inputs a one-input circuit
gets one ciphertext, so the padding branch is never taken. -/
theorem fixedWidth_pad (L : ℕ → ℕ) :
    (padScheme.atDepth L).FixedWidth (fun _ => 0) (fun _ => 1) where
  secret_length n keys hk := by
    simp [LevelledScheme.atDepth, padScheme, clearScheme] at hk; subst hk; rfl
  encrypt_length n keys hk b c hc := by
    simp [LevelledScheme.atDepth, padScheme, clearScheme] at hc; subst hc; rfl
  evaluate_length n keys hk C _ bits inputs hlen hfresh c hc := by
    have hlen' : inputs.length = C.1 := by rw [← hfresh.length_eq, hlen]
    have hcond : ¬ (C.1 = 1 ∧ inputs = []) := by
      rintro ⟨h1, rfl⟩; simp at hlen'; omega
    simp only [LevelledScheme.atDepth, padScheme, hcond, ↓reduceIte] at hc
    simp [clearScheme] at hc; subst hc; rfl

/-- **... but fails `evaluate_length_le` with width `1`**: on the projection with one input and the
empty list, `Eval` outputs two bits. So `evaluate_length_le` is not implied by `FixedWidth`, and
deleting it from `IsLevelledHE` would admit this scheme's width behaviour. -/
theorem not_evaluate_length_le_pad : ¬ ∀ n L keys,
    keys ∈ (ProbComp.eval (padScheme.keyGen n L)).support →
    ∀ (C : Σ m, Circuit Boolean.signature m 1), C.2.depth ≤ L → ∀ cs c',
      c' ∈ (ProbComp.eval (padScheme.evaluate n keys.1 C cs)).support →
        c'.length ≤ (fun _ : ℕ => 1) n := by
  intro h
  have := h 0 0 ([], []) (by simp [padScheme, clearScheme]) idC (by decide) [] [false, false]
    (by simp [padScheme, idC])
  simp at this

end LevelledHE.Sanity.HE

end
