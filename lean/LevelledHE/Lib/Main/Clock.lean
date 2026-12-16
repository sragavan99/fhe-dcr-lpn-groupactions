module

public import LevelledHE.Lib.Main.Wrapper
public import LevelledHE.Lib.Correct.Branches
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import LevelledHE.Sanity.Levelled
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Strict polynomial clocks that reach the raw scheme's laws on supported inputs. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Probability Cslib.Circuits Turing.MultiTapeTM

/-- A machine with a supported time bound that is polynomial in its input length can be stopped
at that bound on all inputs without changing its supported output laws. -/
theorem timedOn_clock {ι α : Type} {input : α ↪ List Bool} {program : α → ProbComp (List Bool)}
    {supported : ι → Set α} {bound : ι → α → ℕ} {g : ℕ → ℕ}
    (h : TimedOn input encBits program supported bound) (hg : PolynomiallyBounded g)
    (hbound : ∀ i a, a ∈ supported i → bound i a ≤ g (input a).length) :
    ∃ clock : α → ProbComp (List Bool), IsPPTOn input encBits clock ∧
      ∀ i a, a ∈ supported i → ProbComp.eval (clock a) = ProbComp.eval (program a) := by
  obtain ⟨c, d, hg⟩ := polynomiallyBounded_iff_le.mp hg
  obtain ⟨T, ⟨k, State, hfinite, machine, hmachine⟩, hT⟩ := h
  let clock a := machine.runClosed (c * ((input a).length + 1) ^ d) (input a)
  refine ⟨clock, ⟨k, State, hfinite, machine, c, d, ?_⟩, ?_⟩
  · intro a
    simp only [clock, encBits, Function.Embedding.coe_refl, PMF.map_id]
  · intro i a ha
    obtain ⟨hout, hhalt⟩ := hmachine a
    have hle := (hT i a ha).trans ((hbound i a ha).trans (hg (input a).length))
    have hr := machine.eval_runClosed_eq_of_halted (input a) hle hhalt
    simpa only [clock, encBits, Function.Embedding.coe_refl, PMF.map_id] using hr.trans hout.symm

/-- The deterministic analogue of `timedOn_clock`, using a fixed tape of clock bits. -/
theorem detTimedOn_clock {ι α : Type} {input : α ↪ List Bool} {f : α → Bool}
    {supported : ι → Set α} {bound : ι → α → ℕ} {g : ℕ → ℕ}
    (h : DetTimedOn input encBool f supported bound) (hg : PolynomiallyBounded g)
    (hbound : ∀ i a, a ∈ supported i → bound i a ≤ g (input a).length) :
    ∃ clock : α → Bool, ComputableInPolyTime clock input encBool ∧
      ∀ i a, a ∈ supported i → clock a = f a := by
  obtain ⟨c, d, hg⟩ := polynomiallyBounded_iff_le.mp hg
  obtain ⟨T, s, ⟨k, State, hfinite, machine, hmachine⟩, hT⟩ := h
  let _ : Finite State := hfinite
  let fuel a := c * ((input a).length + 1) ^ d
  let out a := (Turing.MultiTapePTM.ofDeterministic machine).runClosedCoins
      (List.replicate (fuel a) true) (input a)
  refine ⟨fun a => out a == [true], ?_, ?_⟩
  · have hl := ComputableInPolyTime.encoding_length input
    have hfuel : ComputableInPolyTime fuel input encUnary := by
      dsimp only [fuel]
      exact .unary_mul' (.const c) ((ComputableInPolyTime.unary_pow d).comp (.unary_add' hl (.const 1)))
    have hcoins : ComputableInPolyTime (fun a => List.replicate (fuel a) true) input encBits :=
      hfuel.of_enc_eq (fun _ => rfl)
    have hw : ComputableInPolyTime (fun a => input a) input encBits := .of_eq (fun _ => rfl)
    exact .beq ((Turing.MultiTapePTM.computableInPolyTime_runClosedCoins
      (Turing.MultiTapePTM.ofDeterministic machine)).comp (hcoins.prod hw)) (.const [true])
  · intro i a ha
    change (out a == [true]) = f a
    dsimp only [out]
    rw [Turing.MultiTapePTM.runClosedCoins_ofDeterministic, List.length_replicate]
    have hle := (hT i a ha).trans ((hbound i a ha).trans (hg (input a).length))
    rw [((hmachine a).runFrom_of_le hle).2]
    cases f a <;> rfl

/-- An upper bound for a natural polynomial evaluated at any value no larger than `x`. -/
theorem eval_le_poly_envelope (p : Polynomial ℕ) {v x : ℕ} (hv : v ≤ x) :
    p.eval v ≤ (p.sum fun _ c => c) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (hv.trans (Nat.le_succ x)) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) (Polynomial.le_natDegree_of_mem_supp i hi))

/-- The setup's encryption machine has a strict polynomial clock on every typed input. -/
theorem clock_encrypt (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    ∃ clock : (ℕ × PublicKey × Bool) → ProbComp (List Bool),
      IsPPTOn encEncInput encBits clock ∧
        ∀ L n pk b, (n, pk, b) ∈ S.EncSupported L →
          ProbComp.eval (clock (n, pk, b)) = ProbComp.eval (S.enc n pk b).run := by
  rcases hp with ⟨_, _, _, he, _, _⟩
  obtain ⟨clock, ht, hspec⟩ := timedOn_clock he
    (g := fun x => (p.sum fun _ c => c) * (x + 1) ^ p.natDegree) (by fun_prop) (by
      intro _ a _
      apply eval_le_poly_envelope
      rw [length_encProd, encUnary_apply, List.length_replicate]
      omega)
  exact ⟨clock, ht, fun L n pk b => hspec L (n, pk, b)⟩

/-- The setup's deterministic decryption machine has a strict polynomial clock on every typed
input. -/
theorem clock_decrypt (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    ∃ clock : (ℕ × SecretKey × List Bool) → Bool, ComputableInPolyTime clock encDecInput encBool ∧
      ∀ L n sk c, (n, sk, c) ∈ S.DecSupported L → clock (n, sk, c) = S.dec n sk c := by
  rcases hp with ⟨_, _, _, _, hd, _⟩
  obtain ⟨clock, ht, hspec⟩ := detTimedOn_clock hd
    (g := fun x => (p.sum fun _ c => c) * (x + 1) ^ p.natDegree) (by fun_prop) (by
      intro _ a _
      apply eval_le_poly_envelope
      rw [length_encProd, encUnary_apply, List.length_replicate]
      omega)
  exact ⟨clock, ht, fun L n sk c => hspec L (n, sk, c)⟩

private theorem boundary_length_le_encoding (ek : EvalKey) :
    ek.boundary.length ≤ (encEvaluationKey (.key ek)).length := by
  have h := length_le_length_encList encNat ek.boundary
  change ek.boundary.length ≤ (false :: true :: encEvalKey ek).length
  rw [encEvalKey_apply]
  unfold encEvalKeyFields
  simp only [length_encProd, List.length_cons]
  omega

private theorem genuine_eval_bound (S : LevelledSetup) (L n : ℕ) (evk : EvaluationKey)
    (C : Σ m, Circuit nandSignature m 1) (cs : List (List Bool))
    (h : (n, evk, C, cs) ∈ S.EvalSupported L ∧ ∃ ek, evk = .key ek) :
    (L + 1) ^ 2 * (C.1 + C.2.size + 1) * (n + 1) ≤
      let x := (encEvalInput (n, evk, C, cs)).length
      (x + 1) ^ 2 * (2 * x + 1) * (x + 1) := by
  classical
  obtain ⟨⟨keys, hkeys, he, _, _, _⟩, ek, rfl⟩ := h
  have htests : S.Tests n := by
    by_contra hn
    simp only [LevelledSetup.keyGen, ite_eq_right hn, DrawComp.run, cappedRun,
      OracleComp.interpret_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst keys
    cases he
  obtain hd | ⟨ek', he', p, q, hs, _, _⟩ :=
    LevelledHE.Lib.Correct.keyGen_shape_of_tests S n L htests keys hkeys
  · subst keys
    cases he
  have hL := (Sanity.Levelled.keyGen_run_boundary_factors S n L htests keys hkeys ek p q he hs).1
  let x := (encEvalInput (n, .key ek, C, cs)).length
  have hlen : x = 2 * n + 1 + (2 * (encEvaluationKey (.key ek)).length + 1 +
      (2 * (encNandCircuit C).length + 1 + (encList encBits cs).length)) := by
    simp only [x, length_encProd, encUnary_apply, List.length_replicate]
  have hekb := boundary_length_le_encoding ek
  have hC := Circuit.le_length_encCircuit encNandOp C
  have hCs := Circuit.size_le_length_encCircuit encNandOp C
  change (L + 1) ^ 2 * (C.1 + C.2.size + 1) * (n + 1) ≤
    (x + 1) ^ 2 * (2 * x + 1) * (x + 1)
  have hxL : L + 1 ≤ x + 1 := by omega
  have hxC : C.1 + C.2.size + 1 ≤ 2 * x + 1 := by
    change C.1 ≤ (encNandCircuit C).length at hC
    change C.2.size ≤ (encNandCircuit C).length at hCs
    omega
  have hxn : n + 1 ≤ x + 1 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hxL 2) hxC) hxn

/-- The raw evaluator is used only with genuine evaluation keys. Their boundary lists give a
length bound on the depth budget, and the circuit encoding pays for both arity and gates. -/
theorem clock_evaluate (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    ∃ clock : (ℕ × EvaluationKey × (Σ m, Circuit nandSignature m 1) × List (List Bool)) →
        ProbComp (List Bool), IsPPTOn encEvalInput encBits clock ∧
      ∀ L n ek C cs, (n, .key ek, C, cs) ∈ S.EvalSupported L →
        ProbComp.eval (clock (n, .key ek, C, cs)) = ProbComp.eval (S.eval n (.key ek) C cs).run := by
  rcases hp with ⟨_, _, _, _, _, he, _⟩
  let supported (L : ℕ) := {a | a ∈ S.EvalSupported L ∧ ∃ ek, a.2.1 = .key ek}
  obtain ⟨T, hT, hb⟩ := he
  have he' : TimedOn encEvalInput encBits (fun a => (S.eval a.1 a.2.1 a.2.2.1 a.2.2.2).run)
      supported (fun L a => p.eval ((L + 1) ^ 2 * (a.2.2.1.1 + a.2.2.1.2.size + 1) * (a.1 + 1))) :=
    ⟨T, hT, fun L a ha => hb L a ha.1⟩
  obtain ⟨clock, ht, hspec⟩ := timedOn_clock he'
    (g := fun x => (p.sum fun _ c => c) * (((x + 1) ^ 2 * (2 * x + 1) * (x + 1)) + 1) ^ p.natDegree)
    (by fun_prop) (fun L a ha => eval_le_poly_envelope p
      (genuine_eval_bound S L a.1 a.2.1 a.2.2.1 a.2.2.2 ha))
  exact ⟨clock, ht, fun L n ek C cs ha => hspec L (n, .key ek, C, cs) ⟨ha, ek, rfl⟩⟩

/-- Choose the three raw clocks from the supported certificates of `lem:efficiency`. -/
theorem raw_clocks (S : LevelledSetup) (p : Polynomial ℕ) (hp : S.EfficiencyBounds p) :
    ∃ clocks : RawClocks, clocks.Preserves S ∧ clocks.Efficient := by
  obtain ⟨enc, henc, henc'⟩ := clock_encrypt S p hp
  obtain ⟨eval, heval, heval'⟩ := clock_evaluate S p hp
  obtain ⟨dec, hdec, hdec'⟩ := clock_decrypt S p hp
  exact ⟨⟨fun n pk b => enc (n, pk, b), fun n evk C cs => eval (n, evk, C, cs),
    fun n sk c => dec (n, sk, c)⟩, ⟨henc', heval', hdec'⟩, ⟨henc, heval, hdec⟩⟩

end LevelledHE.Lib.Main

end
