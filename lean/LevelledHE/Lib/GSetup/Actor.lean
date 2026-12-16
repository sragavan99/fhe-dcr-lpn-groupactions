module

public import LevelledHE.Defs.G.Action
public import LevelledHE.Lib.Efficiency.SamplerMachine
public import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib Cslib.Probability Turing.MultiTapeTM

/-- The group draw is one strict polynomial-time machine on the unary bit length and
binary order. -/
theorem drawActor_isPPTOn :
    IsPPTOn (encProd encUnary encNat) encNat (fun p : ℕ × ℕ => drawActor p.1 p.2) := by
  classical
  let s (p : ℕ × ℕ) := cappedActorSampler p.1 p.2
  let input := encProd encUnary encNat
  have hattempt : IsPPTOn input encNat (fun p => (s p).attempt) :=
    Lib.Efficiency.isPPTOn_fairNumber (ComputableInPolyTime.fst encUnary encNat)
  have hgood :
      ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < p.1.2))
        (encProd input encNat) encBool := by polytime [input]
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ 2) input encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp (.fst encUnary encNat)
  have h : IsPPTOn input (encSilentOption encNat) (fun p => (s p).run) :=
    Lib.Efficiency.isPPTOn_cappedSampler s hattempt
    (hgood.of_enc_eq fun p => congrArg encBool <|
      congrArg (@decide (p.2 < p.1.2)) (Subsingleton.elim _ _)) hcap
  have hfallback : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
      (encSilentOption encNat) encNat := by polytime
  exact h.map hfallback

/-- The capped group draw has a total deterministic polynomial-time replay, with a uniform
tape budget bounded by a polynomial of b when the order is below `2^b`. -/
theorem drawActor_replay :
    ∃ (P : Polynomial ℕ) (evaluate : (ℕ × ℕ) × List Bool → ℕ),
      ComputableInPolyTime evaluate (encProd (encProd encUnary encNat) encBits) encNat ∧
      (∀ b order seed, evaluate ((b, order), seed) ∈ (ProbComp.eval (drawActor b order)).support) ∧
      ∀ b order, order < 2 ^ b → ∀ fuel, P.eval b ≤ fuel →
        ProbComp.eval (drawActor b order) =
          (BitString.uniformList fuel).map fun seed => evaluate ((b, order), seed) := by
  obtain ⟨c, d, replay, heval, hsupport, hlaw⟩ := drawActor_isPPTOn.exists_total_seeded_evaluator
  let P : Polynomial ℕ := Polynomial.C c * (Polynomial.C 3 * Polynomial.X + Polynomial.C 2) ^ d
  refine ⟨P, fun (inp, seed) => replay inp seed, heval, fun b order seed => hsupport (b, order) seed, ?_⟩
  intro b order horder fuel hfuel
  apply hlaw (b, order) fuel
  have hlen : ((encProd encUnary encNat) (b, order)).length + 1 ≤ 3 * b + 2 := by
    have hbits : (encNat order).length ≤ b := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr horder
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)).trans ?_
  simpa only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X] using hfuel

end LevelledHE.Lib.GSetup
end
