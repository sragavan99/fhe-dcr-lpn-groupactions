module

public import LevelledHE.Defs.SE.ClosedTiming

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `lem:se-closed-efficiency`, short-exponent write-up s11_closed.tex at a7d4e8d8.
Reading unary λ to obtain `v` has its own linear clock. The parameter table takes unary `v`
and excludes the dictionary enumeration and the circuit-dependent lane count. The overall
polynomial is chosen for each sampler clock before the sampler itself.
Under D5 the circuit-size clock applies to the inspected prefixes on arity-many operands.
The framed tape encoding also has a whole-input clock. -/
def lem_se_closed_efficiency : Prop :=
  (∃ c : ℕ, DetTimedOn encUnary encUnary logLam (fun _ : Unit => Set.univ)
    (fun _ lam => c * (lam + 1))) ∧
  ∀ samplerClock : Polynomial ℕ, ∃ p : Polynomial ℕ,
    ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      let generated := fun lam => (ProbComp.eval (SE.closedKeyGen P lam)).support
      let evaluate := fun a : SE.ClosedEvalInput => (SE.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run
      SE.ParamTableTimed p ∧
      TimedOn encUnary SE.encClosedKeys (SE.closedKeyGen P)
        (fun _ : Unit => Set.univ) (fun _ lam => p.eval lam) ∧
      (∀ lam evk, SE.ClosedEvalKeySupported P lam evk → evk.length ≤ p.eval lam) ∧
      TimedOn (encKeyedInput encBool) encBits (fun a => (SE.freshEnc a.1 a.2.1 a.2.2).run)
        (fun _ : Unit => {a | (∃ keys ∈ generated a.1, keys.pk = a.2.1) ∨
          (SE.SetupTests a.1 ∧ (SE.readPublicKey (SE.params a.1).toTransitionParams a.2.1).isSome)})
        (fun _ a => p.eval a.1) ∧
      DetTimedOn (encKeyedInput encBits) encBool (fun a => SE.closedDec a.1 a.2.1 a.2.2)
        (fun _ : Unit => {a | (∃ keys ∈ generated a.1, keys.sk = a.2.1) ∨
          (SE.SetupTests a.1 ∧ (SE.readSecretKey (SE.params a.1).toTransitionParams a.2.1).isSome)})
        (fun _ a => p.eval a.1) ∧
      TimedOn SE.encClosedEvalInput encBits evaluate
        (fun _ : Unit => Set.univ) (fun _ a => p.eval (SE.encClosedEvalInput a).length) ∧
      TimedOn SE.encClosedEvalInput encBits evaluate
        (fun _ : Unit => {a | SE.ClosedEvalKeySupported P a.1 a.2.1 ∧
          a.2.2.2.length ≤ a.2.2.1.1 ∧ ∀ c ∈ a.2.2.2, c.length ≤ SE.closedEvalPrefix a.1})
        (fun _ a => p.eval (a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1)) ∧
      ∀ lam evk C cs,
        (SE.closedEval lam evk C cs).run.eval =
          (SE.closedEval lam evk C (cs.map fun c => c.take (SE.closedEvalPrefix lam))).run.eval

end LevelledHE.Statements

end
