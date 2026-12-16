module

public import LevelledHE.Defs.Amend.ClosedTiming
public import LevelledHE.Defs.Template

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE Cslib Cslib.Probability Turing.MultiTapeTM

open Classical in
/-- `lem:closed-efficiency`, paper-v2 p1_cycle.tex at f625dadd. From unary `v`, the parameter
table supplies the parameter tests and all parameters except `ν_(L_σ)` and the dictionary.
It includes `J`. One polynomial bounds this computation, the time of KeyGen, Enc and Dec,
the evaluation-key size, and Eval's time. KeyGen receives only `λ`.

Under D5, L14′ and L16 the clocks declared in L52 use tape-machine certificates.
Dec's time bound applies to every ciphertext word with a generated secret key. Eval's bound
in `λ` and the sum of gates and input wires applies to a list of the prescribed arity, after
truncating inputs to `4tν+1` bits at passing parameters and one bit at failing parameters.
The extra bit distinguishes an overlong word. There is also an encoded-input polynomial on
untruncated lists. The Eval program has the same law before and after prefix truncation.
The tape encoding may require scanning a suffix to reach the next word. The evaluation-key
size bound and both Eval clocks also apply to every well-formed closed-shape key at passing
tests, as in the paper's "for every closed key". -/
def lem_closed_efficiency : Prop :=
  ∀ (εD δ εL : ℝ) (S : LevelledSetup),
    IsTemplate εD δ εL S.alpha S.theta S.delta' →
    IsLaneCircuitGenerator S.nandGen S.identGen →
    ∃ p : Polynomial ℕ,
      let generated := fun lam => (ProbComp.eval (S.closedKeyGen lam).run).support
      let evalKeySupported := fun lam evk =>
        (∃ keys ∈ generated lam, keys.evk = evk) ∨
        ∃ d, evk = ClosedEvaluationKey.key d ∧ S.Tests lam ∧
          d.WellFormed (S.tp lam) ∧ d.N' = d.N
      let prefixBits := fun lam => if S.Tests lam then 4 * (S.prm lam).t * (S.prm lam).nu + 1 else 1
      let eval := fun (a : ℕ × ClosedEvaluationKey × (Σ ℓ, NandCircuit ℓ 1) × List (List Bool)) =>
        (S.closedEval a.1 a.2.1 a.2.2.1 a.2.2.2).run
      (∃ table : ℕ → ParamTable, (∀ lam, table (logLam lam) = S.paramTable lam) ∧
        DetTimedOn encUnary encParamTable table (fun _ : Unit => Set.univ) (fun _ v => p.eval v)) ∧
      TimedOn encUnary encClosedKeys (fun lam => (S.closedKeyGen lam).run)
        (fun _ : Unit => Set.univ) (fun _ lam => p.eval lam) ∧
      (∀ lam evk, evalKeySupported lam evk →
        (encClosedEvaluationKey (S.tp lam) evk).length ≤ p.eval lam) ∧
      TimedOn encEncInput encBits (fun a => (S.closedEnc a.1 a.2.1 a.2.2).run)
        (fun _ : Unit => {a | ∃ keys ∈ generated a.1, keys.pk = a.2.1}) (fun _ a => p.eval a.1) ∧
      DetTimedOn encDecInput encBool (fun a => S.closedDec a.1 a.2.1 a.2.2)
        (fun _ : Unit => {a | ∃ keys ∈ generated a.1, keys.sk = a.2.1}) (fun _ a => p.eval a.1) ∧
      TimedOn encTypedClosedEvalInput encBits eval
        (fun _ : Unit => {a | evalKeySupported a.1 a.2.1})
        (fun _ a => p.eval (encTypedClosedEvalInput a).length) ∧
      TimedOn encTypedClosedEvalInput encBits eval
        (fun _ : Unit => {a | evalKeySupported a.1 a.2.1 ∧ a.2.2.2.length = a.2.2.1.1 ∧
          ∀ c ∈ a.2.2.2, c.length ≤ prefixBits a.1})
        (fun _ a => p.eval (a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1)) ∧
      ∀ lam evk C cs,
        (S.closedEval lam evk C cs).run.eval =
          (S.closedEval lam evk C (cs.map fun c => c.take (prefixBits lam))).run.eval

end LevelledHE.Statements

end
