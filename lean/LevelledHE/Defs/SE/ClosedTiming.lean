module

public import LevelledHE.Defs.SE.Closed
public import LevelledHE.Defs.SE.ParamMachines
public import LevelledHE.Defs.LevelledMachines

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- The framed machine output stores the three raw keys in public, evaluation, secret order. -/
def encClosedKeys : ClosedKeys ↪ List Bool :=
  (⟨fun keys => (keys.pk, keys.evk, keys.sk), by
    rintro ⟨pk, evk, sk⟩ ⟨pk', evk', sk'⟩ h
    simpa only [Prod.mk.injEq, ClosedKeys.mk.injEq] using h⟩ :
      ClosedKeys ↪ List Bool × List Bool × List Bool).trans
    (encProd encBits (encProd encBits encBits))

/-- The machine input is `(1^λ, evk, C, ciphertexts)`; `C` retains NAND, identity and constants. -/
abbrev ClosedEvalInput := ℕ × List Bool × (Σ m, SchemeCircuit m) × List (List Bool)

abbrev encClosedEvalInput : ClosedEvalInput ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encSchemeCircuit (encList encBits)))

/-- Read one extra bit on the ordinary branch to tell an accepted word from an overlong word. -/
def closedEvalPrefix (lam : ℕ) : ℕ :=
  if paramsTestsPass lam then 8 * (params lam).t * (params lam).nu + 1 else 1

/-- The evaluation-key size and prefix clock apply to generated keys and syntactically
ordinary keys. The whole-input clock also covers arbitrary malformed keys. -/
def ClosedEvalKeySupported (P : PrimeSampler) (lam : ℕ) (evk : List Bool) : Prop :=
  (∃ keys ∈ (ProbComp.eval (closedKeyGen P lam)).support, keys.evk = evk) ∨
    (SetupTests lam ∧
      (readClosedEvaluationKey (params lam).toTransitionParams (params lam).J evk).isSome)

end LevelledHE.SE

end
