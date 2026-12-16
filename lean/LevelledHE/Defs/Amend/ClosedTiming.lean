module

public import LevelledHE.Defs.Closed
public import LevelledHE.Defs.LevelledMachines

/-! Machine encodings for `lem:closed-efficiency`, paper-v2 p1_cycle.tex at f625dadd. -/

@[expose] public section

namespace LevelledHE

open Cslib Turing.MultiTapeTM

/-- The typed machine input keeps a tag for each of the clear, dummy and ordinary evaluation
keys. The ordinary key uses the frozen, framed `encTransitionData` encoding. -/
def encClosedEvalKey : ClosedEvaluationKey ↪ List Bool :=
  (⟨fun key => match key with
      | .empty => none
      | .zero => some none
      | .key d => some (some d), by
        intro a b h
        cases a <;> cases b <;> simp_all⟩ : ClosedEvaluationKey ↪ Option (Option TransitionData)).trans
    (Cslib.Encoding.encOption (Cslib.Encoding.encOption encTransitionData))

/-- The binary machine output of KeyGen, carrying `pk`, `evk` and `sk` in order. -/
def encClosedKeys : ClosedKeys ↪ List Bool :=
  (⟨fun keys => (keys.pk, keys.evk, keys.sk), by
      rintro ⟨pk, evk, sk⟩ ⟨pk', evk', sk'⟩ h
      simpa only [Prod.mk.injEq, ClosedKeys.mk.injEq] using h⟩ :
        ClosedKeys ↪ PublicKey × ClosedEvaluationKey × SecretKey).trans
    (encProd encPublicKey (encProd encClosedEvalKey encSecretKey))

/-- The binary machine input of Eval, with unary `λ`, the structured evaluation key, the
NAND circuit (including its two constant wires) and the framed list of ciphertexts. -/
def encTypedClosedEvalInput :
    (ℕ × ClosedEvaluationKey × (Σ ℓ, NandCircuit ℓ 1) × List (List Bool)) ↪ List Bool :=
  let includeConstants : (Σ ℓ, NandCircuit ℓ 1) ↪ (Σ n, Circuits.Circuit nandSignature n 1) :=
    ⟨fun C => ⟨C.1 + 2, C.2⟩, by
      rintro ⟨m, C⟩ ⟨n, D⟩ h
      obtain ⟨hm, hC⟩ := Sigma.mk.inj_iff.mp h
      have hm' : m = n := Nat.add_right_cancel hm
      subst n
      exact congrArg (Sigma.mk m) (eq_of_heq hC)⟩
  encProd encUnary
    (encProd encClosedEvalKey (encProd (includeConstants.trans encNandCircuit) (encList encBits)))

end LevelledHE

end
