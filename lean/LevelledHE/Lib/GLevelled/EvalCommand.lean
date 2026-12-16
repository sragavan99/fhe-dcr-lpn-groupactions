module

public import LevelledHE.Lib.GInfraAlt.LevelledEvalBuilder

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib Turing.MultiTapeTM G
open Lib.GInfraAlt Lib.GSecurityAlt
open P2 (BooleanCircuit QWord)

variable {command : LevelledControlPlan → ℕ → List Bool → Option (List Bool)}

/-- Exact replay of the typed plan yields the public evaluator's command at any query. -/
theorem typedLevelledPlan_command
    (hSuccess : ∀ (p : Params) (C : BooleanCircuit) {L width : ℕ} (order : ℕ)
      (key : LevelledKeyData L p.dictionaryList.length (QWord width)) (inputs : List (List Bool))
      (step : ℕ) (history : List Bool),
      command (.inr (levelledPlanData p C order key inputs)) step history =
        (((bundleWord ∘ Prod.snd) <$> (levelledEvaluation p C order key inputs).program)).command
          id step history)
    (hFallback : ∀ (word : List Bool) (step : ℕ) (history : List Bool),
      command (.inl word) step history =
        (P2.Program.done (κ := 0) (p := 0) (n := 0) word).command id step history)
    (F : ActionFamily) (x : QuantumEvalInput) (step : ℕ) (history : List Bool) :
    command (typedLevelledPlan F x) step history =
      ((levelledScheme F).evaluateOn x).procedure.program.command id step history := by
  let p := G.params x.lam
  change command (typedLevelledPlan F x) step history =
    (levelledEval F p x.evalKey (BooleanCircuit.decode x.circuit) x.ciphertexts
    ).procedure.program.command id step history
  unfold typedLevelledPlan levelledEval
  change command (match readLevelledEvalKey p.b p.dictionaryList.length x.evalKey,
      BooleanCircuit.decode x.circuit with
    | some key, some C =>
      if key.pp.length = F.descriptionBits p.b ∧ key.description.pointBits = F.pointBits p.b ∧
          C.depth ≤ key.depth ∧ C.1 = x.ciphertexts.length then
        .inr (levelledPlanData p C key.description.order key.data x.ciphertexts)
      else .inl (levelledEvalFallback p)
    | _, _ => .inl (levelledEvalFallback p)) step history = _
  cases hKey : readLevelledEvalKey p.b p.dictionaryList.length x.evalKey with
  | none =>
    exact hFallback _ _ _
  | some key =>
    cases hCircuit : BooleanCircuit.decode x.circuit with
    | none =>
      exact hFallback _ _ _
    | some C =>
      dsimp only
      by_cases h : key.pp.length = F.descriptionBits p.b ∧
          key.description.pointBits = F.pointBits p.b ∧
          C.depth ≤ key.depth ∧ C.1 = x.ciphertexts.length
      · rw [ite_eq_left h, ite_eq_left h]
        exact hSuccess _ _ _ _ _ _ _
      · rw [ite_eq_right h, ite_eq_right h]
        exact hFallback _ _ _

end LevelledHE.Lib.GLevelled

end
