module

public import LevelledHE.Defs.G.MultiHop
public import LevelledHE.Sanity.G.Scheme

/-! A strategy uses a full evaluation measurement record to decide a second request. -/

@[expose] public section

namespace LevelledHE.Sanity.G.MultiHop

open LevelledHE.G Cslib Cslib.Probability Cslib.Crypto
open LevelledHE.Sanity.G.Scheme (toy wrongDec toy_key_law toy_eval)
open LevelledHE.Sanity.P2.Scheme (testKeys nandCircuit firstOutput nandOutput clearOutput)

/-- After an encryption of true, run NAND twice on repeated operands if the first evaluation
exposes the expected bit. -/
def strategy (expected : Bool) : QuantumMultiHopStrategy P2.QuantumKeys := fun lam keys history =>
  if lam = 3 ∧ keys.evalKey = testKeys.evalKey then
    if history.isEmpty then some (.encrypt true)
    else if h : history.length = 1 then some (.evaluate nandCircuit fun _ => ⟨0, by omega⟩)
    else if h : history.length = 2 ∧ history[1]?.bind Prod.snd = some [expected] then
      some (.evaluate nandCircuit fun _ => ⟨1, by omega⟩)
    else none
  else none

private theorem toy_encryption (lam : ℕ) (keys : P2.QuantumKeys) (bit : Bool) :
    ProbComp.eval ((toy Unit).encrypt lam keys.publicKey bit) = PMF.pure [bit] := by simp [toy]

/-- The full record, supplied alongside the earlier ciphertext, changes the next request. -/
theorem record_controls_hop :
    quantumMultiHopRun (toy Unit) 3 (strategy false) 3 =
      PMF.pure (testKeys, ⟨[firstOutput, nandOutput [false], (([true], some [false]), true)], 2, true⟩) ∧
    quantumMultiHopRun (toy Unit) 3 (strategy true) 3 =
      PMF.pure (testKeys, ⟨[firstOutput, nandOutput [false]], 1, true⟩) := by
  have installed : (toy Unit).implementation 3 = EvalSchedule.exact := rfl
  have evaluation (keys : P2.QuantumKeys) (C : P2.BooleanCircuit) (words : List (List Bool)) :
      (toy Unit).runEvalWithSchedule 3 EvalSchedule.exact keys.evalKey C words =
        PMF.pure ([false], [clearOutput (some C) words]) := (toy_eval _ _ _ _ _).1
  constructor <;> simp [quantumMultiHopRun, quantumMultiHopRunWithSchedule, P2.runQuantumMultiHop,
    P2.runQuantumMultiHop.go, installed, toy_key_law, toy_encryption, evaluation, strategy,
    firstOutput, nandOutput, clearOutput, PMF.pure_map]
  all_goals rfl

/-- This strategy encrypts once, then stops, for all records. -/
def oneEncryption : QuantumMultiHopStrategy P2.QuantumKeys := fun _ _ history =>
  if history.isEmpty then some (.encrypt true) else none

private theorem one_prefix (lam fuel : ℕ) :
    quantumMultiHopRunWithSchedule wrongDec lam EvalSchedule.exact oneEncryption fuel =
      PMF.pure (testKeys, if fuel = 0 then ⟨[], 0, false⟩ else ⟨[firstOutput], 0, true⟩) := by
  change quantumMultiHopRunWithSchedule (toy Unit) lam EvalSchedule.exact oneEncryption fuel = _
  rcases fuel with _ | (_ | fuel) <;>
    simp [quantumMultiHopRunWithSchedule, P2.runQuantumMultiHop, P2.runQuantumMultiHop.go,
      toy_key_law, toy_encryption, oneEncryption, firstOutput, PMF.pure_map]

private theorem precision (lam : ℕ) :
    quantumMultiHopScheduleHasError wrongDec lam EvalSchedule.exact oneEncryption := by
  intro fuel result hs
  dsimp [oneEncryption]
  split
  · exact Or.inl rfl
  · trivial

private theorem certain_prefix (experiment : ℕ → Game) (h : (experiment 1).succProbability = 1) :
    (⨆ fuel, (experiment fuel).succProbability) = 1 := by
  have bounded : ∀ fuel, (experiment fuel).succProbability ≤ 1 := fun _ => Game.succProbability_le_one _
  refine le_antisymm (ciSup_le bounded) ?_
  rw [← h]
  have upper : BddAbove (Set.range fun fuel => (experiment fuel).succProbability) :=
    ⟨1, by rintro _ ⟨fuel, rfl⟩; exact bounded fuel⟩
  exact le_ciSup upper 1

/-- A single fresh encryption exposes the bad decryption even with a zero evaluation budget. -/
theorem wrong_fresh_decryption : ¬ QuantumMultiHopCorrect wrongDec := by
  intro correct
  have stops (lam : ℕ) : P2.QuantumMultiHopTrace.Stops
      (quantumMultiHopRunWithSchedule wrongDec lam EvalSchedule.exact oneEncryption) := by
    unfold P2.QuantumMultiHopTrace.Stops
    apply certain_prefix
    simp [one_prefix, PMF.pure_map, Game.succProbability]
  have counts (lam : ℕ) : P2.QuantumMultiHopTrace.BoundedEvaluations
      (quantumMultiHopRunWithSchedule wrongDec lam EvalSchedule.exact oneEncryption) 0 := by
    intro fuel result h
    rw [one_prefix, PMF.mem_support_pure_iff] at h
    subst result
    split_ifs <;> exact le_rfl
  have wrong (lam : ℕ) : P2.QuantumMultiHopTrace.errorProbability
      (quantumMultiHopRunWithSchedule wrongDec lam EvalSchedule.exact oneEncryption)
      (fun keys => wrongDec.decrypt lam keys.secretKey) = 1 := by
    unfold P2.QuantumMultiHopTrace.errorProbability
    apply certain_prefix
    rw [one_prefix]
    simp [PMF.pure_map, Game.succProbability, wrongDec, firstOutput]
  have failure := correct oneEncryption (fun _ => 0) (fun _ => EvalSchedule.exact)
    (PolynomiallyBounded.const 0) precision stops counts
  simp only [wrong] at failure
  exact not_negligible_const one_ne_zero failure

end LevelledHE.Sanity.G.MultiHop
