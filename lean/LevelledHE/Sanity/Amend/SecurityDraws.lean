module

public import LevelledHE.Defs.Amend.SecurityDraws

/-! Separate draw budgets, free fair bits and the modulus guard. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend

open Cslib

example : SecurityDrawsAtMost 3 1 (drawField 3 3) 0 1 :=
  .field 3 _ 0 0 (by decide) (by decide) (fun _ _ => .done _ 0 0)

example : SecurityDrawsAtMost 3 1 (drawBits 2) 0 0 :=
  .bits 2 _ 0 0 (fun _ _ => .done _ 0 0)

example : ¬ SecurityDrawsAtMost 3 1 (drawField 3 3) 1 0 := by
  intro h
  generalize hProgram : drawField 3 3 = program at h
  generalize hPrime : (1 : ℕ) = primes at h
  generalize hField : (0 : ℕ) = unitsFields at h
  cases h with
  | done a p m => cases hProgram
  | prime avoid next p m _ => cases hProgram
  | unit N next p m _ _ => omega
  | field r next p m _ _ _ => omega
  | bits k next p m _ => cases hProgram

-- A single prime request fits one prime draw and zero unit or field draws.
example : SecurityDrawsAtMost 3 1 (drawPrime 3 1 none) 1 0 :=
  .prime none _ 0 0 (fun _ _ => .done _ 0 0)

example : ¬ SecurityDrawsAtMost 3 1 (drawPrime 3 1 none) 0 0 := by
  intro h
  generalize hProgram : drawPrime 3 1 none = program at h
  generalize hPrime : (0 : ℕ) = primes at h
  generalize hField : (0 : ℕ) = unitsFields at h
  cases h with
  | done a p m => cases hProgram
  | prime avoid next p m _ => omega
  | unit N next p m _ _ => cases hProgram
  | field r next p m _ _ _ => cases hProgram
  | bits k next p m _ => cases hProgram

-- The unit budget is available, but 2 is too small to be a product of two 3-bit primes.
example : ¬ SecurityDrawsAtMost 3 1 (drawUnit 3 2) 0 1 := by
  intro h
  generalize hProgram : drawUnit 3 2 = program at h
  generalize hPrime : (0 : ℕ) = primes at h
  generalize hField : (1 : ℕ) = unitsFields at h
  cases h with
  | done a p m => cases hProgram
  | prime avoid next p m _ => cases hProgram
  | unit N next p m hN _ =>
    obtain ⟨hRequest, _⟩ := (PFunctor.FreeM.liftBind_inj _ _ _ _).mp hProgram
    change SamplerRequest.unit 3 2 = .unit 3 N at hRequest
    cases hRequest
    obtain ⟨pFactor, qFactor, _, _, _, hp, _, hq, _, hN⟩ :=
      (show IsModulus 3 2 from hN)
    have hprod := Nat.mul_le_mul hp hq
    omega
  | field r next p m _ _ _ => cases hProgram
  | bits k next p m _ => cases hProgram

end LevelledHE.Sanity.Amend

end
