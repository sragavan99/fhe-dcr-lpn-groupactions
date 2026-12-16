module

public import LevelledHE.Defs.Levelled

/-! The separate request budgets for `lem:exact-draws`. -/

@[expose] public section

namespace LevelledHE

open Cslib

/-- A capped sampler program with separate budgets for prime requests and for unit and field
requests. Each request uses the parameters of the scheme's samplers and every continuation
in the support of its capped answers respects the remaining budgets. Fair-bit requests do
not spend either budget. -/
inductive SecurityDrawsAtMost {α : Type} (t v : ℕ) :
    OracleComp (fun _ : SamplerRequest => Option ℕ) α → ℕ → ℕ → Prop where
  /-- Returning any value is within both budgets. -/
  | done (a : α) (primes unitsFields : ℕ) :
      SecurityDrawsAtMost t v (Pure.pure a) primes unitsFields
  /-- A prime request spends one from the prime budget. -/
  | prime (avoid : Option ℕ) (next : Option ℕ → DrawComp α) (primes unitsFields : ℕ)
      (rest : ∀ a ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support,
        SecurityDrawsAtMost t v (next a) primes unitsFields) :
      SecurityDrawsAtMost t v
        (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.prime t v avoid) >>= next)
        (primes + 1) unitsFields
  /-- A unit request for a scheme modulus spends one from the unit-and-field budget. -/
  | unit (N : ℕ) (next : Option ℕ → DrawComp α) (primes unitsFields : ℕ)
      (hN : IsModulus t N)
      (rest : ∀ a ∈ (ProbComp.eval (SamplerRequest.unit t N).sampler.run).support,
        SecurityDrawsAtMost t v (next a) primes unitsFields) :
      SecurityDrawsAtMost t v
        (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.unit t N) >>= next)
        primes (unitsFields + 1)
  /-- A field request for a scheme prime spends one from the unit-and-field budget. -/
  | field (r : ℕ) (next : Option ℕ → DrawComp α) (primes unitsFields : ℕ)
      (hr : r.Prime) (hr_lt : r < 2 ^ t)
      (rest : ∀ a ∈ (ProbComp.eval (SamplerRequest.field t r).sampler.run).support,
        SecurityDrawsAtMost t v (next a) primes unitsFields) :
      SecurityDrawsAtMost t v
        (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.field t r) >>= next)
        primes (unitsFields + 1)
  /-- A fair-bit request spends neither budget. -/
  | bits (k : ℕ) (next : Option ℕ → DrawComp α) (primes unitsFields : ℕ)
      (rest : ∀ a ∈ (ProbComp.eval (SamplerRequest.bits k).sampler.run).support,
        SecurityDrawsAtMost t v (next a) primes unitsFields) :
      SecurityDrawsAtMost t v
        (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) (.bits k) >>= next)
        primes unitsFields

end LevelledHE

end
