module

public import LevelledHE.Defs.G.Params

/-! Small exact checks of the first grid's prime search. -/

@[expose] public section

namespace LevelledHE.Sanity.G.Params

open LevelledHE.G

/-- Equality at the product threshold stops the prime prefix. Raising it by one appends 5. -/
theorem prime_prefix : nextPrime 3 = 3 ∧ nextPrime 4 = 5 ∧
    crtPrimes 6 = [2, 3] ∧ crtPrimes 7 = [2, 3, 5] := by
  decide +kernel

theorem primes_one : (⟨1⟩ : Grid).primes = [2, 3, 5, 7, 11, 13] := by
  decide +kernel

theorem primes_two : (⟨2⟩ : Grid).primes = [2, 3, 5, 7, 11, 13, 17] := by
  decide +kernel

end LevelledHE.Sanity.G.Params
