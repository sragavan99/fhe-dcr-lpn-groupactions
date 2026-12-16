module

public import LevelledHE.Statements.lem_prime_counts
public import LevelledHE.Proofs.lem_dyadic_primes
public import LevelledHE.Lib.Params.PrimeSearch
import LevelledHE.Sanity.Params

@[expose] public section

namespace LevelledHE

open Lib.Primes (card_primes_Ico_pow_gt)
open Lib.Params (crt_search_spec small_prime_search_spec)

theorem lem_prime_counts : Statements.lem_prime_counts := by
  refine ⟨card_primes_Ico_pow_gt lem_dyadic_primes, ?_⟩
  intro α θ δ' lam
  dsimp only
  intro ht
  let p := params α θ δ' lam
  obtain ⟨hPprod, hK, hP⟩ := crt_search_spec lem_dyadic_primes α θ δ' lam ht
  obtain ⟨hRprod, hR⟩ := small_prime_search_spec lem_dyadic_primes α θ δ' lam ht
  obtain ⟨hPsorted, hRsorted⟩ := Sanity.Params.lists_sorted α θ δ' lam
  have hPnodup : p.Plist.Nodup := hPsorted.imp ne_of_lt
  have hRnodup : p.Rlist.Nodup := hRsorted.imp ne_of_lt
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨hPprod, hRprod⟩⟩
  · change TransitionParams.crtProductBound p.t p.Kstar < ∏ q ∈ p.Plist.toFinset, q
    rw [List.prod_toFinset _ hPnodup, List.map_id']
    exact hPprod
  · change p.Plist.toFinset.card < p.Kstar
    rw [List.toFinset_card_of_nodup hPnodup]
    exact hK
  · exact fun q hq => hP q (List.mem_toFinset.mp hq)
  · change p.T < ∏ r ∈ p.Rlist.toFinset, r
    rw [List.prod_toFinset _ hRnodup, List.map_id']
    exact hRprod
  · exact fun r hr => hR r (List.mem_toFinset.mp hr)

end LevelledHE

end
