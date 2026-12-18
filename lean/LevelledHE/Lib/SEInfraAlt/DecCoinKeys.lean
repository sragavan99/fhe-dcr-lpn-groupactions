module

public import LevelledHE.Lib.SEInfraAlt.ReadTiming
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev encSEDecCoinKey : ℕ × ℕ × ℕ ↪ List Bool := encProd encNat (encProd encNat encNat)

theorem seParams_Plist_unary :
    ComputableInPolyTime (fun lam => (SE.params lam).Plist) encUnary (encList encUnary) :=
  SECircuit.paramPlist_unary.comp Efficiency.unary_logLam

theorem seParams_Rlist_unary :
    ComputableInPolyTime (fun lam => (SE.params lam).Rlist) encUnary (encList encUnary) :=
  SECircuit.paramRlist_unary.comp Efficiency.unary_logLam

theorem seParams_P_sort (lam : ℕ) :
    (SE.params lam).toTransitionParams.P.sort (· ≤ ·) = (SE.params lam).Plist :=
  ((SEParams.canonical_lists_sorted (logLam lam)).1.sortedLT).sort_toFinset

theorem seParams_R_sort (lam : ℕ) :
    (SE.params lam).toTransitionParams.R.sort (· ≤ ·) = (SE.params lam).Rlist :=
  ((SEParams.canonical_lists_sorted (logLam lam)).2.sortedLT).sort_toFinset

theorem seDecCoinKeys_eq (lam : ℕ) :
    SE.decCoinKeys (SE.params lam).toTransitionParams =
      (SE.params lam).Plist.flatMap fun P =>
        (SE.params lam).Rlist.flatMap fun r => (List.range (SE.params lam).ell).map fun i => (P, r, i) := by
  rw [SE.decCoinKeys, seParams_P_sort, seParams_R_sort]
  rfl

/-- Enumerate the frozen tape keys in first-prime, second-prime and exponent-bit order. -/
theorem seDecCoinKeys_polyTime :
    ComputableInPolyTime (fun lam => SE.decCoinKeys (SE.params lam).toTransitionParams)
      encUnary (encList encSEDecCoinKey) := by
  let e₁ := encProd encUnary encNat
  let e₂ := encProd e₁ encNat
  have hp := (id' (encIn := e₂)).fst'
  have hlam := hp.fst'
  have hline := range_binary.comp (readParamsEll_unary.comp hlam)
  have hi := id' (encIn := encProd e₂ encNat)
  have htrip := hi.fst'.fst'.snd'.prod (hi.fst'.snd'.prod hi.snd')
  have hrows := mapWithInput (f := fun (a : (ℕ × ℕ) × ℕ) i => (a.1.2, a.2, i)) hline htrip
  have hb := reencodeList seParams_Rlist_unary unary_to_binary
  have hcols := flatMapWith hrows (id' (encIn := e₁)) (hb.comp (id' (encIn := e₁)).fst')
  have ha := reencodeList seParams_Plist_unary unary_to_binary
  refine (flatMapWith hcols (id' (encIn := encUnary)) ha).of_enc_eq fun lam => ?_
  simp only [seDecCoinKeys_eq, Function.comp_apply]

theorem seDecCoinKeys_R_mem {lam : ℕ} {k : ℕ × ℕ × ℕ}
    (hk : k ∈ SE.decCoinKeys (SE.params lam).toTransitionParams) :
    k.2.1 ∈ (SE.params lam).toTransitionParams.R := by
  rw [seDecCoinKeys_eq] at hk
  obtain ⟨P, _, hP⟩ := List.mem_flatMap.mp hk
  obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.mp hP
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr'
  exact List.mem_toFinset.mpr hr

end LevelledHE.Lib.SEInfraAlt

end
