module

public import LevelledHE.Lib.GSetupAlt.DecMachine
public import LevelledHE.Defs.G.LevelledEval
import LevelledHE.Lib.GSecurity.Bounds
import LevelledHE.Proofs.lem_g_params
import LevelledHE.Lib.Efficiency.ParameterInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Unary arithmetic for the levelled evaluation register allocation -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt
set_option maxRecDepth 4096

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open GSetupAlt (params_b_unary gridJ_binary gridPrimes_unary)

theorem evalParameterJ_polyTime :
    ComputableInPolyTime (fun lam => (G.params lam).J) encUnary encUnary :=
  Lib.Efficiency.unary_of_polyBounded (gridJ_binary.comp params_b_unary) id'
    (PolyBounded.of_polynomiallyBounded (fun lam : ℕ => lam)
      (Lib.GSecurity.dictionarySize_polynomiallyBounded LevelledHE.lem_g_params))

theorem evalDictionarySize_polyTime :
    ComputableInPolyTime (fun lam => (G.params lam).dictionaryList.length) encUnary encUnary :=
  evalParameterJ_polyTime.of_enc_eq fun lam =>
    congrArg encUnary (LevelledHE.lem_g_params.1 lam).2.2.2.2

theorem evalV_polyTime :
    ComputableInPolyTime (fun lam => (G.params lam).v) encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' id' (const 2))

def nuInBase (x : ℕ × ℕ) : ℕ :=
  2 ^ 16 * (x.1 ^ 2 + 1 + Nat.clog 2 (x.2 + 2))

theorem nuInBase_polyTime :
    ComputableInPolyTime nuInBase (encProd encUnary encUnary) encUnary := by
  have hv := fst encUnary encUnary
  have hn := snd encUnary encUnary
  exact unary_mul' (const (2 ^ 16)) (unary_add' (unary_add' ((unary_pow 2).comp hv) (const 1))
    ((unary_clog_const 2).comp (unary_add' hn (const 2))))

theorem nuIn_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => 2 ^ Nat.clog 2 (nuInBase x))
      (encProd encUnary encUnary) encUnary :=
  binary_to_unary_bounded (binary_two_pow.comp ((unary_clog_const 2).comp nuInBase_polyTime))
    (unary_mul' (const 2) (unary_add' nuInBase_polyTime (const 1)))
    fun x => Nat.two_pow_clog_two_le (nuInBase x)

theorem evalNuIn_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => (G.params x.1).nuIn x.2)
      (encProd encUnary encUnary) encUnary :=
  (nuIn_polyTime.comp ((evalV_polyTime.comp (fst encUnary encUnary)).prod
    (snd encUnary encUnary))).of_enc_eq fun x => by
      simp only [Params.nuIn, nuInBase, Function.comp_apply]

private theorem laneTablesQubits_eq_sum (b : ℕ) (primes : List ℕ) :
    laneTablesQubits b primes = (primes.map fun q => q * (b ^ 2 * Nat.clog 2 q)).sum := by
  induction primes <;> simp_all [laneTablesQubits, laneDrawQubits]

theorem laneCoinQubits_polyTime :
    ComputableInPolyTime (fun b => laneCoinQubits ⟨b⟩) encUnary encUnary := by
  have hb := fst encUnary encUnary
  have hq := snd encUnary encUnary
  have h := mapWithInput (f := fun b q => q * (b ^ 2 * Nat.clog 2 q)) gridPrimes_unary
    (unary_mul' hq (unary_mul' ((unary_pow 2).comp hb) ((unary_clog_const 2).comp hq)))
  exact (unary_add' (unary_sum.comp h) (const 2)).of_enc_eq fun b => by
    simp only [laneCoinQubits, laneTablesQubits_eq_sum, Function.comp_apply]

abbrev EvalSlotInput := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev encEvalSlotInput : EvalSlotInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def evalSlotWidth (x : EvalSlotInput) : ℕ :=
  let (b, width, J, v, selection) := x
  selection + (phaseQubits b width J v (max 1 J) + laneCoinQubits ⟨b⟩)

theorem evalSlotWidth_polyTime :
    ComputableInPolyTime evalSlotWidth encEvalSlotInput encUnary := by
  have hx : ComputableInPolyTime (fun x => x) encEvalSlotInput encEvalSlotInput := id'
  have hb := hx.fst'
  have hw := hx.snd'.fst'
  have hJ := hx.snd'.snd'.fst'
  have hv := hx.snd'.snd'.snd'.fst'
  have hs := hx.snd'.snd'.snd'.snd'
  have ha := unary_add' (unary_add' hb (const 1)) (unary_add' hb (const 1))
  have hc := unary_add' (const 1) (unary_add' (unary_add' hb hw) hw)
  have ht := unary_add' (unary_add' (const 1) hb) (unary_add' (unary_mul' (const 4) hb) (const 8))
  have htrial := unary_add' hc (unary_add' (unary_mul' ((unary_pow 2).comp hb) ha) ht)
  have hcap := unary_mul' (unary_mul' (const (2 ^ 21)) hJ)
    (unary_add' ((unary_pow 2).comp hv) (const 1))
  have hphase := unary_add' (const 1) (unary_mul' (unary_max' (const 1) hJ) (unary_mul' hcap htrial))
  exact unary_add' hs (unary_add' hphase (laneCoinQubits_polyTime.comp hb))

end LevelledHE.Lib.GInfraAlt
end
