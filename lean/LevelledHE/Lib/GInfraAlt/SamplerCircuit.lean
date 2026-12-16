module

public import CslibFrontier.Computability.Probabilistic.CoinTape
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represents
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Fixed-width circuits for strict polynomial-time samplers -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open Cslib Cslib.Probability Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity

/-- Fixing the configuration of a strict polynomial-time sampler gives a circuit with
independent uniform coin inputs. The law is exact on any input at the prescribed width
whose supported output words have the prescribed output width. -/
theorem exists_samplerCircuitFamily {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {program : α × List Bool → ProbComp (List Bool)}
    (hprogram : IsPPTOn (encProd enc encBits) encBits program)
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ∃ (coins : α → ℕ) (circuits : (a : α) → Circuit Boolean.signature (n a + coins a) (m a))
      (pCoins pSize : Polynomial ℕ),
      ComputableInPolyTime (fun a => (circuits a).code) enc Boolean.encCode ∧
      (∀ a, coins a ≤ pCoins.eval (enc a).length) ∧
      (∀ a, (circuits a).size ≤ pSize.eval (enc a).length) ∧
      ∀ a word, word.length = n a →
        (∀ output ∈ (ProbComp.eval (program (a, word))).support, output.length = m a) →
        ProbComp.eval (program (a, word)) =
          (BitString.uniformList (coins a)).map
            (fun tape => evalCircuitOutputs (circuits a).code (word ++ tape)) := by
  obtain ⟨c, d, run, hrun, hsupport, hlaw⟩ := hprogram.exists_total_seeded_evaluator
  let coins (a : α) := c * (2 * (enc a).length + n a + 2) ^ d
  have hlength : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
    length_bits.comp (.of_eq fun _ => rfl)
  have hcoins : ComputableInPolyTime coins enc encUnary := by
    exact unary_mul' (.const c)
      ((unary_pow d).comp (unary_add' (unary_add' (unary_mul' (.const 2) hlength) hn) (.const 2)))
  have hbudget (a : α) (word : List Bool) (hw : word.length = n a) :
      c * ((encProd enc encBits (a, word)).length + 1) ^ d ≤ coins a := by
    simp only [coins, length_encProd, encBits_apply, hw]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  let replay (p : α × List Bool) := run (p.1, p.2.take (n p.1)) (p.2.drop (n p.1))
  let F (p : α × List Bool) := (replay p ++ List.replicate (m p.1) false).take (m p.1)
  have hreplay : ComputableInPolyTime replay (encProd enc encBits) encBits := by
    have hcfg := fst enc encBits
    have hword := snd enc encBits
    have hwidth := hn.comp hcfg
    exact hrun.comp ((hcfg.prod (bitsTakeWithInput hword hwidth)).prod
      (bitsDropWithInput hword hwidth))
  have hF : ComputableInPolyTime F (encProd enc encBits) encBits := by
    have hwidth := hm.comp (fst enc encBits)
    have hzeros : ComputableInPolyTime (fun p : α × List Bool =>
        List.replicate (m p.1) false) (encProd enc encBits) encBits :=
      (bitsReplicate false).comp hwidth
    exact bitsTakeWithInput (hreplay.bitsAppend hzeros) hwidth
  obtain ⟨circuits, pSize, hcode, hsize, hsem⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    (unary_add' hn hcoins) hm hF (fun a word _ => by simp [F])
  obtain ⟨pCoins, hcoinsBound⟩ := hcoins.polyBounded.exists_polynomial
  refine ⟨coins, circuits, pCoins, pSize, hcode, hcoinsBound, hsize, ?_⟩
  intro a word hw hout
  rw [hlaw (a, word) (coins a) (hbudget a word hw)]
  apply PMF.map_congr_on_support
  intro tape htape
  have hct : tape.length = coins a := BitString.mem_support_uniformList_iff.mp htape
  have hin : (word ++ tape).length = n a + coins a := by simp only [List.length_append, hw, hct]
  rw [hsem a (word ++ tape) hin]
  have hlen := hout _ (hsupport (a, word) tape)
  simp only [F, replay, ← hw, List.take_left, List.drop_left]
  exact (List.take_left' hlen).symm

/-- The uniform list-input law agrees with the law using uniform bits in the coin register. -/
theorem uniformCircuitOutputs_eq_map_eval {n coins m : ℕ}
    (C : Circuit Boolean.signature (n + coins) m) (input : Fin n → Bool) :
    ((BitString.uniformList coins).map
        (fun tape => evalCircuitOutputs C.code (List.ofFn input ++ tape))) =
      (PMF.uniformOfFintype (Fin coins → Bool)).map
        (fun tape => List.ofFn (C.eval Boolean.interpretation (Fin.append input tape))) := by
  rw [BitString.uniformList_eq_map_ofFn, ProbComp.eval_uniform, PMF.map_comp]
  congr 1
  funext tape
  simp only [Function.comp_apply, ← List.ofFn_fin_append, evalCircuitOutputs_code]

end LevelledHE.Lib.GInfraAlt
end
