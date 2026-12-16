module

public import LevelledHE.Statements.lem_closed_efficiency
public import LevelledHE.Lib.Costs.ClosedDec
public import LevelledHE.Lib.Costs.ClosedKeys
import LevelledHE.Lib.Costs.TypedEval
import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Proofs.lem_efficiency
import LevelledHE.Sanity.LevelledMachines
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Lib.Costs Lib.Efficiency Lib.EfficiencyAlt

private abbrev EvalInput :=
  ℕ × ClosedEvaluationKey × (Σ ℓ, NandCircuit ℓ 1) × List (List Bool)

open Classical in
private noncomputable def prefixBits (S : LevelledSetup) (lam : ℕ) : ℕ :=
  if S.Tests lam then 4 * (S.prm lam).t * (S.prm lam).nu + 1 else 1

private theorem getD_map_take {α : Type*} (cs : List (List α)) (n i : ℕ) :
    (cs.map (List.take n)).getD i [] = (cs.getD i []).take n := by
  simpa only [List.take_nil] using List.getD_map (l := cs) (d := []) (n := i) (List.take n)

private theorem headD_take_one (c : List Bool) : (c.take 1).headD false = c.headD false := by
  cases c <;> rfl

private theorem closedInputBundle_take (t nu N : ℕ) (c : List Bool) :
    closedInputBundle t nu N (c.take (4 * t * nu + 1)) = closedInputBundle t nu N c := by
  simp only [closedInputBundle, readClosedBundle, readClosedLanes_take]

private theorem closedEval_take_prefix (S : LevelledSetup)
    (lam : ℕ) (evk : ClosedEvaluationKey) (C : Σ ℓ, NandCircuit ℓ 1) (cs : List (List Bool)) :
    S.closedEval lam evk C cs = S.closedEval lam evk C (cs.map fun c => c.take (prefixBits S lam)) := by
  classical
  by_cases ht : S.Tests lam
  · cases evk <;> simp only [LevelledSetup.closedEval, prefixBits, ite_eq_left ht, getD_map_take,
      closedInputBundle_take]
  · simp only [LevelledSetup.closedEval, prefixBits, ite_eq_right ht, getD_map_take, headD_take_one]

private theorem prefixBits_le (S : LevelledSetup) (lam : ℕ) :
    prefixBits S lam ≤ 4 * (S.prm lam).t * (S.prm lam).nu + 1 := by
  classical
  by_cases ht : S.Tests lam <;> simp [prefixBits, ht]

private theorem exists_polynomial_evalPrefix_length_le (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ a : EvalInput,
      ClosedEvalKeySupported S a.1 a.2.1 →
      a.2.2.2.length = a.2.2.1.1 →
      (∀ c ∈ a.2.2.2, c.length ≤ prefixBits S a.1) →
      (encTypedClosedEvalInput a).length ≤ p.eval (a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1) := by
  obtain ⟨k, hk⟩ := exists_polynomial_encClosedEvalKey_length_le S
  obtain ⟨t, ht⟩ := (polyBounded_t S).exists_polynomial
  obtain ⟨nu, hnu⟩ := (polyBounded_nu S).exists_polynomial
  let w := Polynomial.C 4 * t * nu + 1
  let p := (Polynomial.C 2 * Polynomial.X + 1) + (Polynomial.C 2 * k + 1) +
    (Polynomial.C 74 * (Polynomial.X + Polynomial.C 2) ^ 2 + 1) +
    Polynomial.X * (Polynomial.C 2 * w + 1)
  refine ⟨p, ?_⟩
  rintro ⟨lam, evk, ⟨m, C⟩, cs⟩ hkey hcs hprefix
  let n := lam + m + C.size + 1
  have hlam : lam ≤ n := by dsimp [n]; omega
  have hm : m ≤ n := by dsimp [n]; omega
  have hkeylen := (hk lam evk hkey).trans (Polynomial.eval_mono k hlam)
  have ht' := (ht lam).trans (Polynomial.eval_mono t hlam)
  have hnu' := (hnu lam).trans (Polynomial.eval_mono nu hlam)
  have hw : prefixBits S lam ≤ w.eval n := by
    simp only [w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    exact (prefixBits_le S lam).trans <| Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht') hnu') 1
  have hwords := length_encList_le encBits cs
    (b := w.eval n) (fun c hc => (hprefix c hc).trans hw)
  change cs.length = m at hcs
  rw [hcs] at hwords
  have hC : (encNandCircuit ⟨m + 2, C⟩).length ≤ 37 * (n + 2) ^ 2 := by
    exact (Sanity.LevelledMachines.length_encNandCircuit_le ⟨m + 2, C⟩).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _))
  change (encProd encUnary (encProd encClosedEvalKey
    (encProd encNandCircuit (encList encBits))) (lam, evk, ⟨m + 2, C⟩, cs)).length ≤ p.eval n
  simp only [p, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow]
  have hwords' := hwords.trans (Nat.mul_le_mul_right (2 * w.eval n + 1) hm)
  omega

theorem lem_closed_efficiency : Statements.lem_closed_efficiency := by
  intro εD δ εL S htemplate hgen
  have hθ : 0 ≤ S.theta := zero_le_one.trans htemplate.one_le_theta
  have hparam := paramTable_polyTime S hθ (hθ.trans htemplate.theta_le_alpha) htemplate.delta'_pos.le
  have htable := paramTable_at_lambda S hparam
  have hθr : 0 ≤ (S.theta : ℝ) := by exact_mod_cast hθ
  have hαr : 0 ≤ (S.alpha : ℝ) := by exact_mod_cast hθ.trans htemplate.theta_le_alpha
  have hδ : 0 < δ := (by exact_mod_cast htemplate.delta'_pos : 0 < (S.delta' : ℝ)).trans_le
    htemplate.delta'_le_delta
  have hδ₁ : δ < 1 := by
    by_contra! hr
    have h := mul_nonpos_of_nonneg_of_nonpos hαr (sub_nonpos.mpr hr)
    linarith only [h, htemplate.one_lt_alpha_mul]
  have hD : 0 < εD := by
    by_contra! hr
    have h := mul_nonpos_of_nonneg_of_nonpos hθr hr
    linarith only [h, htemplate.one_lt_theta_mul_eps]
  have hL : 0 < εL := by
    by_contra! hr
    have h := mul_nonpos_of_nonneg_of_nonpos hαr hr
    linarith only [h, htemplate.one_lt_alpha_mul_c]
  obtain ⟨pPrior, hPrior⟩ := lem_efficiency εD δ εL hδ hδ₁ hD hL S htemplate hgen
  obtain ⟨pParam, hParam⟩ := detTimedOn_of_polyTime
    (size := fun (_ : Unit) (v : ℕ) => v) hparam
    ⟨Polynomial.X, fun _ v _ => by simp [encUnary_apply]⟩
  obtain ⟨pKey, hKey⟩ := closedKeyGen_timedOn S htable htemplate.one_le_theta hPrior
  obtain ⟨pLength, hLength⟩ := exists_polynomial_closedEvaluationKey_length_le S htable
  obtain ⟨pEnc, hEnc⟩ := closedEnc_timedOn S htable
  obtain ⟨pDec, hDec⟩ := closedDec_detTimedOn S htable
  obtain ⟨pEval, hEval⟩ := typedClosedEval_clock εD δ εL S htemplate htable hgen
  obtain ⟨pIn, hIn⟩ := exists_polynomial_evalPrefix_length_le S
  let p := pParam + pKey + pLength + pEnc + pDec + pEval + pEval.comp pIn
  have hb (n : ℕ) : pParam.eval n ≤ p.eval n ∧ pKey.eval n ≤ p.eval n ∧
      pLength.eval n ≤ p.eval n ∧ pEnc.eval n ≤ p.eval n ∧ pDec.eval n ≤ p.eval n ∧
      pEval.eval n ≤ p.eval n ∧ (pEval.comp pIn).eval n ≤ p.eval n := by
    simp only [p, Polynomial.eval_add]
    omega
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun v => S.paramTable (paramSize v), paramTable_retract S,
      detTimedOn_mono hParam (fun _ v => (hb v).1)⟩
  · exact timedOn_mono hKey (fun _ n => (hb n).2.1)
  · exact fun lam evk ha => (hLength lam evk ha).trans (hb lam).2.2.1
  · exact timedOn_mono hEnc (fun _ a => (hb a.1).2.2.2.1)
  · exact detTimedOn_mono hDec (fun _ a => (hb a.1).2.2.2.2.1)
  · exact timedOn_mono hEval (fun _ a => (hb (encTypedClosedEvalInput a).length).2.2.2.2.2.1)
  · obtain ⟨T, hMachine, hTime⟩ := hEval
    refine ⟨T, hMachine, fun _ a ha => ?_⟩
    let n := a.1 + a.2.2.1.1 + a.2.2.1.2.size + 1
    exact ((hTime () a ha.1).trans <| Polynomial.eval_mono pEval
      (hIn a ha.1 ha.2.1 ha.2.2)).trans (by simpa only [Polynomial.eval_comp] using (hb n).2.2.2.2.2.2)
  · intro lam evk C cs
    exact congrArg (fun a : DrawComp (List Bool) => a.run.eval) (closedEval_take_prefix S lam evk C cs)

end LevelledHE

end
