module

public import LevelledHE.Defs.G.LevelledEfficiency
public import LevelledHE.Lib.GSetupAlt.GridMachine
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM ComputableInPolyTime G

private theorem v_unary :
    ComputableInPolyTime (fun lam => (G.params lam).v) encNat encUnary :=
  Lib.Efficiency.binary_clog_two.comp (binary_add' id' (const 2))

private theorem e_unary :
    ComputableInPolyTime (fun lam => (G.params lam).e) encNat encUnary :=
  (unary_clog_const 2).comp v_unary

private theorem ceilSqrt_unary : ComputableInPolyTime ceilSqrt encUnary encUnary := by
  have hlt := unary_lt' (unary_mul' unary_sqrt unary_sqrt) id'
  have h := ite' hlt (unary_add' unary_sqrt (const 1)) unary_sqrt
  exact h.of_enc_eq fun n => by simp only [ceilSqrt, decide_eq_true_eq]

theorem params_b_binary :
    ComputableInPolyTime (fun lam => (G.params lam).b) encNat encNat :=
  binary_add' (binary_two_pow.comp (unary_mul' e_unary
    (unary_max' (const 4) (ceilSqrt_unary.comp e_unary)))) (const 8)

theorem params_nu_binary :
    ComputableInPolyTime (fun lam => (G.params lam).nu) encNat encNat :=
  binary_two_pow.comp ((unary_clog_const 2).comp
    (unary_mul' (const (2 ^ 16)) (unary_add' ((unary_pow 2).comp v_unary) (const 1))))

private def paramMain (x : ℕ × ℕ) : List ℕ :=
  let p := G.params x.1
  let g : Grid := ⟨x.2⟩
  [p.v, p.e, x.2, g.r, g.Q, g.uBits, g.U, g.c, g.W, g.E, g.j, g.g, g.J, p.nu]

private theorem paramMain_binary :
    ComputableInPolyTime paramMain (encProd encNat encUnary) (encList encNat) := by
  let input := encProd encNat encUnary
  let prepend {x : ℕ × ℕ → ℕ} {xs : ℕ × ℕ → List ℕ}
      (hx : ComputableInPolyTime x input encNat) (hxs : ComputableInPolyTime xs input (encList encNat)) :
      ComputableInPolyTime (fun a => x a :: xs a) input (encList encNat) :=
    (cons encNat).comp (hx.prod hxs)
  have hlam := fst encNat encUnary
  have hb := snd encNat encUnary
  exact prepend (unary_to_binary.comp (v_unary.comp hlam)) <|
    prepend (unary_to_binary.comp (e_unary.comp hlam)) <|
    prepend (unary_to_binary.comp hb) <|
    prepend (unary_to_binary.comp (gridR_unary.comp hb)) <|
    prepend (gridQ_binary.comp hb) <|
    prepend (unary_to_binary.comp (gridUBits_unary.comp hb)) <|
    prepend (gridU_binary.comp hb) <|
    prepend (const 201) <|
    prepend (gridW_binary.comp hb) <|
    prepend (gridE_binary.comp hb) <|
    prepend (gridJWidth_binary.comp hb) <|
    prepend (gridG_binary.comp hb) <|
    prepend (gridJ_binary.comp hb) <|
    prepend (params_nu_binary.comp hlam) (const [])

private def paramKernel (x : ℕ × ℕ) : List Bool :=
  let g : Grid := ⟨x.2⟩
  let recurrences := (List.range (g.c * g.U)).flatMap fun i => [g.kappa (i + 1), g.degree (i + 1)]
  encList encNat (paramMain x ++ g.primes ++ List.ofFn g.crtWeight ++ recurrences)

private theorem paramKernel_polyTime :
    ComputableInPolyTime paramKernel (encProd encNat encUnary) encBits := by
  have hb := snd encNat encUnary
  have hprimes := (reencodeList gridPrimes_unary unary_to_binary).comp hb
  have hweights := gridCRTWeights_binary.comp hb
  have hrec := gridRecurrences_binary.comp hb
  have h := (listAppend encNat).comp (((listAppend encNat).comp
    (((listAppend encNat).comp (paramMain_binary.prod hprimes)).prod hweights)).prod hrec)
  exact encoding_comp h

/-- The parameter word has a single deterministic tape machine whose clock is polynomial
in the constructed action bit length. Only the binomial count of dictionary entries is computed. -/
theorem detTimedOn_levelledParameterWord :
    ∃ P : Polynomial ℕ,
      DetTimedOn encNat encBits levelledParameterWord (fun _ : Unit => Set.univ)
        (fun _ lam => P.eval (G.params lam).b) := by
  refine Lib.EfficiencyAlt.detTimedOn_with_unary_budget (fun lam => (G.params lam).b)
    params_b_binary paramKernel_polyTime [] (fun _ => rfl) (2 * Polynomial.X) ?_
  intro _ lam _
  let p := G.params lam
  have hlen : (encNat lam).length ≤ p.v := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr ((show lam < lam + 2 by omega).trans_le (Nat.le_pow_clog Nat.one_lt_two _))
  have hv : p.v ≤ p.b := calc
    p.v ≤ 2 ^ p.e := Nat.le_pow_clog Nat.one_lt_two _
    _ ≤ 2 ^ (p.e * max 4 (ceilSqrt p.e)) := by
      apply Nat.pow_le_pow_right Nat.zero_lt_two
      exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (le_max_left _ _))
    _ ≤ p.b := Nat.le_add_right _ _
  simp only [two_mul, Polynomial.eval_add, Polynomial.eval_X]
  exact Nat.add_le_add_right (hlen.trans hv) p.b

end LevelledHE.Lib.GSetupAlt
end
