module

public import LevelledHE.Lib.SECircuit.ParamTable
public import LevelledHE.Defs.SE.LevelledMachines
import LevelledHE.Lib.Arith.Encoding
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Lib.SEInfraAlt.ReadKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem paramTests_at_lambda :
    ComputableInPolyTime SE.paramsTestsPass encUnary encBool :=
  paramTests_polytime.comp Efficiency.unary_logLam

theorem width4_at_lambda :
    ComputableInPolyTime (fun lam => 4 * (SE.params lam).t) encUnary encUnary :=
  unary_mul' (const 4) (paramT_unary.comp Efficiency.unary_logLam)

theorem nu_at_lambda :
    ComputableInPolyTime (fun lam => (SE.params lam).nu) encUnary encUnary :=
  paramNu_unary.comp Efficiency.unary_logLam

private def keyModulusNumeric (a : ℕ × ℕ × ℕ) : Bool :=
  decide (Odd a.2.2 ∧ Nstar a.1 ≤ a.2.2 ∧ a.2.2 < 2 ^ (2 * a.1) ∧ a.2.2.Coprime a.2.1)

private theorem keyModulusNumeric_polyTime :
    ComputableInPolyTime keyModulusNumeric (encProd encUnary (encProd encNat encNat)) encBool := by
  have ha := id' (encIn := encProd encUnary (encProd encNat encNat))
  have ht := ha.fst'
  have hQ := ha.snd'.fst'
  have hN := ha.snd'.snd'
  have hodd := (binary_mod' hN (const 2)).decide_eq' (const 1)
  have hstar := binary_two_pow.comp (unary_sub' (unary_mul' (const 2) ht) (const 2))
  have hstart := binary_le' hstar hN
  have hend := binary_lt' hN (binary_two_pow.comp (unary_mul' (const 2) ht))
  have hcop := (binary_gcd' hN hQ).decide_eq' (const 1)
  refine (bool_and' hodd (bool_and' hstart (bool_and' hend hcop))).of_enc_eq
    (fun a => congrArg encBool ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Nat.odd_iff, Nat.Coprime,
    keyModulusNumeric, Nstar]

private theorem decide_eq_decide (P : Prop) (d e : Decidable P) :
    @decide P d = @decide P e :=
  congrArg (fun d' => @decide P d') (Subsingleton.elim d e)

private theorem keyModulusNumeric_eq (π : SE.TransitionParams) (N : ℕ) :
    decide (SE.IsKeyModulus π N) = keyModulusNumeric (π.t, π.Q, N) :=
  decide_eq_decide (SE.IsKeyModulus π N) (SE.instDecidableIsKeyModulus π N) (by
    unfold SE.IsKeyModulus
    infer_instance)

private theorem keyModulusAt_polyTime {p : ℕ → SE.SchemeParams}
    (ht : ComputableInPolyTime (fun v => (p v).t) encUnary encUnary)
    (hQ : ComputableInPolyTime (fun v => (p v).Q) encUnary encNat) :
    ComputableInPolyTime (fun a : ℕ × ℕ => decide (SE.IsKeyModulus
      (p a.1).toTransitionParams a.2)) (encProd encUnary encNat) encBool := by
  have hv := fst encUnary encNat
  refine (keyModulusNumeric_polyTime.comp
    ((ht.comp hv).prod ((hQ.comp hv).prod (snd encUnary encNat)))).of_enc_eq
    (fun a => congrArg encBool (keyModulusNumeric_eq (p a.1).toTransitionParams a.2))

/-- The parser checks the binary modulus against the exact short-exponent key predicate. -/
theorem keyModulus_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ => decide (SE.IsKeyModulus
      (SE.params a.1).toTransitionParams a.2)) (encProd encUnary encNat) encBool := by
  have h := (keyModulusAt_polyTime (p := SE.paramsAtV) paramT_unary paramQ_binary).comp
    ((Efficiency.unary_logLam.comp (fst encUnary encNat)).prod (snd encUnary encNat))
  exact h.of_enc_eq fun a => by
    simp only [Function.comp_apply, SE.params]
    rfl

/-- The flag and exact-width guard used in both short-exponent key parsers. -/
theorem ordinaryKeyHeader_polyTime {α : Type} {enc : α ↪ List Bool}
    {width : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (hs : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => SE.ordinaryKeyHeader (width a) (word a)) enc encBool := by
  have hflag := (headD (encA := encBool) (encL := encBits) false).comp hs
  have hlen := length_bits_comp (bitsTakeWithInput hs (unary_add' hw (const 1)))
  refine (bool_and' hflag (beq hlen hw)).of_enc_eq (fun a => ?_)
  rfl

private theorem readSecretKey_eq (π : SE.TransitionParams) (word : List Bool) :
    SE.readSecretKey π word =
      if SE.ordinaryKeyHeader (1 + 4 * π.t + π.ell) word then
        let fields := word.drop 1
        let N := natOfBits (fields.take (4 * π.t))
        if decide (SE.IsKeyModulus π N) = true then
          some (N, natOfBits (fields.drop (4 * π.t)))
        else none
      else none := by
  unfold SE.readSecretKey
  by_cases hh : SE.ordinaryKeyHeader (1 + 4 * π.t + π.ell) word = true
  · by_cases hm : SE.IsKeyModulus π (natOfBits ((word.drop 1).take (4 * π.t)))
    · simp only [hh, ite_true, hm, decide_true]
    · simp only [hh, ite_true, hm, decide_false, Bool.false_eq_true, ite_false]
  · simp only [hh, Bool.false_eq_true, ite_false]

/-- The secret-key parser reads two fixed fields, subject to the exact width and modulus
checks. -/
theorem readSecretKey_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool =>
      SE.readSecretKey (SE.params a.1).toTransitionParams a.2)
      (encProd encUnary encBits) (encOption (encProd encNat encNat)) := by
  have hlam := fst encUnary encBits
  have hs := snd encUnary encBits
  have hw := width4_at_lambda.comp hlam
  have he := paramEll_unary.comp (Efficiency.unary_logLam.comp hlam)
  have hheader := ordinaryKeyHeader_polyTime (unary_add' (unary_add' (const 1) hw) he) hs
  have hfields := bitsDropWithInput hs (const 1)
  have hN := Main.natOfBits_polyTime.comp (bitsTakeWithInput hfields hw)
  have hx := Main.natOfBits_polyTime.comp (bitsDropWithInput hfields hw)
  have hvalid := keyModulus_polyTime.comp (hlam.prod hN)
  have hsome := (optionSome (encProd encNat encNat)).comp (hN.prod hx)
  refine (hheader.ite (hvalid.ite hsome (const none)) (const none)).of_enc_eq
    (fun a => congrArg (encOption (encProd encNat encNat)) ?_)
  simp only [Function.comp_apply, readSecretKey_eq, SE.params]
  rfl

/-- Polynomial-time decoder for a single encoded pair. The power is computed modulo
the square of the modulus, as in Part I's laneBit_polyTime. -/
theorem bitX_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × SE.Pair => SE.bitX a.1 a.2.1 a.2.2)
      (encProd encNat (encProd encNat SE.encSEPair)) encBool := by
  have ha := id' (encIn := encProd encNat (encProd encNat SE.encSEPair))
  have hN := ha.fst'
  have hx := ha.snd'.fst'
  have hl := ha.snd'.snd'.fst'
  have hr := ha.snd'.snd'.snd'
  have hn := binary_mul' hN hN
  have hu := bool_and' (bool_and' (binary_lt' hl hn) (binary_lt' hr hn))
    (bool_and' ((binary_gcd' hl hn).decide_eq' (const 1)) ((binary_gcd' hr hn).decide_eq' (const 1)))
  have hi := SEInfraAlt.inverseResidue_polyTime.comp (hN.prod hl)
  have hy := binary_mod' (binary_mul' hr (computableInPolyTime_powMod hn hi hx)) hn
  have hlo := binary_add' (const 1) (binary_mul' hN (binary_div' (binary_add' hN (const 3)) (const 4)))
  have hhi := binary_add' (const 1) (binary_mul' hN (binary_div' (binary_mul' (const 3) hN) (const 4)))
  refine (hu.ite (bool_and' (binary_le' hlo hy) (binary_le' hy hhi)) (const false)).of_enc_eq
    (fun a => congrArg encBool ?_)
  rcases a with ⟨N, x, c⟩
  simp only [SE.bitX, Function.comp_apply, pow_two, Bool.and_eq_true, decide_eq_true_eq,
    SE.PairUnit, SE.PairInRange, Nat.Coprime]
  split
  · rename_i h
    have hn : N * N ≠ 0 := Nat.ne_zero_of_lt h.1.1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, powMod_of_ne_zero hn, SE.pairCore,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast, Nat.mul_mod_mod, pow_two]
  · rfl

/-- Read one short-exponent pair with the Part I little-endian codec. -/
theorem pairOfWord_polyTime {α : Type} {enc : α ↪ List Bool}
    {t : α → ℕ} {word : α → List Bool}
    (ht : ComputableInPolyTime t enc encUnary) (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => SE.pairOfWord (t a) (word a)) enc SE.encSEPair := by
  have h := unary_mul' (const 4) ht
  exact (Main.natOfBits_polyTime.comp (bitsTakeWithInput hw h)).prod
    (Main.natOfBits_polyTime.comp (bitsTakeWithInput (bitsDropWithInput hw h) h))

/-- Read the fixed blocks from the leading word. All block dimensions are unary. -/
theorem readPairArray_polyTime :
    ComputableInPolyTime (fun a : ℕ × ℕ × List Bool => SE.readPairArray a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encList SE.encSEPair) := by
  let e := encProd encUnary (encProd encUnary encBits)
  have ha := id' (encIn := e)
  have hi := id' (encIn := encProd e encUnary)
  have ht := hi.fst'.fst'
  have hidx := unary_mul' (unary_mul' (const 8) ht) hi.snd'
  apply mapWithInput (range.comp ha.snd'.fst')
  exact pairOfWord_polyTime ht (bitsDropWithInput hi.fst'.snd'.snd' hidx)

end LevelledHE.Lib.SECircuit

end
