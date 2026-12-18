module

public import LevelledHE.Defs.SE.SlotMachines
import LevelledHE.Lib.Arith.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open MvPolynomial
open TransitionAlt

/-- A binary modular inverse for the total SE pair operations. -/
theorem inverseResidue_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => SE.inverseResidue p.1 p.2)
      (encProd encNat encNat) encNat := by
  have hN := fst encNat encNat
  have hc := snd encNat encNat
  have hN2 := binary_mul' hN hN
  have hcop := decide_eq' (binary_gcd' hc hN2) (const 1)
  exact (hcop.ite (invNat_polytime.comp (hc.prod hN2)) (const 0)).of_enc_eq
      (fun p => by simp only [SE.inverseResidue, pow_two, Nat.Coprime,
        Function.comp_apply, decide_eq_true_eq])

private def readPowerArgs (Q N : ℕ) (c : SE.Pair) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then (c.2, Q) else (SE.inverseResidue N c.1, Q * 2 ^ (j - 1))

private theorem readBase_eq_pow (π : SE.TransitionParams) (N : ℕ) (c : SE.Pair)
    (j : Fin (π.ell + 1)) :
    SE.readBase π N c j =
      ((readPowerArgs π.Q N c j).1 ^ (readPowerArgs π.Q N c j).2) % N ^ 2 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [SE.readBase, Fin.cases_zero, Fin.val_zero, readPowerArgs, ite_true,
      ← Nat.cast_pow, ZMod.val_natCast]
  · simp only [SE.readBase, Fin.cases_succ, Fin.val_succ, readPowerArgs,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, squarings,
      ← pow_mul, ← Nat.cast_pow, ZMod.val_natCast]

/-- One checksum coefficient, using the list form of Part I's representative search. At
modulus zero only the residue modulo the discrete-log prime is required. -/
@[no_expose] def seChecksumWeightNat (primes : List ℕ) (Q N : ℕ) (c : SE.Pair) (P j : ℕ) : ℕ :=
  let (base, exponent) := readPowerArgs Q N c j
  let value := powMod (if N = 0 then P else N ^ 2) base exponent
  dlogNat P (representativeNat primes N value)

private theorem dlogNat_congr {P x y : ℕ} (h : x % P = y % P) :
    dlogNat P x = dlogNat P y := by simp only [dlogNat, h]

/-- The natural-number kernel agrees with the frozen checksum on every typed input. -/
theorem seChecksumWeightNat_eq (π : SE.TransitionParams) (N : ℕ) (c : SE.Pair)
    (P : ℕ) (j : Fin (π.ell + 1)) {primes : List ℕ} (hn : primes.Nodup)
    (hs : primes.toFinset = π.P) :
    seChecksumWeightNat primes π.Q N c P j = SE.checksumWeights π N c P j := by
  simp only [seChecksumWeightNat, SE.checksumWeights, representativeNat_eq hn, hs,
    readBase_eq_pow]
  by_cases hN : N = 0
  · subst N
    simp only [ite_true, representative, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero, Nat.mod_zero]
    by_cases hP : P = 0
    · subst P
      simp [dlogNat]
    · apply dlogNat_congr
      rw [powMod_of_ne_zero hP, Nat.mod_mod]
  · rw [ite_eq_right hN, powMod_of_ne_zero (pow_ne_zero _ hN)]

/-- Polynomial time with the checksum prime and the bit position encoded in unary. -/
theorem seChecksumWeightNat_polyTime :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ × ℕ × SE.Pair × ℕ × ℕ =>
        seChecksumWeightNat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd (encList encNat) (encProd encNat (encProd encNat
        (encProd SE.encSEPair (encProd encUnary encUnary))))) encNat := by
  let e := encProd (encList encNat) (encProd encNat (encProd encNat
    (encProd SE.encSEPair (encProd encUnary encUnary))))
  have hp := id' (encIn := e)
  have hQ := hp.snd'.fst'
  have hN := hp.snd'.snd'.fst'
  have hc := hp.snd'.snd'.snd'.fst'
  have hP := hp.snd'.snd'.snd'.snd'.fst'
  have hj := hp.snd'.snd'.snd'.snd'.snd'
  have hzero := decide_eq' (unary_to_binary.comp hj) (const 0)
  have him := inverseResidue_polyTime.comp (hN.prod hc.fst')
  have hbase := hzero.ite hc.snd' him
  have hpow2 := binary_two_pow.comp (unary_sub' hj (const 1))
  have hpow := hzero.ite hQ (binary_mul' hQ hpow2)
  have hmod := (decide_eq' hN (const 0)).ite (unary_to_binary.comp hP) (binary_mul' hN hN)
  have hv := computableInPolyTime_powMod hmod hbase hpow
  have hrep := representativeNat_polytime.comp (hp.fst'.prod (hN.prod hv))
  refine (dlogNat_polytime.comp (hP.prod hrep)).of_enc_eq fun p => congrArg encNat ?_
  rcases p with ⟨primes, Q, N, c, P, j⟩
  by_cases h : j = 0 <;>
    simp [seChecksumWeightNat, readPowerArgs, h, pow_two]

/-- The signed constant coefficient of one lifted read, written with binary arithmetic. -/
def centeredReadCoeff (r w : ℕ) : ℤ :=
  if w % r ≤ r / 2 then (w % r : ℕ) else ((w % r : ℕ) : ℤ) - r

theorem centeredReadCoeff_eq (r w : ℕ) :
    centeredReadCoeff r w = (w : ZMod r).valMinAbs := by
  cases r with
  | zero => simp [centeredReadCoeff]; rfl
  | succ r => rw [centeredReadCoeff, ZMod.valMinAbs_def_pos, ZMod.val_natCast]

theorem centeredReadCoeff_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => centeredReadCoeff p.1 p.2)
      (encProd encNat encNat) encIntBin := by
  have hp := id' (encIn := encProd encNat encNat)
  have hr := hp.fst'
  have hm := binary_mod' hp.snd' hr
  have hcast := intBin_natCast.comp hm
  exact ((binary_le' hm (binary_div' hr (const 2))).ite hcast
    (intBin_sub' hcast (intBin_natCast.comp hr))).of_enc_eq
      (fun p => by simp [centeredReadCoeff])

/-- A linear coefficient given a raw checksum weight and raw lift coin. -/
def linearReadCoeff (r w coin : ℕ) : ℤ :=
  liftCoeff r (w % r) (coin % max r 1)

theorem linearReadCoeff_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => linearReadCoeff p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encIntBin := by
  have hp := id' (encIn := encProd encNat (encProd encNat encNat))
  have hr := hp.fst'
  have hw := binary_mod' hp.snd'.fst' hr
  have hc := binary_mod' hp.snd'.snd' (binary_max' hr (const 1))
  have hw' := intBin_natCast.comp hw
  exact ((binary_lt' hc hw).ite (intBin_sub' hw' (intBin_natCast.comp hr)) hw').of_enc_eq
    (fun p => by simp [linearReadCoeff, liftCoeff])

private theorem read_coeff_add {σ : Type} (m : σ →₀ ℕ) (p q : MvPolynomial σ ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  map_add (coeffAddMonoidHom m) p q

private theorem coeff_liftedRead_zero {π : SE.TransitionParams} (r : ℕ)
    (w : Fin (π.ell + 1) → ℕ) (coins : SE.ReadCoins π r) :
    (SE.liftedRead r w coins).coeff 0 = (w 0 : ZMod r).valMinAbs := by
  simp only [SE.liftedRead, read_coeff_add, coeff_zero_C, coeff_sum,
    coeff_C_mul, coeff_X, Finsupp.single_eq_zero, one_ne_zero, ite_false, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem coeff_liftedRead_single {π : SE.TransitionParams} (r : ℕ)
    (w : Fin (π.ell + 1) → ℕ) (coins : SE.ReadCoins π r) (i : SE.Var π) :
    (SE.liftedRead r w coins).coeff (Finsupp.single i 1) =
      liftCoeff r (w i.succ % r) (coins i).val := by
  simp only [SE.liftedRead, read_coeff_add, coeff_C,
    eq_comm (a := (0 : SE.Var π →₀ ℕ)), Finsupp.single_eq_zero,
    one_ne_zero, ite_false, zero_add, coeff_sum, coeff_C_mul, coeff_X,
    Finsupp.single_eq_single_iff]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

/-- The frozen read coefficients are the centered constant and the exponent-bit coefficients
in increasing bit order. -/
theorem readCoefficients_eq (π : SE.TransitionParams) (a : SE.ReadInput) (values : List ℕ) :
    SE.readCoefficients π a (SE.readCoinsOf π a.r values) =
      centeredReadCoeff a.r (SE.checksumWeights π a.N a.pair a.P 0) ::
        List.ofFn (fun i : SE.Var π =>
          linearReadCoeff a.r (SE.checksumWeights π a.N a.pair a.P i.succ)
            (values.getD i.val 0)) := by
  simp only [SE.readCoefficients, coeff_liftedRead_zero, coeff_liftedRead_single,
    centeredReadCoeff_eq, linearReadCoeff, SE.readCoinsOf]

end LevelledHE.Lib.SEInfraAlt

end
