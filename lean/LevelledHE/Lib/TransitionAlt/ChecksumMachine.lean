module

public import LevelledHE.Defs.Transition
public import LevelledHE.Lib.EfficiencyAlt.DecMachineInverse
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.PolyTime

/-! Natural-number algorithms for the checksum and table entries. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.EfficiencyAlt

private theorem findRange_getD_eq_find {p : ℕ → Prop} [DecidablePred p]
    [Decidable (∃ i, p i)] (test : ℕ → Bool) (n d : ℕ)
    (ht : ∀ i < n, test i = true ↔ p i) (hb : ∀ i, p i → i < n) :
    ((List.range n).find? test).getD d = if h : ∃ i, p i then Nat.find h else d := by
  split
  · rename_i h
    have hm := Nat.find_spec h
    have hf : (List.range n).find? test = some (Nat.find h) := by
      rw [List.find?_range_eq_some]
      refine ⟨(ht _ (hb _ hm)).mpr hm, List.mem_range.mpr (hb _ hm), ?_⟩
      intro j hj
      have hjn := hj.trans (hb _ hm)
      have hn : test j ≠ true := fun hjt =>
        (Nat.not_lt_of_ge (Nat.find_min' h ((ht _ hjn).mp hjt))) hj
      cases hb : test j <;> simp_all
    simp [hf]
  · rename_i h
    have hf : (List.range n).find? test = none := List.find?_eq_none.mpr fun i hi hit =>
      h ⟨i, (ht i (List.mem_range.mp hi)).mp hit⟩
    simp [hf]

/-- Check that the positive candidate has exact multiplicative order `P - 1`. -/
def generatorTest (P g : ℕ) : Bool :=
  decide (0 < g) && decide (powMod P g (P - 1) = 1 % P) &&
    ((List.range (P - 1)).all fun i => decide (i = 0) || decide (powMod P g i ≠ 1 % P))

private theorem powMod_eq_zmod_val {m x e : ℕ} (hm : 0 < m) :
    powMod m x e = ((x : ZMod m) ^ e).val := by
  rw [powMod_of_ne_zero hm.ne', ← Nat.cast_pow, ZMod.val_natCast]

private theorem generatorTest_eq_true {P g : ℕ} (hg : g < P) :
    generatorTest P g = true ↔ 0 < g ∧ g < P ∧ orderOf (g : ZMod P) = P - 1 := by
  by_cases hP : 1 < P
  · let : NeZero P := ⟨by omega⟩
    have hpow (n : ℕ) : powMod P g n = 1 % P ↔ (g : ZMod P) ^ n = 1 := by
      rw [powMod_eq_zmod_val (by omega : 0 < P), ← ZMod.val_natCast P 1, Nat.cast_one]
      exact (ZMod.val_injective P).eq_iff
    rw [generatorTest, orderOf_eq_iff (by omega : 0 < P - 1)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, hpow, hg, true_and, ne_eq, and_assoc]
    constructor
    · rintro ⟨h0, h1, h⟩
      exact ⟨h0, h1, fun n hn hn0 => (h n hn).resolve_left (Nat.ne_of_gt hn0)⟩
    · rintro ⟨h0, h1, h⟩
      exact ⟨h0, h1, fun n hn => (eq_or_ne n 0).imp id (fun hn0 => h n hn (Nat.pos_of_ne_zero hn0))⟩
  · have he : g = 0 := by omega
    simp [generatorTest, he]

/-- Exhaustive search by increasing candidate gives the designated generator. -/
def leastGeneratorNat (P : ℕ) : ℕ :=
  ((List.range P).find? (generatorTest P)).getD 1

theorem leastGeneratorNat_eq (P : ℕ) : leastGeneratorNat P = leastGenerator P := by
  classical
  unfold leastGeneratorNat leastGenerator
  exact findRange_getD_eq_find _ _ _ (fun _ hg => generatorTest_eq_true hg) fun _ h => h.2.1

private theorem generatorTest_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ => generatorTest q.1 q.2)
      (encProd encUnary encNat) encBool := by
  have hlist : ComputableInPolyTime (fun q : ℕ × ℕ => List.range (q.1 - 1))
      (encProd encUnary encNat) (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hpow : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      powMod q.1.1 q.1.2 q.2) (encProd (encProd encUnary encNat) encNat) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  have hmod : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 1 % q.1.1)
      (encProd (encProd encUnary encNat) encNat) encNat := by polytime
  have hneq := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hpow hmod)
  have hzero : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (q.2 = 0))
      (encProd (encProd encUnary encNat) encNat) encBool := by polytime
  have htail : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      decide (q.2 = 0) || decide (powMod q.1.1 q.1.2 q.2 ≠ 1 % q.1.1))
      (encProd (encProd encUnary encNat) encNat) encBool := by
    simpa only [Function.comp_def, decide_not] using
      ComputableInPolyTime.bool_or' hzero hneq
  have hall := ComputableInPolyTime.allWithInput
    (test := fun q e => decide (e = 0) || decide (powMod q.1 q.2 e ≠ 1 % q.1)) hlist htail
  have hpowFirst : ComputableInPolyTime (fun q : ℕ × ℕ => powMod q.1 q.2 (q.1 - 1))
      (encProd encUnary encNat) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  have hfirst : ComputableInPolyTime (fun q : ℕ × ℕ =>
      decide (0 < q.2) && decide (powMod q.1 q.2 (q.1 - 1) = 1 % q.1))
      (encProd encUnary encNat) encBool := by polytime
  exact ComputableInPolyTime.bool_and' hfirst hall

@[fun_prop]
theorem leastGeneratorNat_polytime : ComputableInPolyTime leastGeneratorNat encUnary encNat := by
  have hfind := ComputableInPolyTime.findWithInput ComputableInPolyTime.range_binary
    generatorTest_polytime
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 1)

/-- Exhaustive discrete logarithm for the short checksum primes. -/
def dlogNat (P x : ℕ) : ℕ :=
  if x % P = 0 then 0 else
    ((List.range (P - 1)).find? fun e => powMod P (leastGeneratorNat P) e == x % P).getD 0

theorem dlogNat_eq (P x : ℕ) : dlogNat P x = dlog P x := by
  classical
  unfold dlogNat dlog
  by_cases h : P ∣ x
  · rw [ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp h)]
    simp [h]
  · rw [ite_eq_right (fun h' => h (Nat.dvd_iff_mod_eq_zero.mpr h'))]
    by_cases hP : 0 < P
    · let : NeZero P := ⟨hP.ne'⟩
      apply findRange_getD_eq_find
      · intro e he
        rw [beq_iff_eq, powMod_eq_zmod_val hP, leastGeneratorNat_eq]
        simp only [he, h, true_and, not_false_eq_true, and_true]
        simpa only [ZMod.val_natCast] using (ZMod.val_injective P).eq_iff
          (a := (leastGenerator P : ZMod P) ^ e) (b := (x : ZMod P))
      · exact fun _ he => he.1
    · have he : P = 0 := by omega
      subst P
      simp

@[fun_prop]
theorem dlogNat_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ => dlogNat q.1 q.2) (encProd encUnary encNat) encNat := by
  have hlist : ComputableInPolyTime (fun q : ℕ × ℕ => List.range (q.1 - 1))
      (encProd encUnary encNat) (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hpow : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      powMod q.1.1 (leastGeneratorNat q.1.1) q.2)
      (encProd (encProd encUnary encNat) encNat) encNat :=
    computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)
  have hmod : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 % q.1.1)
      (encProd (encProd encUnary encNat) encNat) encNat := by polytime
  have htest : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      powMod q.1.1 (leastGeneratorNat q.1.1) q.2 == q.1.2 % q.1.1)
      (encProd (encProd encUnary encNat) encNat) encBool :=
    ComputableInPolyTime.beq hpow hmod
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun q e => powMod q.1 (leastGeneratorNat q.1) e == q.2 % q.1) hlist htest
  have hdefault := ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  have hz : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 % q.1 = 0))
      (encProd encUnary encNat) encBool := by polytime
  simpa only [dlogNat, decide_eq_true_eq] using
    ComputableInPolyTime.ite hz (ComputableInPolyTime.const 0) hdefault

/-- Test the proposed lift against every prime in the supplied list. -/
def representativeTest (primes : List ℕ) (N c h : ℕ) : Bool :=
  primes.all fun P => decide ((c + h * N ^ 2) % P ≠ 0)

/-- Search offsets through the length of the prime list, defaulting to the original input. -/
def representativeNat (primes : List ℕ) (N c : ℕ) : ℕ :=
  let count := primes.length + 1
  let h := (List.range count).findIdx (representativeTest primes N c)
  c + (if h < count then h else 0) * N ^ 2

theorem representativeNat_eq {primes : List ℕ} (hprimes : primes.Nodup) (N c : ℕ) :
    representativeNat primes N c = representative primes.toFinset N c := by
  classical
  have htest : representativeTest primes N c =
      (fun h => decide (∀ P ∈ primes.toFinset, ¬ P ∣ c + h * N ^ 2)) := by
    funext h
    apply Bool.eq_iff_iff.mpr
    simp [representativeTest, List.all_eq_true, Nat.dvd_iff_mod_eq_zero]
  simp only [representativeNat, representative, representativeOffset, representativeSearch,
    List.toFinset_card_of_nodup hprimes, htest]
  split <;> rfl

@[fun_prop]
theorem representativeNat_polytime :
    ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ => representativeNat q.1 q.2.1 q.2.2)
      (encProd (encList encNat) (encProd encNat encNat)) encNat := by
  let ei := encProd (encList encNat) (encProd encNat encNat)
  let testInput := encProd ei encNat
  have hlength : ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ => q.1.length) ei encUnary :=
    ComputableInPolyTime.length_list' (ComputableInPolyTime.fst (encList encNat) (encProd encNat encNat))
  have hcount : ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ => q.1.length + 1) ei encUnary :=
    ComputableInDegree.unary_succ.computableInPolyTime.comp hlength
  have hrange := ComputableInPolyTime.range_binary.comp hcount
  have hlist : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => q.1.1)
      testInput (encList encNat) := ComputableInPolyTime.id'.fst'.fst'
  have hdiv : ComputableInPolyTime (fun q : ((List ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      decide ((q.1.1.2.2 + q.1.2 * q.1.1.2.1 ^ 2) % q.2 ≠ 0))
      (encProd testInput encNat) encBool := by polytime [testInput, ei]
  have htest : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ =>
      representativeTest q.1.1 q.1.2.1 q.1.2.2 q.2) testInput encBool :=
    ComputableInPolyTime.allWithInput hlist hdiv
  let offset (q : List ℕ × ℕ × ℕ) :=
    (List.range (q.1.length + 1)).findIdx (representativeTest q.1 q.2.1 q.2.2)
  have hoffset : ComputableInPolyTime offset ei encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.findIdxWithInput hrange htest)
  have hcountBin := ComputableInPolyTime.unary_to_binary.comp hcount
  change ComputableInPolyTime (fun q => q.2.2 +
    (if offset q < q.1.length + 1 then offset q else 0) * q.2.1 ^ 2) ei encNat
  polytime [ei]

private theorem dlog_congr_mod {P x y : ℕ} (h : x % P = y % P) :
    dlog P x = dlog P y := by
  have hxy : (x : ZMod P) = (y : ZMod P) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hd : P ∣ x ↔ P ∣ y := by simp only [Nat.dvd_iff_mod_eq_zero, h]
  unfold dlog
  simp only [hxy, hd]

/-- The argument of the discrete logarithm for one checksum weight. For modulus zero the
representative equals the input, so only the residue modulo `P` of the squaring is needed. -/
def checksumWeightNat (N c P i : ℕ) (primes : List ℕ) : ℕ :=
  let x := powMod (if N = 0 then P else N ^ 2) c (2 ^ i)
  dlogNat P (representativeNat primes N x)

theorem checksumWeightNat_eq (π : TransitionParams) (N c P : ℕ) (primes : List ℕ)
    (hP : 0 < P) (hprimes : primes.Nodup) (hset : primes.toFinset = π.P)
    (i : Fin (4 * π.t)) :
    checksumWeightNat N c P i primes = checksumWeights π N (c : ZMod (N ^ 2)) P i := by
  simp only [checksumWeightNat, checksumWeights, dlogNat_eq, representativeNat_eq hprimes, hset]
  by_cases hN : N = 0
  · apply dlog_congr_mod
    rw [squarings, ← Nat.cast_pow, ZMod.val_natCast]
    simp [representative, hN, powMod_of_ne_zero hP.ne']
  · rw [ite_eq_right hN, powMod_eq_zmod_val (pow_pos (Nat.pos_of_ne_zero hN) 2)]
    rfl

/-- The calculation is polynomial with the checksum prime and squaring index in unary. -/
@[fun_prop]
theorem checksumWeightNat_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × List ℕ =>
      checksumWeightNat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encProd encNat (encProd encNat (encProd encUnary (encProd encUnary (encList encNat))))) encNat := by
  let ei := encProd encNat (encProd encNat (encProd encUnary (encProd encUnary (encList encNat))))
  let x (q : ℕ × ℕ × ℕ × ℕ × List ℕ) := powMod (if q.1 = 0 then q.2.2.1 else q.1 ^ 2)
    q.2.1 (2 ^ q.2.2.2.1)
  have hx : ComputableInPolyTime x ei encNat := by
    apply computableInPolyTime_powMod
    · polytime [ei]
    · polytime [ei]
    · exact ComputableInPolyTime.binary_two_pow.comp (by polytime [ei])
  have hrep : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × List ℕ =>
      representativeNat q.2.2.2.2 q.1 (x q)) ei encNat := by polytime [ei]
  exact dlogNat_polytime.comp
    ((ComputableInPolyTime.id' (encIn := ei)).snd'.snd'.fst'.prod hrep)

/-- Inversion as used by `ZMod`, including nonunits and modulus zero. -/
def invNat (a m : ℕ) : ℕ :=
  if m = 0 then if a = 0 then 0 else 1
  else BinaryGcd.modInv (a % m) m

theorem invNat_eq (a m : ℕ) : invNat a m = ((a : ZMod m)⁻¹).val := by
  cases m with
  | zero =>
    change (if a = 0 then 0 else 1) = (Int.sign (a : ℤ)).natAbs
    cases a <;> rfl
  | succ m => simpa only [invNat, Nat.succ_ne_zero, ite_false] using
      modInv_mod_eq_zmod_inv_val a (Nat.succ_pos m)

@[fun_prop]
theorem invNat_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ => invNat q.1 q.2) (encProd encNat encNat) encNat := by
  have hm : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = 0))
      (encProd encNat encNat) encBool := by polytime
  have ha : ComputableInPolyTime (fun q : ℕ × ℕ => if q.1 = 0 then 0 else 1)
      (encProd encNat encNat) encNat := by polytime
  have hi := ComputableInPolyTime.binary_modInv'
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 % q.2)
      (encProd encNat encNat) encNat) (ComputableInPolyTime.snd encNat encNat)
  simpa only [invNat, decide_eq_true_eq] using ComputableInPolyTime.ite hm ha hi

private theorem val_mul_invNat (x a m : ℕ) :
    (((x : ZMod m) * (a : ZMod m)⁻¹).val) = (x * invNat a m) % m := by
  rw [ZMod.val_mul, ZMod.val_natCast, ← invNat_eq, Nat.mod_mul_mod]

/-- Compute one CRT table entry using binary modular arithmetic. -/
def tabNat (Q N P s : ℕ) : ℕ :=
  let x := powMod P (leastGeneratorNat P) s
  (((x * invNat (Q / P) P) % P) * invNat P (N ^ 2)) % (N ^ 2)

theorem tabNat_eq (π : TransitionParams) (N P s : ℕ) (hP : 0 < P) :
    tabNat π.Q N P s = tab π N P s := by
  let : NeZero P := ⟨hP.ne'⟩
  rw [tab, val_mul_invNat, ← ZMod.natCast_zmod_val ((leastGenerator P : ZMod P) ^ s), val_mul_invNat]
  simp only [tabNat, leastGeneratorNat_eq, powMod_eq_zmod_val hP]

@[fun_prop]
theorem tabNat_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ =>
      tabNat q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encNat (encProd encUnary encNat))) encNat := by
  let ei := encProd encNat (encProd encNat (encProd encUnary encNat))
  let x (q : ℕ × ℕ × ℕ × ℕ) := powMod q.2.2.1 (leastGeneratorNat q.2.2.1) q.2.2.2
  have hx : ComputableInPolyTime x ei encNat :=
    computableInPolyTime_powMod (by polytime [ei]) (by polytime [ei]) (by polytime [ei])
  have hi : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ =>
      invNat (q.1 / q.2.2.1) q.2.2.1) ei encNat := by polytime [ei]
  have hj : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ =>
      invNat q.2.2.1 (q.2.1 ^ 2)) ei encNat := by polytime [ei]
  change ComputableInPolyTime (fun q =>
    (((x q * invNat (q.1 / q.2.2.1) q.2.2.1) % q.2.2.1) * invNat q.2.2.1 (q.2.1 ^ 2)) %
      (q.2.1 ^ 2)) ei encNat
  polytime [ei]

/-- Tabulate the checksum weights for each row. The unary cap bounds the row count. -/
def checksumWeightsNat (cap t N c P : ℕ) (primes : List ℕ) : List ℕ :=
  (List.range (min cap (4 * t))).map fun i => checksumWeightNat N c P i primes

theorem checksumWeightsNat_getD_eq (π : TransitionParams) (cap N c P : ℕ) (primes : List ℕ)
    (ht : 4 * π.t ≤ cap) (hP : 0 < P) (hprimes : primes.Nodup) (hset : primes.toFinset = π.P)
    (i : Fin (4 * π.t)) :
    (checksumWeightsNat cap π.t N c P primes).getD (i : ℕ) 0 =
      checksumWeights π N (c : ZMod (N ^ 2)) P i := by
  rw [checksumWeightsNat, min_eq_right ht, List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using i.isLt),
    List.getElem_map, List.getElem_range]
  exact checksumWeightNat_eq π N c P primes hP hprimes hset i

@[fun_prop]
theorem checksumWeightsNat_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ =>
      checksumWeightsNat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encProd encUnary (encList encNat))))))
      (encList encNat) := by
  let ei := encProd encUnary (encProd encNat (encProd encNat (encProd encNat (encProd encUnary (encList encNat)))))
  have hcap : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ => q.1) ei encUnary :=
    ComputableInPolyTime.id'.fst'
  have hwidth : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ => 4 * q.2.1) ei encNat := by
    polytime [ei]
  have hrange := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.binary_min_unary' hcap hwidth)
  have hpr : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) × ℕ =>
    (q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, q.2, q.1.2.2.2.2.2)) (encProd ei encUnary)
    (encProd encNat (encProd encNat (encProd encUnary (encProd encUnary (encList encNat))))) := by
      polytime [ei]
  exact ComputableInPolyTime.mapWithInput hrange (checksumWeightNat_polytime.comp hpr)

end LevelledHE.Lib.TransitionAlt

end
