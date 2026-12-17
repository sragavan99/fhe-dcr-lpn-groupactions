module

public import LevelledHE.Defs.SE.Cycle
public import LevelledHE.Lib.SEPairsAlt.SmoothCover
import LevelledHE.Lib.Main.FormatTime
import LevelledHE.Sanity.Levelled
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

@[expose] public section

namespace LevelledHE.Lib.SEPairsAlt

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev SmoothAdvice := ℕ × ℕ × List ℕ

private def encAdvice : SmoothAdvice ↪ List Bool :=
  encProd encUnary (encProd encNat (encList encNat))

private abbrev ScanInput := SmoothAdvice × ℕ

private def gcdCandidate (n a m j : ℕ) : ℕ :=
  Nat.gcd (powMod n a (2 ^ j * m) + n - 1) n

private def candidates (input : ScanInput) : List ℕ :=
  input.1.2.2.flatMap fun base =>
    (List.range input.1.1).map (gcdCandidate input.2 base input.1.2.1)

private def scan (input : ScanInput) : ℕ :=
  ((candidates input).find? fun d => decide (1 < d) && decide (d < input.2)).getD 0

private theorem candidates_polyTime :
    ComputableInPolyTime candidates (encProd encAdvice encNat) (encList encNat) := by
  let e := encProd encAdvice encNat
  let withBase := encProd e encNat
  let withLevel := encProd withBase encUnary
  have hinput := id' (encIn := e)
  have hbase := id' (encIn := withBase)
  have hlevel := id' (encIn := withLevel)
  have ht : ComputableInPolyTime (fun input : ScanInput => input.1.1) e encUnary :=
    (fst encUnary (encProd encNat (encList encNat))).comp hinput.fst'
  have hbases : ComputableInPolyTime (fun input : ScanInput => input.1.2.2) e (encList encNat) :=
    (snd encNat (encList encNat)).comp ((snd encUnary (encProd encNat (encList encNat))).comp
      hinput.fst')
  have hm : ComputableInPolyTime (fun input : ScanInput => input.1.2.1) e encNat :=
    (fst encNat (encList encNat)).comp ((snd encUnary (encProd encNat (encList encNat))).comp
      hinput.fst')
  have hn := hlevel.fst'.fst'.snd'
  have hpow := computableInPolyTime_powMod hn hlevel.fst'.snd'
    (binary_mul' (binary_pow' (const 2) hlevel.snd') (hm.comp hlevel.fst'.fst'))
  have hc := binary_gcd' (binary_sub' (binary_add' hpow hn) (const 1)) hn
  exact flatMapWithInput hbases (mapWithInput (range.comp (ht.comp hbase.fst')) hc)

private theorem scan_polyTime : ComputableInPolyTime scan (encProd encAdvice encNat) encNat := by
  let e := encProd encAdvice encNat
  have h := id' (encIn := encProd e encNat)
  exact optionGetDWithInput
    (findWithInput candidates_polyTime
      (bool_and' (binary_lt' (const 1) h.snd') (binary_lt' h.snd' h.fst'.snd')))
    (const 0)

private theorem scan_proper {t m n : ℕ} {bases : List ℕ} (hn : n ≠ 0)
    (hsplit : ∃ a ∈ bases, BaseSplits t n m a) :
    ProperFactor n (scan ((t, m, bases), n)) := by
  let input : ScanInput := ((t, m, bases), n)
  let good (d : ℕ) : Bool := decide (1 < d) && decide (d < n)
  obtain ⟨a, ha, j, hj, hd⟩ := hsplit
  have hmem : gcdCandidate n a m j ∈ candidates input :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
  have heq : gcdCandidate n a m j = factorAtPower n a (2 ^ j * m) := by
    rw [gcdCandidate, factorAtPower, powMod_of_ne_zero hn]
  have hgood : good (gcdCandidate n a m j) := by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, heq]
    exact ⟨hd.1, hd.2.1⟩
  cases hfind : (candidates input).find? good with
  | none => exact ((List.find?_eq_none.mp hfind) _ hmem hgood).elim
  | some d =>
    have hdgood := List.find?_some hfind
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hdgood
    have hdmem := List.mem_of_find?_eq_some hfind
    change d ∈ bases.flatMap (fun a => (List.range t).map (gcdCandidate n a m)) at hdmem
    obtain ⟨a', _, hdmem'⟩ := List.mem_flatMap.mp hdmem
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hdmem'
    change ProperFactor n (((candidates input).find? good).getD 0)
    rw [hfind, Option.getD_some]
    exact ⟨hdgood.1, hdgood.2, Nat.gcd_dvd_right _ _⟩

private def scanWords (input : SmoothAdvice × List Bool) : List Bool :=
  writeBits (4 * input.1.1) (scan (input.1, natOfBits input.2))

private theorem scanWords_polyTime :
    ComputableInPolyTime scanWords (encProd encAdvice encBits) encBits := by
  have advice := fst encAdvice encBits
  have ht := (fst encUnary (encProd encNat (encList encNat))).comp advice
  have hn := Main.natOfBits_polyTime.comp (snd encAdvice encBits)
  exact Main.writeBits_polyTime (unary_mul' (const 4) ht) (scan_polyTime.comp (advice.prod hn))

private theorem exists_scanCircuits :
    ∃ (C : (a : SmoothAdvice) → SE.ModulusFactoringCircuit a.1) (p : Polynomial ℕ),
      (∀ a, (C a).size ≤ p.eval (encAdvice a).length) ∧
      ∀ a N, N < 2 ^ (4 * a.1) →
        ProperFactor N (scan (a, N)) →
        ProperFactor N (SE.factoringCircuitFactors a.1 (C a) N).1 := by
  have ht : ComputableInPolyTime (fun a : SmoothAdvice => a.1) encAdvice encUnary :=
    fst encUnary (encProd encNat (encList encNat))
  have hw := unary_mul' (const 4) ht
  obtain ⟨C, p, _, hsize, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    hw hw scanWords_polyTime (fun a _ _ => Sanity.Levelled.length_writeBits (4 * a.1) _)
  refine ⟨C, p, hsize, fun a N hN hd => ?_⟩
  let x := BitString.ofList (4 * a.1) (writeBits (4 * a.1) N)
  have hx : List.ofFn x = writeBits (4 * a.1) N := by
    dsimp only [x]
    rw [BitString.ofFn_ofList_eq_take, List.take_left' (Sanity.Levelled.length_writeBits _ _)]
  have h := heval a (List.ofFn x) (by simp)
  rw [evalCircuitOutputs_code, scanWords, hx, Sanity.Levelled.natOfBits_writeBits hN] at h
  change ProperFactor N (natOfBits (List.ofFn ((C a).eval Boolean.interpretation x)))
  rw [h, Sanity.Levelled.natOfBits_writeBits (hd.2.1.trans hN)]
  exact hd

open Polynomial in
private theorem advice_bound (B : Polynomial ℕ) :
    ∃ A : Polynomial ℕ, ∀ t
      (bases : Fin (16 * (2 * t + 1)) → Fin (2 ^ (4 * t))),
      (encAdvice (t, smoothOddExponent (B.eval t) t, List.ofFn fun i => (bases i).val)).length ≤
        A.eval t := by
  refine ⟨2 * X + 1 + (2 * (X * B * (B + 1) + 1) + 1) +
    16 * (2 * X + 1) * (2 * (4 * X) + 1), ?_⟩
  intro t bases
  let words := List.ofFn fun i => (bases i).val
  have hm := length_encNat_le_of_lt_two_pow (smoothOddExponent_lt_pow (B.eval t) t)
  have hwords : (encList encNat words).length ≤ 16 * (2 * t + 1) * (2 * (4 * t) + 1) := by
    have h := length_encList_le encNat words (b := 4 * t) fun n hn => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
      exact length_encNat_le_of_lt_two_pow (bases i).isLt
    simpa only [words, List.length_ofFn] using h
  change (encAdvice (t, smoothOddExponent (B.eval t) t, words)).length ≤ _
  simp only [encAdvice, length_encProd, encUnary_apply, List.length_replicate,
    eval_add, eval_mul, eval_one, eval_ofNat, eval_X]
  omega

/-- A nonuniform factor circuit succeeds on every distinct odd semiprime in the given
range with the stated smoothness bound. The compiler takes the hitting list and exponent
as parameters. Its live input consists only of the modulus. -/
theorem exists_smooth_factoringCircuits (B : Polynomial ℕ) :
    ∃ size : Polynomial ℕ, ∀ t, ∃ F : SE.ModulusFactoringCircuit t,
      4 * t + F.size ≤ size.eval t ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 →
        p < 2 ^ t → q < 2 ^ t →
        (∀ r, r.Prime → r ∣ p - 1 → r ≤ B.eval t) →
        (∀ r, r.Prime → r ∣ q - 1 → r ≤ B.eval t) →
        let d := (SE.factoringCircuitFactors t F (p * q)).1
        1 < d ∧ d < p * q ∧ d ∣ p * q := by
  obtain ⟨C, P, hsize, hscan⟩ := exists_scanCircuits
  obtain ⟨A, hA⟩ := advice_bound B
  refine ⟨4 * Polynomial.X + P.comp A, fun t => ?_⟩
  obtain ⟨bases, hbases⟩ := exists_smooth_bases (B.eval t) t
  let advice : SmoothAdvice := (t, smoothOddExponent (B.eval t) t, List.ofFn fun i => (bases i).val)
  refine ⟨C advice, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_comp]
    exact Nat.add_le_add_left ((hsize advice).trans (Polynomial.eval_mono P (hA t bases))) _
  · intro p q hp hq hpq hp2 hq2 hpt hqt hpm hqm
    have hN : p * q < 2 ^ (4 * t) := calc
      _ < 2 ^ (t + t) := by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hpt hqt
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    refine hscan advice (p * q) hN (scan_proper (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) ?_)
    obtain ⟨i, hi⟩ := hbases p q hp hq hpq hp2 hq2 hpt hqt hpm hqm
    exact ⟨(bases i).val, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

end LevelledHE.Lib.SEPairsAlt

end
