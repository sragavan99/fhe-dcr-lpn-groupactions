module

public import LevelledHE.Lib.GInfraAlt.GateSparseOps
public import LevelledHE.Lib.GInfraAlt.GateSupport
public import LevelledHE.Lib.GRead.MultilinearEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-! # Reduced signed arithmetic and square-free power tables -/

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open G GRead Std Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- A storage cap for a polynomial supported on a grid dictionary with the given coefficient width. -/
def gateStorage (p : Grid) (width : ℕ) : ℕ :=
  p.J * (2 * (2 * p.b + width + 1) + 1)

theorem length_encSparse_le_gateStorage {R : Type} (enc : R ↪ List Bool)
    (p : Grid) (P : MultilinearPolynomial R) (hP : P.Bounded p.b p.g) {width : ℕ}
    (hwidth : ∀ e ∈ P.toList, (enc e.2).length ≤ width) :
    (encSparse enc P.toList).length ≤ gateStorage p width := by
  apply (length_encList_le (encProd encNat enc) P.toList (b := 2 * p.b + width + 1) ?_).trans
  · rw [gateStorage, TreeMap.length_toList]
    exact Nat.mul_le_mul_right _ (bounded_size_le_J p P hP)
  · intro e he
    obtain ⟨hm, _⟩ := bounded_iff.mp hP e.1 (mem_of_toList he)
    have hb : (encNat e.1).length ≤ p.b := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr hm
    have hc := hwidth e he
    rw [length_encProd]
    omega

/-- Coefficients lie in the standard representative interval for the positive modulus. -/
def ModCoeffs (m : ℕ) (P : MultilinearPolynomial ℤ) : Prop :=
  ∀ k, 0 ≤ P.getD k 0 ∧ P.getD k 0 < (m : ℤ)

/-- Coefficient reduction used by the predicate lift. -/
def modCoeff (m : ℕ) (a : ℤ) : ℤ := a % (m : ℤ)

theorem modCoeffs_empty {m : ℕ} (hm : 0 < m) :
    ModCoeffs m (∅ : MultilinearPolynomial ℤ) := by
  intro k
  simpa using hm

theorem modCoeffs_addTerm {m : ℕ} (hm : 0 < m) {P : MultilinearPolynomial ℤ}
    (hP : ModCoeffs m P) (k : ℕ) (a : ℤ) :
    ModCoeffs m (P.addTerm (modCoeff m) k a) := by
  intro i
  rw [getD_addTerm]
  split
  · exact ⟨Int.emod_nonneg _ (by exact_mod_cast hm.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hm)⟩
  · exact hP i

theorem modCoeffs_map {m : ℕ} (hm : 0 < m) {R : Type} [Zero R] (f : R → ℤ)
    (P : MultilinearPolynomial R) :
    ModCoeffs m (P.mapCoefficients (modCoeff m ∘ f)) := by
  intro k
  cases he : P[k]? with
  | none => simpa [TreeMap.getD_eq_getD_getElem?, getElem?_mapCoefficients, he] using hm
  | some a =>
    have h0 : 0 ≤ modCoeff m (f a) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have h1 : modCoeff m (f a) < (m : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    by_cases hz : modCoeff m (f a) = 0
    · simpa [TreeMap.getD_eq_getD_getElem?, getElem?_mapCoefficients, he, hz] using hm
    · simpa [TreeMap.getD_eq_getD_getElem?, getElem?_mapCoefficients, he, hz] using And.intro h0 h1

theorem modCoeffs_add {m : ℕ} (hm : 0 < m) {P Q : MultilinearPolynomial ℤ}
    (hP : ModCoeffs m P) :
    ModCoeffs m (P.add (modCoeff m) Q) := by
  rw [MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  exact foldl_preserves _ _ _ hP (fun e _ T hT => modCoeffs_addTerm hm hT e.1 e.2)

theorem modCoeffs_mul {m : ℕ} (hm : 0 < m) (P Q : MultilinearPolynomial ℤ) :
    ModCoeffs m (P.mul (modCoeff m) Q) := by
  rw [MultilinearPolynomial.mul, TreeMap.foldl_eq_foldl_toList]
  refine foldl_preserves _ _ _ (modCoeffs_empty hm) ?_
  intro a _ acc hacc
  rw [TreeMap.foldl_eq_foldl_toList]
  exact foldl_preserves _ _ _ hacc (fun e _ T hT => modCoeffs_addTerm hm hT _ _)

theorem modCoeffs_encLength {p : Grid} {P : MultilinearPolynomial ℤ} {d m width : ℕ}
    (hP : P.Bounded p.b d) (hd : d ≤ p.g) (hcoeff : ModCoeffs m P)
    (hw : m.size + 1 ≤ width) :
    (encSparse encIntBin P.toList).length ≤ gateStorage p width := by
  apply length_encSparse_le_gateStorage encIntBin p P (bounded_mono hP hd)
  intro e he
  obtain ⟨h0, h1⟩ := hcoeff e.1
  rw [getD_of_mem_toList he] at h0 h1
  have hle : e.2.natAbs ≤ m := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_nonneg h0]
    exact h1.le
  rw [length_encIntBin]
  exact (Nat.add_le_add_right (Nat.size_le_size hle) 1).trans hw

theorem polyTime_modCoeff :
    ComputableInPolyTime (fun a : ℕ × ℤ => modCoeff a.1 a.2) (encProd encNat encIntBin) encIntBin :=
  intBin_mod' (snd encNat encIntBin) (intBin_natCast.comp (fst encNat encIntBin))

abbrev ModSparse := Sparse ℤ

abbrev encModSparse := encSparse encIntBin

/-- Reduced sparse addition. -/
def sparseModAdd (m cap : ℕ) (p q : ModSparse) : ModSparse :=
  sparseAccumulate encIntBin cap (modCoeff m) p q

/-- Reduced square-free sparse multiplication. -/
def sparseModMul (m cap : ℕ) (p q : ModSparse) : ModSparse :=
  sparseMul encIntBin cap (modCoeff m) p q

theorem polyTime_sparseModAdd :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ModSparse × ModSparse =>
      sparseModAdd a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encNat encUnary) (encProd encModSparse encModSparse)) encModSparse :=
  polyTime_sparseAccumulate encIntBin encNat modCoeff intBin_isZero intBin_add polyTime_modCoeff

theorem polyTime_sparseModMul :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ModSparse × ModSparse =>
      sparseModMul a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encNat encUnary) (encProd encModSparse encModSparse)) encModSparse :=
  polyTime_sparseMul encIntBin encNat modCoeff intBin_isZero intBin_add intBin_mul polyTime_modCoeff

theorem sparseModAdd_toList {p : Grid} {m cap d width : ℕ} (hm : 0 < m)
    (hcap : gateStorage p width ≤ cap) (hw : m.size + 1 ≤ width)
    {P Q : MultilinearPolynomial ℤ} (hP : P.Bounded p.b d) (hQ : Q.Bounded p.b d)
    (hd : d ≤ p.g) (hc : ModCoeffs m P) :
    sparseModAdd m cap P.toList Q.toList = (P.add (modCoeff m) Q).toList := by
  rw [sparseModAdd, MultilinearPolynomial.add, TreeMap.foldl_eq_foldl_toList]
  refine sparseAccumulate_toList _ _ _ _ _ (fun T => T.Bounded p.b d ∧ ModCoeffs m T)
    ⟨hP, hc⟩ (fun T h => (modCoeffs_encLength h.1 hd h.2 hw).trans hcap) ?_
  intro e he T hT
  obtain ⟨hk, hdeg⟩ := bounded_iff.mp hQ _ (mem_of_toList he)
  exact ⟨bounded_addTerm hT.1 hk hdeg, modCoeffs_addTerm hm hT.2 _ _⟩

theorem sparseModMul_toList {p : Grid} {m cap d e width : ℕ} (hm : 0 < m)
    (hcap : gateStorage p width ≤ cap) (hw : m.size + 1 ≤ width)
    {P Q : MultilinearPolynomial ℤ} (hP : P.Bounded p.b d) (hQ : Q.Bounded p.b e)
    (hd : d + e ≤ p.g) :
    sparseModMul m cap P.toList Q.toList = (P.mul (modCoeff m) Q).toList := by
  refine sparseMul_toList _ _ _ _ _ (fun T => T.Bounded p.b (d + e) ∧ ModCoeffs m T)
    ⟨bounded_empty _ _, modCoeffs_empty hm⟩
    (fun T h => (modCoeffs_encLength h.1 hd h.2 hw).trans hcap) ?_
  intro a ha b hb T hT
  obtain ⟨ha', da⟩ := bounded_iff.mp hP _ (mem_of_toList ha)
  obtain ⟨hb', db⟩ := bounded_iff.mp hQ _ (mem_of_toList hb)
  exact ⟨bounded_addTerm hT.1 (Nat.or_lt_two_pow ha' hb')
    ((mask_degree_or_le _ _).trans (Nat.add_le_add da db)), modCoeffs_addTerm hm hT.2 _ _⟩

/-- Consecutive reduced powers, from the constant polynomial through power `n`. -/
def sparseModPowers (m cap : ℕ) (P : ModSparse) (n : ℕ) : List ModSparse :=
  (List.range n).foldl (fun table i =>
    table ++ [sparseModMul m cap (table[i]?.getD []) P])
    [sparseAddTerm (modCoeff m) [] 0 1]

theorem polyTime_sparseModPowers :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ModSparse × ℕ =>
      sparseModPowers a.1.1 a.1.2 a.2.1 a.2.2)
      (encProd (encProd encNat encUnary) (encProd encModSparse encUnary)) (encList encModSparse) := by
  let par := encProd (encProd encNat encUnary) encModSparse
  let ei := encProd (encProd encNat encUnary) (encProd encModSparse encUnary)
  let et := encList encModSparse
  let es := encProd (encProd par et) encNat
  have hleft := fst (encProd encNat encUnary) (encProd encModSparse encUnary)
  have hright := snd (encProd encNat encUnary) (encProd encModSparse encUnary)
  have hinit := (cons encModSparse).comp (((polyTime_sparseAddTerm encIntBin encNat modCoeff
    intBin_isZero intBin_add polyTime_modCoeff).comp ((hleft.fst'.prod (const [])).prod
      (const (0, (1 : ℤ))))).prod (const []))
  have hleft' := fst (encProd par et) encNat
  have hparam := hleft'.fst'.fst'
  have hP := hleft'.fst'.snd'
  have htab := hleft'.snd'
  have hlast := listGetD_binary (encA := encModSparse) [] htab (snd (encProd par et) encNat)
  have hnew := polyTime_sparseModMul.comp (hparam.prod (hlast.prod hP))
  have hstep := listAppend' htab (cons' hnew (const []))
  refine foldlWith_of_bounded_growth (encIn := ei) (encA := encNat)
    (par := fun a => (a.1, a.2.1))
    (step := fun p table i => table ++ [sparseModMul p.1.1 p.1.2 (table[i]?.getD []) p.2])
    (hleft.prod hright.fst') (range_binary.comp hright.snd') hinit ?_
    (growth := fun a => 2 * a.1.2 + 1) ?_ ?_
  · exact hstep.of_enc_eq fun a => by simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  · have h := hleft.snd'.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using
      (((PolyBounded.const 2).mul h).add (PolyBounded.const 1))
  · intro a table i _
    have h := sparseAccumulate_length encIntBin a.1.2 (modCoeff a.1.1) []
      (squareFreeProductTerms (table[i]?.getD []) a.2.1) (by simp)
    rw [encList_append, List.length_append, encList_cons, List.length_append, length_delimit]
    unfold sparseModMul sparseMul
    simp only [encModSparse, encList_nil, List.length_nil]
    omega

theorem sparseModPowers_toList {p : Grid} {m cap d width : ℕ} (hm : 0 < m)
    (hcap : gateStorage p width ≤ cap) (hw : m.size + 1 ≤ width)
    {P : MultilinearPolynomial ℤ} (hP : P.Bounded p.b d) (n : ℕ) (hn : n * d ≤ p.g) :
    sparseModPowers m cap P.toList n = (P.powers (modCoeff m) n).toList.map TreeMap.toList := by
  induction n with
  | zero =>
    change [sparseAddTerm (modCoeff m) (∅ : MultilinearPolynomial ℤ).toList 0 1] = _
    rw [sparseAddTerm_toList]
    rfl
  | succ n ih =>
    have hn' : n * d ≤ p.g := (Nat.mul_le_mul_right d (Nat.le_succ n)).trans hn
    simp only [sparseModPowers, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change sparseModPowers m cap P.toList n ++
      [sparseModMul m cap ((sparseModPowers m cap P.toList n)[n]?.getD []) P.toList] = _
    rw [ih hn', multilinear_powers_succ, Array.toList_push, List.map_append, List.map_singleton]
    congr 2
    rw [List.getElem?_map, Array.getElem?_toList]
    have hget : (((P.powers (modCoeff m) n)[n]?).map TreeMap.toList).getD [] =
        ((P.powers (modCoeff m) n)[n]?.getD ∅).toList := by
      cases (P.powers (modCoeff m) n)[n]? <;> rfl
    rw [hget]
    apply sparseModMul_toList hm hcap hw (bounded_powers hP (n := n) le_rfl) hP
    rwa [← Nat.succ_mul]

theorem sparseModPowers_getD {p : Grid} {m cap d width : ℕ} (hm : 0 < m)
    (hcap : gateStorage p width ≤ cap) (hw : m.size + 1 ≤ width)
    {P : MultilinearPolynomial ℤ} (hP : P.Bounded p.b d) (n i : ℕ) (hn : n * d ≤ p.g) :
    (sparseModPowers m cap P.toList n).getD i [] =
      ((P.powers (modCoeff m) n)[i]?.getD ∅).toList := by
  rw [sparseModPowers_toList hm hcap hw hP n hn, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases (P.powers (modCoeff m) n)[i]? <;> rfl

theorem modCoeffs_powers {m : ℕ} (hm : 0 < m) (P : MultilinearPolynomial ℤ)
    {i n : ℕ} (hi : i ≤ n) : ModCoeffs m ((P.powers (modCoeff m) n)[i]?.getD ∅) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact modCoeffs_addTerm hm (modCoeffs_empty hm) 0 1
  | succ n ih =>
    rw [multilinear_powers_succ, Array.getElem?_push, multilinear_powers_size]
    split
    · simp only [Option.getD_some]
      exact modCoeffs_mul hm _ _
    · exact ih (by omega)

end LevelledHE.Lib.GInfraAlt
end
