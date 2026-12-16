module

public import LevelledHE.Lib.TransitionAlt.SlotCoefficients
public import LevelledHE.Lib.Efficiency.CoinPreparation
public import LevelledHE.Lib.Efficiency.SlotDrawBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Tactic.PolyTime

/-! Compose the given-coins slot machine with the dictionary and operand machines. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.Efficiency LevelledHE.Lib.Security

private theorem inO_of_schedule {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) : ComputableInO f encIn encOut t t := by
  obtain ⟨k, hs⟩ := h.exists_space_linear
  refine .of_bounds hs (k + 1) (fun _ => ?_) (fun _ => ?_) (fun a => (h.length_le a).trans ?_)
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem exists_inO_power {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ d, ComputableInO f encIn encOut (fun a => ((encIn a).length + 1) ^ d)
      (fun a => ((encIn a).length + 1) ^ d) := by
  obtain ⟨d, _, hdegree⟩ := h.exists_degree
  exact ⟨d, hdegree.inO⟩

private abbrev DecPolyGivenInput := ℕ × TransitionData × ℕ × List ℕ

private def decPolyArg (right : Bool) (a : SlotGivenInput) : DecPolyGivenInput :=
  let c := slotOperands a.2.2.1
  if right then (a.1, a.2.1, c.2, a.2.2.2.2) else (a.1, a.2.1, c.1, a.2.2.2.1)

private theorem polyTime_decPolyArg (right : Bool) :
    ComputableInPolyTime (decPolyArg right) encSlotInput encDecPolyInput := by
  let h := ComputableInPolyTime.id' (encIn := encSlotInput)
  have hc := polyTime_slotOperands.comp h.snd'.snd'.fst'
  cases right
  · exact h.fst'.prod (h.snd'.fst'.prod (hc.fst'.prod h.snd'.snd'.snd'.fst'))
  · exact h.fst'.prod (h.snd'.fst'.prod (hc.snd'.prod h.snd'.snd'.snd'.snd'))

private theorem decPolyArg_supported (S : LevelledSetup) (right : Bool) {a : SlotGivenInput}
    (ha : a ∈ S.SlotSupported ()) : decPolyArg right a ∈ S.DecPolySupported () := by
  obtain ⟨lam, d, g, coins₀, coins₁⟩ := a
  obtain ⟨ht, hk, hg, h₀, h₁⟩ := ha
  have hN : 0 < d.N ^ 2 := by
    obtain ⟨p, q, hp, hq, _, _, _, _, _, he⟩ := hk.1
    rw [he]
    exact pow_pos (Nat.mul_pos hp.pos hq.pos) _
  have hc : (slotOperands g).1 < d.N ^ 2 ∧ (slotOperands g).2 < d.N ^ 2 := by
    cases g with
    | nand _ _ => exact hg
    | id _ => exact ⟨hg, hN⟩
    | const _ => exact ⟨hN, hN⟩
  cases right
  · exact ⟨ht, hk, hc.1, h₀⟩
  · exact ⟨ht, hk, hc.2, h₁⟩

private theorem length_coin_list_le {π : TransitionParams} {coins : List ℕ}
    (h : LevelledSetup.DecCoinsInRange π coins) :
    (encList encNat coins).length ≤ (encList encNat ((decCoinKeys π).map (fun k => k.2.1))).length := by
  unfold LevelledSetup.DecCoinsInRange at h
  generalize decCoinKeys π = keys at h ⊢
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    simp only [List.map_cons, length_encList, List.sum_cons] at ih ⊢
    have hsize := Nat.size_le_size hk.le
    simp only [length_encNat_eq_size] at ih ⊢
    omega

/-- Supported slot inputs have polynomial encoding length, including both lists of supplied coins. -/
theorem exists_polynomial_encSlotInput_length (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) (had : Statements.lem_admissible) :
    ∃ p : Polynomial ℕ, ∀ a ∈ S.SlotSupported (), (encSlotInput a).length ≤ p.eval a.1 := by
  obtain ⟨p, hp⟩ := exists_polynomial_slotDrawnInput_length S hθ had
  obtain ⟨c, e, hmoduli⟩ := (polyTime_decCoinModuli S hθ htable).polyBounded_length.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ e
  refine ⟨2 * p + 3 * q + 2, ?_⟩
  rintro ⟨lam, d, g, coins₀, coins₁⟩ ⟨ht, hk, hg, h₀, h₁⟩
  have hbase := hp (lam, d, g) ⟨ht, hk, hg⟩
  have hq : (encList encNat ((decCoinKeys (S.tp lam)).map (fun k => k.2.1))).length ≤ q.eval lam := by
    simpa only [q, encUnary_apply, List.length_replicate, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_pow] using hmoduli lam
  have hc₀ := (length_coin_list_le h₀).trans hq
  have hc₁ := (length_coin_list_le h₁).trans hq
  simp only [encSlotInput, encSlotDrawnInput, length_encProd, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat] at hbase ⊢
  omega

private theorem detTimedOn_comp_polytime {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {prep : α → β} {finish : β → γ}
    {support : Unit → Set α} {size : α → ℕ} {T : α → ℕ} {f : α → γ}
    (hprep : ComputableInO prep encIn encMid T T) (hfinish : ComputableInPolyTime finish encMid encOut)
    (hagrees : ∀ a, finish (prep a) = f a) (P : Polynomial ℕ)
    (hT : ∀ a ∈ support (), T a ≤ P.eval (size a)) :
    ∃ p : Polynomial ℕ, DetTimedOn encIn encOut f support (fun _ a => p.eval (size a)) := by
  obtain ⟨e, hkernel⟩ := exists_inO_power hfinish
  obtain ⟨k, hk⟩ := hprep.length_le_time
  have hCompute := (hkernel.comp' hprep).of_enc_eq (encC := encOut) (fun a => congrArg encOut (hagrees a).symm)
  obtain ⟨c, hm, _⟩ := hCompute
  let Q : Polynomial ℕ := Polynomial.C c * (P + (Polynomial.C k * (P + 1) + 1) ^ e + 1)
  refine ⟨Q, _, _, hm, ?_⟩
  intro i a ha
  cases i
  have ht := hT a ha
  have hPrepLen := (hk a).trans (Nat.mul_le_mul_left k (Nat.add_le_add_right ht 1))
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one]
  exact Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.add_le_add ht
    (Nat.pow_le_pow_left (Nat.add_le_add_right hPrepLen 1) e)) 1)

/-- A deterministic slot machine built from machines for the ordered dictionary and for the
raw decryption-polynomial coefficients. Both supplied machines compute on the full typed domain. -/
theorem detTimedOn_slotComputationWithCoefficients (S : LevelledSetup) (pDict pDec : Polynomial ℕ)
    (hdict : DetTimedOn encUnary (encList encSlotMonomial) (fun lam => dictionaryRows (S.tp lam))
      (fun _ : Unit => {lam | S.Tests lam}) (fun _ lam => pDict.eval lam))
    (hdec : DetTimedOn encDecPolyInput (encList encIntBin) S.decPolyComputation S.DecPolySupported
      (fun _ a => pDec.eval a.1))
    (hlen : ∃ p : Polynomial ℕ, ∀ a ∈ S.SlotSupported (), (encSlotInput a).length ≤ p.eval a.1) :
    ∃ p : Polynomial ℕ, DetTimedOn encSlotInput encSlotOutput S.slotComputationWithCoefficients
      S.SlotSupported (fun _ a => p.eval a.1) := by
  obtain ⟨pLen, hLen⟩ := hlen
  obtain ⟨tDict, _, hmDict, hbDict⟩ := hdict
  obtain ⟨tDec, _, hmDec, hbDec⟩ := hdec
  obtain ⟨d₀, hArg₀⟩ := exists_inO_power (polyTime_decPolyArg false)
  obtain ⟨d₁, hArg₁⟩ := exists_inO_power (polyTime_decPolyArg true)
  let length (a : SlotGivenInput) := (encSlotInput a).length
  let D₀ (a : SlotGivenInput) := (length a + 1) ^ d₀ + tDec (decPolyArg false a)
  let D₁ (a : SlotGivenInput) := (length a + 1) ^ d₁ + tDec (decPolyArg true a)
  let T (a : SlotGivenInput) := length a + (length a + ((length a + tDict a.1) + (D₀ a + D₁ a)))
  let h := ComputableInO.id' (encMid := encSlotInput)
  have hRows := (inO_of_schedule hmDict).comp' h.fst'
  have hDec₀ := (inO_of_schedule hmDec).comp' hArg₀
  have hDec₁ := (inO_of_schedule hmDec).comp' hArg₁
  have hPacked : ComputableInO (fun a : SlotGivenInput => (a.2.1, a.2.2.1,
      dictionaryRows (S.tp a.1), S.decPolyComputation (decPolyArg false a),
      S.decPolyComputation (decPolyArg true a))) encSlotInput encSlotCoefficientDataFields T T :=
    h.snd'.fst'.prod (h.snd'.snd'.fst'.prod (hRows.prod (hDec₀.prod hDec₁)))
  have hEncoding (a : SlotGivenInput) : encSlotCoefficientData (slotCoefficientDataOf S a) =
      encSlotCoefficientDataFields (a.2.1, a.2.2.1, dictionaryRows (S.tp a.1),
        S.decPolyComputation (decPolyArg false a), S.decPolyComputation (decPolyArg true a)) := by
    rcases a with ⟨lam, key, gate, coins₀, coins₁⟩
    simp only [encSlotCoefficientData_apply, slotCoefficientDataOf, decPolyArg,
      Bool.false_eq_true, ite_false, ite_true]
  have hPrep := hPacked.of_enc_eq hEncoding
  let P : Polynomial ℕ := pLen + (pLen + ((pLen + pDict) +
    (((pLen + 1) ^ d₀ + pDec) + ((pLen + 1) ^ d₁ + pDec))))
  have hPol : ∀ a ∈ S.SlotSupported (), T a ≤ P.eval a.1 := by
    intro a ha
    have hLen' : length a ≤ pLen.eval a.1 := hLen a ha
    have htest : S.Tests a.1 := by obtain ⟨_, _, _, _, _⟩ := a; exact ha.1
    have hD : tDict a.1 ≤ pDict.eval a.1 := hbDict () a.1 htest
    have hC₀ : tDec (decPolyArg false a) ≤ pDec.eval a.1 := by
      simpa only [decPolyArg, Bool.false_eq_true, ite_false] using
        hbDec () (decPolyArg false a) (decPolyArg_supported S false ha)
    have hC₁ : tDec (decPolyArg true a) ≤ pDec.eval a.1 := by
      simpa only [decPolyArg, ite_true] using
        hbDec () (decPolyArg true a) (decPolyArg_supported S true ha)
    simp only [T, D₀, D₁, P, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow]
    exact Nat.add_le_add hLen' (Nat.add_le_add hLen' (Nat.add_le_add (Nat.add_le_add hLen' hD)
      (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hLen' 1) d₀) hC₀)
        (Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hLen' 1) d₁) hC₁))))
  exact detTimedOn_comp_polytime (size := Prod.fst) hPrep polyTime_slotArithmetic (slotArithmetic_eq S) P hPol

end LevelledHE.Lib.TransitionAlt

end
