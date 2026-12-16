module

public import LevelledHE.Lib.TransitionAlt.SlotAlgebra
public import LevelledHE.Lib.Efficiency.DictionaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-! Slot arithmetic from ordered dictionary entries and raw decryption-polynomial coefficients. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionAlt

open Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.Efficiency LevelledHE.Lib.EfficiencyAlt LevelledHE.Lib.Security

abbrev SlotMonomial := List TransitionVariable
abbrev encSlotMonomial : SlotMonomial ↪ List Bool := encList encTransitionVariable

/-- Test whether every variable in `J` also occurs in `I`. -/
def slotSubset (J I : SlotMonomial) : Bool :=
  J.all fun v => I.any fun w => v == w

private theorem slotSubset_eq_true {π : TransitionParams} (I J : Finset (Var π)) :
    slotSubset (dictionaryRow J) (dictionaryRow I) = true ↔ J ⊆ I := by
  simp only [slotSubset, List.all_eq_true, List.any_eq_true, beq_iff_eq, mem_dictionaryRow]
  constructor
  · intro h v hv
    obtain ⟨_, ⟨w, hw, rfl⟩, heq⟩ := h v ⟨v, hv, rfl⟩
    rwa [Subtype.ext heq]
  · rintro h _ ⟨v, hv, rfl⟩
    exact ⟨v, ⟨v, h hv, rfl⟩, rfl⟩

@[fun_prop]
theorem slotSubset_polytime :
    ComputableInPolyTime (fun q : SlotMonomial × SlotMonomial => slotSubset q.1 q.2)
      (encProd encSlotMonomial encSlotMonomial) encBool := by
  let e := encProd encSlotMonomial encSlotMonomial
  have hI : ComputableInPolyTime (fun q : (SlotMonomial × SlotMonomial) × TransitionVariable => q.1.2)
      (encProd e encTransitionVariable) encSlotMonomial := id'.fst'.snd'
  have h := id' (encIn := encProd (encProd e encTransitionVariable) encTransitionVariable)
  have hmember := anyWithInput (test := fun q w => q.2 == w) hI (beq h.fst'.snd' h.snd')
  exact allWithInput (test := fun q v => q.2.any (fun w => v == w))
    (fst encSlotMonomial encSlotMonomial) hmember

/-- Evaluate the supplied square-free dictionary coefficients on one Boolean entry. -/
def slotEval (dict : List SlotMonomial) (coefficients : List ℤ) (I : SlotMonomial) : ℤ :=
  ((dict.zip coefficients).map fun (J, a) => if slotSubset J I then a else 0).sum

@[fun_prop]
theorem slotEval_polytime :
    ComputableInPolyTime (fun q : (List SlotMonomial × List ℤ) × SlotMonomial =>
      slotEval q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encSlotMonomial) (encList encIntBin)) encSlotMonomial) encIntBin := by
  let ei := encProd (encProd (encList encSlotMonomial) (encList encIntBin)) encSlotMonomial
  let ep := encProd encSlotMonomial encIntBin
  have hzip := (zip encSlotMonomial encIntBin).comp (fst (encProd (encList encSlotMonomial) (encList encIntBin)) encSlotMonomial)
  let hp := id' (encIn := encProd ei ep)
  have hsubset := slotSubset_polytime.comp (hp.snd'.fst'.prod hp.fst'.snd')
  exact intBin_sum.comp (mapWithInput hzip (hsubset.ite hp.snd'.snd' (const 0)))

private theorem slotEval_eq {π : TransitionParams} (pub : TransitionPublic π)
    (c : ZMod (pub.N ^ 2)) (coins : DecCoins π) {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    slotEval ((monomialSets π).map dictionaryRow) (coeffsOn π (decPoly pub c coins))
      (dictionaryRow I) = boolEval (indicatorPoint I) (decPoly pub c coins) := by
  rw [boolEval_decPoly_eq_sum_coeffsOn pub c coins hI, slotEval, List.zip_map_left, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨J, a⟩ -
  simp [slotSubset_eq_true]

/-- A common denominator for the slot's Boolean values. -/
def slotCoefficientDenominator (N : ℕ) : ℕ := if N = 0 then 2 else 2 * N ^ 4

/-- The integer numerator of a slot value from the evaluations of its decryption polynomials. -/
def slotCoefficientNumerator (N : ℕ) (gate : SlotGate) (x y : ℤ) : ℤ :=
  match gate with
  | .nand _ _ => if N = 0 then 1 else (N : ℤ) ^ 4 - 4 * x * y
  | .id _ => if N = 0 then 0 else 2 * (N : ℤ) ^ 2 * x
  | .const b => if b then (if N = 0 then 1 else (N : ℤ) ^ 4) else 0

private abbrev SlotValues := ℕ × ℤ × ℤ
private abbrev encSlotValues : SlotValues ↪ List Bool := encProd encNat (encProd encIntBin encIntBin)

set_option maxHeartbeats 550000 in
private theorem polyTime_slotCoefficientNumerator :
    ComputableInPolyTime
      (fun p : SlotValues × SlotGate => slotCoefficientNumerator p.1.1 p.2 p.1.2.1 p.1.2.2)
      (encProd encSlotValues encSlotGate) encIntBin := by
  have hNand : ComputableInPolyTime (fun p : SlotValues × (ℕ × ℕ) =>
      if p.1.1 = 0 then (1 : ℤ) else (p.1.1 : ℤ) ^ 4 - 4 * p.1.2.1 * p.1.2.2)
      (encProd encSlotValues (encProd encNat encNat)) encIntBin := by polytime [encSlotValues]
  have hId : ComputableInPolyTime (fun p : SlotValues × ℕ =>
      if p.1.1 = 0 then (0 : ℤ) else 2 * (p.1.1 : ℤ) ^ 2 * p.1.2.1)
      (encProd encSlotValues encNat) encIntBin := by polytime [encSlotValues]
  have hConst : ComputableInPolyTime (fun p : SlotValues × Bool =>
      if p.2 then (if p.1.1 = 0 then (1 : ℤ) else (p.1.1 : ℤ) ^ 4) else 0)
      (encProd encSlotValues encBool) encIntBin := by polytime [encSlotValues]
  exact (encSlotGate_elim_polyTime hNand hId hConst).of_enc_eq fun p => by cases p.2 <;> rfl

private theorem polyTime_slotCoefficientDenominator :
    ComputableInPolyTime slotCoefficientDenominator encNat encNat := by
  unfold slotCoefficientDenominator
  polytime

/-- The typed residue operands, using zero in positions ignored by the gate. -/
def slotOperands : SlotGate → ℕ × ℕ
  | .nand c d => (c, d)
  | .id c => (c, 0)
  | .const _ => (0, 0)

theorem polyTime_slotOperands :
    ComputableInPolyTime slotOperands encSlotGate (encProd encNat encNat) := by
  let eo := encProd encNat encNat
  have h := encSlotGate_elim_polyTime (encP := encUnit) (encE := eo)
    (snd encUnit eo) ((snd encUnit encNat).prod (.const 0))
    (const (encIn := encProd encUnit encBool) (0, 0))
  exact (h.comp ((const ()).prod id')).of_enc_eq (fun g => by cases g <;> rfl)

structure SlotCoefficientData where
  key : TransitionData
  gate : SlotGate
  dict : List SlotMonomial
  left : List ℤ
  right : List ℤ

enc_structure encSlotCoefficientData : SlotCoefficientData where
  key : encTransitionData,
  gate : encSlotGate,
  dict : (encList encSlotMonomial),
  left : (encList encIntBin),
  right : (encList encIntBin)

/-- The integer numerator of the slot's Boolean value at `I`. -/
def slotBooleanNumerator (a : SlotCoefficientData) (I : SlotMonomial) : ℤ :=
  slotCoefficientNumerator a.key.N a.gate (slotEval a.dict a.left I) (slotEval a.dict a.right I)

private theorem polyTime_slotBooleanNumerator :
    ComputableInPolyTime (fun q : SlotCoefficientData × SlotMonomial => slotBooleanNumerator q.1 q.2)
      (encProd encSlotCoefficientData encSlotMonomial) encIntBin := by
  let h := id' (encIn := encProd encSlotCoefficientData encSlotMonomial)
  let hdict := encSlotCoefficientData_dict_polyTime h.fst'
  have hv₀ := slotEval_polytime.comp ((hdict.prod (encSlotCoefficientData_left_polyTime h.fst')).prod h.snd')
  have hv₁ := slotEval_polytime.comp ((hdict.prod (encSlotCoefficientData_right_polyTime h.fst')).prod h.snd')
  have hN := encTransitionData_N_polyTime (encSlotCoefficientData_key_polyTime h.fst')
  exact polyTime_slotCoefficientNumerator.comp ((hN.prod (hv₀.prod hv₁)).prod
    (encSlotCoefficientData_gate_polyTime h.fst'))

/-- A summand of Möbius inversion. Only dictionary entries contained in `I` contribute. -/
def slotCoefficientTerm (a : SlotCoefficientData) (I J : SlotMonomial) : ℤ :=
  if slotSubset J I then
    if (I.length - J.length) % 2 = 0 then slotBooleanNumerator a J else -slotBooleanNumerator a J
  else 0

/-- The integer numerator of one slot coefficient. -/
def slotCoefficientAt (a : SlotCoefficientData) (I : SlotMonomial) : ℤ :=
  (a.dict.map (slotCoefficientTerm a I)).sum

theorem polyTime_slotCoefficientAt :
    ComputableInPolyTime (fun q : SlotCoefficientData × SlotMonomial => slotCoefficientAt q.1 q.2)
      (encProd encSlotCoefficientData encSlotMonomial) encIntBin := by
  let ei := encProd encSlotCoefficientData encSlotMonomial
  let h := id' (encIn := encProd ei encSlotMonomial)
  have hsub := slotSubset_polytime.comp (h.snd'.prod h.fst'.snd')
  have hnum := polyTime_slotBooleanNumerator.comp (h.fst'.fst'.prod h.snd')
  have hd := binary_sub' (length_list_binary' h.fst'.snd') (length_list_binary' h.snd')
  have heven := decide_eq' (binary_mod' hd (const 2)) (const 0)
  have hterm : ComputableInPolyTime
      (fun q : (SlotCoefficientData × SlotMonomial) × SlotMonomial =>
        slotCoefficientTerm q.1.1 q.1.2 q.2) (encProd ei encSlotMonomial) encIntBin := by
    simpa only [slotCoefficientTerm, Function.comp_def, id_eq, decide_eq_true_eq] using
      hsub.ite (heven.ite hnum (intBin_neg.comp hnum)) (const 0)
  exact intBin_sum.comp (mapWithInput (encSlotCoefficientData_dict_polyTime (fst _ _)) hterm)

/-- Pair every coefficient numerator with its ciphertext base and denominator. -/
def slotCoefficientRows (a : SlotCoefficientData) : List SlotKernelRow :=
  a.dict.zipIdx.map fun (I, i) =>
    (a.key.monomials.getD i 1, slotCoefficientAt a I, slotCoefficientDenominator a.key.N)

theorem polyTime_slotCoefficientRows :
    ComputableInPolyTime slotCoefficientRows encSlotCoefficientData (encList encSlotKernelRow) := by
  let e := encProd encSlotMonomial encUnary
  let h := id' (encIn := encProd encSlotCoefficientData e)
  have hk := encSlotCoefficientData_key_polyTime h.fst'
  have hbase := listGetDWithInput (encTransitionData_monomials_polyTime hk) h.snd'.snd' 1
  have hnum := polyTime_slotCoefficientAt.comp (h.fst'.prod h.snd'.fst')
  have hden := polyTime_slotCoefficientDenominator.comp (encTransitionData_N_polyTime hk)
  exact mapWithInput ((zipIdx encSlotMonomial).comp (encSlotCoefficientData_dict_polyTime id'))
    (hbase.prod (hnum.prod hden))

@[no_expose] def slotQuotient (row : SlotKernelRow) : ℚ := (row.2.1 : ℚ) / (row.2.2 : ℚ)

/-- Return the exact rational coefficients followed by their rounded ciphertext combination. -/
def slotArithmetic (a : SlotCoefficientData) : List ℚ × ℕ :=
  let rows := slotCoefficientRows a
  (rows.map slotQuotient, slotKernelOutput (a.key.N', rows))

theorem polyTime_slotArithmetic :
    ComputableInPolyTime slotArithmetic encSlotCoefficientData encSlotOutput := by
  have hq : ComputableInPolyTime slotQuotient encSlotKernelRow encRat :=
    rat_div' (rat_intCast.comp id'.snd'.fst') (rat_natCast.comp id'.snd'.snd')
  have hlist := mapWithInput (f := fun _ row => slotQuotient row)
    polyTime_slotCoefficientRows (hq.comp (snd encSlotCoefficientData encSlotKernelRow))
  have hN := encTransitionData_N'_polyTime (encSlotCoefficientData_key_polyTime id')
  exact hlist.prod (polyTime_slotKernelOutput.comp (hN.prod polyTime_slotCoefficientRows))

private noncomputable def slotPointNumerator {π : TransitionParams} (pub : TransitionPublic π)
    (u : SlotCoins π) (gate : SlotGate) (z : Var π → Bool) : ℤ :=
  slotCoefficientNumerator pub.N gate
    (boolEval z (decPoly pub ((slotOperands gate).1 : ZMod (pub.N ^ 2)) (u 0)))
    (boolEval z (decPoly pub ((slotOperands gate).2 : ZMod (pub.N ^ 2)) (u 1)))

private theorem slotPsi_eq_pointNumerator_div {π : TransitionParams} (pub : TransitionPublic π)
    (u : SlotCoins π) (gate : SlotGate) (z : Var π → Bool) :
    slotPsi pub u gate z = (slotPointNumerator pub u gate z : ℚ) /
      (slotCoefficientDenominator pub.N : ℚ) := by
  by_cases hN : pub.N = 0
  · cases gate with
    | nand c₁ c₂ => simp [slotPsi, slotPointNumerator, slotCoefficientNumerator,
        slotCoefficientDenominator, hN]
    | id c => simp [slotPsi, slotPointNumerator, slotCoefficientNumerator,
        slotCoefficientDenominator, hN]
    | const b => cases b <;> simp [slotPsi, slotPointNumerator, slotCoefficientNumerator,
        slotCoefficientDenominator, hN]
  · have hNq : (pub.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    cases gate with
    | nand c₁ c₂ =>
      simp only [slotPsi, decValue, slotPointNumerator, slotOperands, slotCoefficientNumerator,
        slotCoefficientDenominator, ite_eq_right hN]
      push_cast
      field_simp
      ring
    | id c =>
      simp only [slotPsi, decValue, slotPointNumerator, slotOperands, slotCoefficientNumerator,
        slotCoefficientDenominator, ite_eq_right hN]
      push_cast
      field_simp
    | const b =>
      cases b with
      | false => simp [slotPsi, slotPointNumerator, slotCoefficientNumerator]
      | true =>
        simp only [slotPsi, ite_true, slotPointNumerator, slotCoefficientNumerator,
          slotCoefficientDenominator, ite_eq_right hN]
        push_cast
        field_simp

private theorem slotCoeff_eq_pointNumerator_div {π : TransitionParams} (pub : TransitionPublic π)
    (u : SlotCoins π) (gate : SlotGate) {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    slotCoeff pub gate u I = ((mobiusCoeff (slotPointNumerator pub u gate) I : ℤ) : ℚ) /
      (slotCoefficientDenominator pub.N : ℚ) := by
  simp only [slotCoeff, ite_eq_left hI, mobiusCoeff, slotPsi_eq_pointNumerator_div]
  push_cast
  simp only [← mul_div_assoc, Finset.sum_div]

abbrev SlotGivenInput := ℕ × TransitionData × SlotGate × List ℕ × List ℕ

/-- The canonical input to the slot arithmetic computed from two decryption polynomials. -/
noncomputable def slotCoefficientDataOf (S : LevelledSetup) (a : SlotGivenInput) : SlotCoefficientData :=
  let (lam, d, g, coins₀, coins₁) := a
  let operands := slotOperands g
  ⟨d, g, dictionaryRows (S.tp lam),
    S.decPolyComputation (lam, d, operands.1, coins₀),
    S.decPolyComputation (lam, d, operands.2, coins₁)⟩

private noncomputable def slotCoefficientDataRaw (π : TransitionParams) (d : TransitionData)
    (g : SlotGate) (u : SlotCoins π) : SlotCoefficientData :=
  let pub := d.toPublic π
  let c := slotOperands g
  ⟨d, g, dictionaryRows π, coeffsOn π (decPoly pub (c.1 : ZMod (pub.N ^ 2)) (u 0)),
    coeffsOn π (decPoly pub (c.2 : ZMod (pub.N ^ 2)) (u 1))⟩

private theorem slotBooleanNumerator_eq {π : TransitionParams} {d : TransitionData}
    {g : SlotGate} {u : SlotCoins π} {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    slotBooleanNumerator (slotCoefficientDataRaw π d g u) (dictionaryRow I) =
      slotPointNumerator (d.toPublic π) u g (indicatorPoint I) := by
  let pub := d.toPublic π
  let c := slotOperands g
  have h₀ := slotEval_eq pub (c.1 : ZMod (pub.N ^ 2)) (u 0) hI
  have h₁ := slotEval_eq pub (c.2 : ZMod (pub.N ^ 2)) (u 1) hI
  change slotCoefficientNumerator d.N g _ _ = slotPointNumerator pub u g (indicatorPoint I)
  simp only [slotCoefficientDataRaw, dictionaryRows, monomialSets] at h₀ h₁ ⊢
  rw [h₀, h₁]
  rfl

private theorem slotCoefficientAt_eq {π : TransitionParams} {d : TransitionData}
    {g : SlotGate} {u : SlotCoins π} {I : Finset (Var π)} (hI : I ∈ dictionary π) :
    slotCoefficientAt (slotCoefficientDataRaw π d g u) (dictionaryRow I) =
      mobiusCoeff (slotPointNumerator (d.toPublic π) u g) I := by
  classical
  let F := slotPointNumerator (d.toPublic π) u g
  let a := slotCoefficientDataRaw π d g u
  change ((monomialSets π).map dictionaryRow |>.map (slotCoefficientTerm a (dictionaryRow I))).sum =
    mobiusCoeff F I
  rw [List.map_map, mobiusCoeff, powerset_eq_dictionary_filter hI, Finset.sum_filter,
    ← toFinset_monomialSets, List.sum_toFinset _ (nodup_monomialSets π)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro J hJ
  have hJ' := mem_monomialSets.mp hJ
  have hn := slotBooleanNumerator_eq (d := d) (g := g) (u := u) hJ'
  simp only [Function.comp_apply, slotCoefficientTerm, slotSubset_eq_true, length_dictionaryRow]
  change (if J ⊆ I then if (I.card - J.card) % 2 = 0 then slotBooleanNumerator a (dictionaryRow J)
    else -slotBooleanNumerator a (dictionaryRow J) else 0) =
    if J ⊆ I then (-1 : ℤ) ^ (I \ J).card * F (indicatorPoint J) else 0
  rw [show slotBooleanNumerator a (dictionaryRow J) = F (indicatorPoint J) from hn]
  by_cases h : J ⊆ I
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_sdiff_of_subset h]
    simp only [neg_one_pow_eq_ite, Nat.even_iff]
    split <;> simp
  · simp [h]

private noncomputable def slotRowsSpec {π : TransitionParams} (pub : TransitionPublic π)
    (u : SlotCoins π) (gate : SlotGate) : List SlotKernelRow :=
  (monomialSets π).map fun I =>
    (pub.monomials I, mobiusCoeff (slotPointNumerator pub u gate) I, slotCoefficientDenominator pub.N)

private theorem slotCoefficientRows_eq (π : TransitionParams) (d : TransitionData)
    (g : SlotGate) (u : SlotCoins π) :
    slotCoefficientRows (slotCoefficientDataRaw π d g u) = slotRowsSpec (d.toPublic π) u g := by
  classical
  let l := monomialSets π
  let a := slotCoefficientDataRaw π d g u
  have hdict : a.dict = l.map dictionaryRow := rfl
  change slotCoefficientRows a = slotRowsSpec (d.toPublic π) u g
  rw [slotCoefficientRows, hdict, slotRowsSpec]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zipIdx, l]
  · intro i hleft hright
    have hi : i < l.length := by simpa only [List.length_map, List.length_zipIdx] using hleft
    have himem : l[i] ∈ dictionary π := mem_monomialSets.mp (List.getElem_mem hi)
    have hidx : l.idxOf l[i] = i := (nodup_monomialSets π).idxOf_getElem i hi
    have hc := slotCoefficientAt_eq (d := d) (g := g) (u := u) himem
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [show slotCoefficientAt a (dictionaryRow l[i]) =
      mobiusCoeff (slotPointNumerator (d.toPublic π) u g) l[i] from hc]
    change (d.monomials.getD i 1, _, slotCoefficientDenominator d.N) =
      (d.monomials.getD (l.idxOf l[i]) 1, _, slotCoefficientDenominator d.N)
    rw [hidx]

private theorem slotArithmetic_raw (π : TransitionParams) (d : TransitionData) (g : SlotGate)
    (u : SlotCoins π) : slotArithmetic (slotCoefficientDataRaw π d g u) =
      ((monomialSets π).map (slotCoeff (d.toPublic π) g u), slotOutput (d.toPublic π) g u) := by
  classical
  let pub := d.toPublic π
  have hN' : (slotCoefficientDataRaw π d g u).key.N' = pub.N' := rfl
  rw [slotArithmetic, hN', slotCoefficientRows_eq]
  apply Prod.ext
  · change ((slotRowsSpec pub u g).map slotQuotient) = (monomialSets π).map (slotCoeff pub g u)
    rw [slotRowsSpec, List.map_map]
    exact List.map_congr_left fun I hI => (slotCoeff_eq_pointNumerator_div pub u g (mem_monomialSets.mp hI)).symm
  · change slotKernelOutput (pub.N', slotRowsSpec pub u g) = slotOutput pub g u
    simp only [slotOutput, evalMonomials, slotKernelOutput, slotRowsSpec, List.map_map, slotKernelExponent]
    rw [← toFinset_monomialSets, List.prod_toFinset _ (nodup_monomialSets π)]
    apply congrArg ZMod.val
    apply congrArg List.prod
    exact List.map_congr_left fun I hI => by
      simp only [Function.comp_apply]
      rw [slotCoeff_eq_pointNumerator_div pub u g (mem_monomialSets.mp hI), mul_div_assoc]

/-- The slot arithmetic reproduces both frozen outputs on every typed input. -/
theorem slotArithmetic_eq (S : LevelledSetup) (a : SlotGivenInput) :
    slotArithmetic (slotCoefficientDataOf S a) = S.slotComputationWithCoefficients a := by
  obtain ⟨lam, d, g, coins₀, coins₁⟩ := a
  exact slotArithmetic_raw (S.tp lam) d g ![decCoinsOf (S.tp lam) coins₀, decCoinsOf (S.tp lam) coins₁]

end LevelledHE.Lib.TransitionAlt

end
