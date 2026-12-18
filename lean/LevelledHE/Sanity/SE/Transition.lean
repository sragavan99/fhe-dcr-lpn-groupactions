module

public import LevelledHE.Defs.SE.ReadProbability
import LevelledHE.Sanity.Transition
import Mathlib.Tactic.NormNum

/-!
# Toy table and read checks

The explicit transition parameters use six exponent bits and twenty-bit prime widths.
The arithmetic checks use a small modulus and two small prime lists.
-/

namespace LevelledHE.Sanity.SE.Transition

open LevelledHE.SE Cslib
open MvPolynomial

set_option maxRecDepth 4096

private abbrev toyParams : SE.TransitionParams where
  t := 20
  ell := 6
  Kstar := 14
  T := 2
  P := {11, 13}
  R := {3, 5}
  W := fun _ => 1
  d := 1

private def firstPrime : toyParams.P := ⟨11, by decide +kernel⟩
private def smallPrime : toyParams.R := ⟨3, by decide +kernel⟩

private def entries : List (Finset (Fin 6)) := [∅, {0}, {1}, {2}, {3}, {4}, {5}]

private theorem toyDictionary : SE.dictionaryList toyParams = entries := by
  have hset : LevelledHE.P2.monomialDictionary 6 1 = entries.toFinset := by decide +kernel
  have hnd : entries.Nodup := by decide +kernel
  change LevelledHE.P2.monomialDictionaryList 6 1 = entries
  unfold LevelledHE.P2.monomialDictionaryList
  rw [hset]
  apply (List.toFinset_sort _ hnd).2
  change List.Pairwise (fun I K : Finset (Fin 6) =>
    (toLex (I.card, I.sort) : ℕ ×ₗ List (Fin 6)) ≤ toLex (K.card, K.sort)) entries
  simp [entries, List.pairwise_cons, Prod.Lex.toLex_le_toLex]
  decide +kernel

private theorem firstPrimeOrder : ({11, 13} : Finset ℕ).sort (· ≤ ·) = [11, 13] := by
  rw [show ({11, 13} : Finset ℕ) = ([11, 13] : List ℕ).toFinset from by decide +kernel]
  exact (List.toFinset_sort _ (by decide)).2 (by decide)

private theorem secondPrimeOrder : ({3, 5} : Finset ℕ).sort (· ≤ ·) = [3, 5] := by
  rw [show ({3, 5} : Finset ℕ) = ([3, 5] : List ℕ).toFinset from by decide +kernel]
  exact (List.toFinset_sort _ (by decide)).2 (by decide)

private def counter : StateM ℕ ℕ := fun n => (n, n + 1)

private def toyData : SE.TransitionData :=
  ⟨35, ((sampleTable toyParams 35 2 32 5 counter).run 1).1⟩

private def toyKey : SE.TransitionKey toyParams :=
  ⟨toyData.toPublic toyParams, 5, 5⟩

example : (SE.truePoint 5 (0 : Fin 6), SE.truePoint 5 (1 : Fin 6), SE.truePoint 5 (2 : Fin 6)) =
    (true, false, true) := by decide +kernel
example : SE.monomialValue 5 (∅ : Finset (Fin 6)) = 1 ∧
    SE.monomialValue 5 ({0, 2} : Finset (Fin 6)) = 1 ∧
    SE.monomialValue 5 ({0, 1} : Finset (Fin 6)) = 0 := by decide +kernel

private def affine (z : SE.Var toyParams → Bool) : ℤ :=
  2 + 5 * (z 0).toNat + 7 * (z 1).toNat

example : LevelledHE.mobiusCoeff affine ({0} : Finset (Fin 6)) = 5 ∧
    LevelledHE.mobiusCoeff affine ({0, 1} : Finset (Fin 6)) = 0 ∧
    dictionaryValue (π := toyParams) affine (SE.truePoint 3) = 14 := by decide +kernel

example : toyData.monomials.map Prod.fst = [2, 4, 8, 16, 32, 64, 128] := by
  simp only [toyData, sampleTable, toyDictionary]
  decide +kernel
example : ((sampleTable toyParams 35 2 32 5 counter).run 1).2 = 8 := by
  simp only [sampleTable, toyDictionary]
  decide +kernel
example : ((sampleTable (m := Id) toyParams 35 2 32 5 1 : List Pair).map Prod.fst) =
    List.replicate 7 2 := by
  simp only [sampleTable, toyDictionary]
  decide +kernel

example : toyKey.src = toyKey.dst ∧
    IsPairPlaintext 35 toyKey.dst (toyKey.pub.monomials ∅) 1 ∧
    IsPairPlaintext 35 toyKey.dst (toyKey.pub.monomials {0}) 1 ∧
    IsPairPlaintext 35 toyKey.dst (toyKey.pub.monomials {1}) 0 := by
  simp only [toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
  decide +kernel
example : ((⟨35, [(1227, 2)]⟩ : SE.TransitionData).toPublic toyParams).monomials ∅ =
    (2, 2) := by
  simp only [SE.TransitionData.toPublic, toyDictionary]
  decide +kernel

example : SE.derivedBit toyKey.pub 0 = (9, 179) ∧
    IsPairPlaintext 35 toyKey.dst (SE.derivedBit toyKey.pub 0) 17 ∧
    IsPairPlaintext 35 toyKey.dst (SE.derivedBit toyKey.pub 1) 0 := by
  simp only [SE.derivedBit, toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
  decide +kernel
example : SE.evalMonomials toyKey.pub (fun I => if I = {0} then -1 else 0) = (81, 191) := by
  simp only [SE.evalMonomials, toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
  decide +kernel

example : SE.evalMonomials toyKey.pub (fun I => if I = {0} then 36 else 0) = (4, 114) := by
  simp only [SE.evalMonomials, toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
  decide +kernel

private abbrev keyParams : SE.TransitionParams := { toyParams with t := 3 }

private def validToy : SE.TransitionKey keyParams :=
  ⟨⟨35, toyKey.pub.monomials⟩, 5, 5⟩

example : validToy.Valid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro I hI
  have hd : SE.dictionary keyParams = entries.toFinset := by decide +kernel
  rw [hd, List.mem_toFinset] at hI
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [validToy, toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
    decide +kernel

example : ¬ ({ validToy with dst := 0 } : SE.TransitionKey keyParams).Valid := by
  intro h
  have hrow : IsPairPlaintext 35 0 (validToy.pub.monomials ∅)
      (SE.monomialValue 5 (∅ : Finset (Fin 6))) := h.monomial_plaintext ∅ (by decide +kernel)
  have hfirst : validToy.pub.monomials ∅ = (2, 1152) := by
    simp only [validToy, toyKey, toyData, SE.TransitionData.toPublic, sampleTable, toyDictionary]
    decide +kernel
  rw [hfirst, show SE.monomialValue 5 (∅ : Finset (Fin 6)) = 1 from by decide +kernel] at hrow
  exact (by decide +kernel : ¬ IsPairPlaintext 35 0 (2, 1152) 1) hrow

private def toyPair : Pair := (2, 3)
private def weights : Fin 7 → ℕ := SE.checksumWeights toyParams 35 toyPair 11

example : List.ofFn (SE.readBase toyParams 35 toyPair) = [1202, 947, 109, 856, 186, 296, 641] := by decide +kernel
example : SE.readBase toyParams 35 (5, 0) 0 = 0 ∧ SE.readBase toyParams 35 (5, 0) 1 = 0 ∧
    LevelledHE.representativeSearch toyParams.P 35 (SE.readBase toyParams 35 (5, 0) 1) = (some 1, 4) :=
  by decide +kernel
example : SE.representativeProduct toyParams 35 toyPair (SE.truePoint 0) = 1202 ∧
    SE.representativeProduct toyParams 35 toyPair (SE.truePoint 2) = 131018 := by decide +kernel

example : List.ofFn weights = [8, 0, 5, 6, 5, 5, 8] ∧
    SE.checksum toyParams 35 toyPair 11 (SE.truePoint 0) = 8 ∧
    SE.checksum toyParams 35 toyPair 11 (SE.truePoint 2) = 13 ∧
    SE.tab toyParams 35 11 0 = 446 := by decide +kernel

private def zeros : SE.ReadCoins toyParams 3 := fun _ => 0
private def twos : SE.ReadCoins toyParams 3 := fun _ => 2

example : SE.liftedValue (π := toyParams) 3 weights zeros (SE.truePoint 0) = -1 ∧
    SE.liftedValue (π := toyParams) 3 weights zeros (SE.truePoint 2) = -2 ∧
    SE.liftedValue (π := toyParams) 3 weights twos (SE.truePoint 2) = 1 := by decide +kernel

private theorem toyRead : LevelledHE.boolEval (SE.truePoint 2)
    (SE.liftedRead (π := toyParams) 3 weights twos) = 1 := by
  simp only [SE.liftedRead, LevelledHE.boolEval, map_add, map_sum, map_mul, eval_C, eval_X]
  decide +kernel

private def twosTape : SE.DecCoins toyParams :=
  fun _ r _ => ⟨2 % max r.val 1, Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

example : LevelledHE.boolEval (SE.truePoint 2)
    (SE.decRead toyKey.pub toyPair firstPrime smallPrime twosTape) = 1 := toyRead

example : SE.IntervalEvent (π := toyParams) 2 3 (SE.liftedRead 3 weights twos) := by
  rw [SE.IntervalEvent, toyRead]
  decide +kernel

example : LevelledHE.boolEval (SE.truePoint 2) (SE.residuePoly toyParams 3 1
    (SE.liftedRead 3 weights twos)) = 1 := by
  rw [SE.residuePoly, LevelledHE.Sanity.Transition.boolEval_multilinearOf_eq, toyRead]
  decide +kernel

example : LevelledHE.boolEval (SE.truePoint 2)
    (SE.residuePoly toyParams 3 0 (C (-2))) = -3 := by
  rw [SE.residuePoly, LevelledHE.Sanity.Transition.boolEval_multilinearOf_eq]
  simp only [LevelledHE.boolEval, eval_C]
  decide +kernel

example : LevelledHE.residueValue 3 0 1 1 = 0 ∧ LevelledHE.residueValue 3 0 1 (-3) ≠ 1 := by decide +kernel

private def answer : SE.SamplerRequest → StateM (List ℕ) (Option ℕ)
  | .range t bound => fun requests =>
    let n := requests.length
    (if t = 20 then some ((if n < 6 then n + 1 else n) % bound) else none, requests ++ [bound])
  | _ => fun requests => (none, requests)

example : Id.run ((OracleComp.interpret answer (SE.drawPair 20 35 2 32 17)).run []) =
    (encryptPair 35 2 32 17 1, [1225]) := by decide +kernel
example : ((OracleComp.interpret answer (SE.drawTransition toyParams 35 2 32 5)).run []).2 =
    List.replicate 7 1225 := by
  simp only [SE.drawTransition, sampleTable, toyDictionary]
  decide +kernel
example : (((OracleComp.interpret answer (SE.drawReadCoins toyParams 3)).run []).1 1).val = 2 :=
  by decide +kernel
example : ((OracleComp.interpret answer (SE.drawReadCoins toyParams 3)).run []).2 =
    List.replicate 6 3 := by decide +kernel

example : (SE.decCoinKeys toyParams).length = 24 ∧
    (SE.decCoinKeys toyParams).getD 6 (0, 0, 0) = (11, 5, 0) ∧
    (SE.decCoinKeys toyParams).getD 12 (0, 0, 0) = (13, 3, 0) := by
  simp only [SE.decCoinKeys, firstPrimeOrder, secondPrimeOrder]
  decide +kernel

example : ((SE.decCoinsOf toyParams [0, 5]) firstPrime smallPrime 1).val = 2 ∧
    ((SE.zeroDecCoins toyParams) firstPrime smallPrime 1).val = 0 := by
  simp only [SE.decCoinsOf, SE.decCoinKeys, firstPrimeOrder, secondPrimeOrder]
  decide +kernel

example : ((OracleComp.interpret answer (SE.drawDecCoins toyParams)).run []).2 =
    List.replicate 6 3 ++ List.replicate 6 5 ++ List.replicate 6 3 ++ List.replicate 6 5 := by
  simp only [SE.drawDecCoins, SE.decCoinKeys, firstPrimeOrder, secondPrimeOrder]
  decide +kernel

example : SE.readFailureBound toyParams 5 = 2 * Real.exp (-(1 / 75 : ℝ)) := by
  norm_num [SE.readFailureBound, toyParams]

private def query : {c : Pair // PairInRange 35 c} := ⟨toyPair, by decide +kernel⟩

private def strategy : SE.ReadStrategy toyParams 35 3 where
  next k history :=
    if k.val = 0 then some (query, firstPrime, smallPrime)
    else if k.val = 1 ∧ (history.head?.map fun read => (read.2 1).val) = some 2 then
      some (query, firstPrime, smallPrime)
    else none

example : Id.run ((OracleComp.interpret answer (strategy.fails fun k => if k.val = 1 then 2 else 0)).run []) =
    (true, List.replicate 12 3) := by decide +kernel
example : Id.run ((OracleComp.interpret answer (strategy.fails fun _ => 0)).run []) =
    (false, List.replicate 12 3) := by decide +kernel

private theorem toyDecode :
    SE.decPolyValue toyKey.pub (1, 1) (SE.zeroDecCoins toyParams) (SE.truePoint 5) = 1226 := by
  decide +kernel

example : LevelledHE.boolEval (SE.truePoint 5) (SE.decPoly toyKey.pub (1, 1)
    (SE.zeroDecCoins toyParams)) = 1226 := by
  rw [SE.decPoly, LevelledHE.Sanity.Transition.boolEval_multilinearOf_eq, toyDecode]

private theorem toyVariableDecode :
    SE.decPolyValue toyKey.pub toyPair (SE.zeroDecCoins toyParams) (SE.truePoint 2) = 4648 := by
  decide +kernel

example : LevelledHE.boolEval (SE.truePoint 2)
    (SE.decPoly toyKey.pub toyPair (SE.zeroDecCoins toyParams)) = 4648 := by
  rw [SE.decPoly, LevelledHE.Sanity.Transition.boolEval_multilinearOf_eq, toyVariableDecode]

end LevelledHE.Sanity.SE.Transition
