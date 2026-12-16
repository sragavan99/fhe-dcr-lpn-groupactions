module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Lib.Lanes.ProductMarginal
public import LevelledHE.Lib.Lanes.Traversal

/-! The exact marginal of the lift coins actually used by a decryption read. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability
open scoped ENNReal

/-- Applying the field sampler's fallback to the exact law gives a uniform field value. -/
theorem exactEval_drawField_eq_uniform (t r : ℕ) (hr : 0 < r)
    (h₀ : (SamplerRequest.field t r).sampler.exact none = 0)
    (h₁ : ∀ a : ℕ, (SamplerRequest.field t r).sampler.exact (some a) =
      if a < r then (r : ℝ≥0∞)⁻¹ else 0) :
    DrawComp.exactEval (drawField t r) = (PMF.uniformOfFintype (Fin (max r 1))).map Fin.val := by
  classical
  have hmax : max r 1 = r := max_eq_left (Nat.succ_le_iff.mpr hr)
  let U := PMF.uniformOfFintype (Fin (max r 1))
  have hU : (SamplerRequest.field t r).sampler.exact = U.map (fun i => some i.val) := by
    ext x
    cases x with
    | none =>
      rw [h₀, PMF.map_apply]
      simp only [reduceCtorEq, ite_false, tsum_zero]
    | some a =>
      rw [h₁, PMF.map_apply]
      by_cases ha : a < r
      · let z : Fin (max r 1) := ⟨a, ha.trans_le (le_max_left _ _)⟩
        rw [tsum_eq_single z, ite_eq_left ha]
        · simp only [z, U, ite_true, PMF.uniformOfFintype_apply,
            Fintype.card_fin, hmax]
        · intro i hi
          rw [ite_eq_right]
          intro h
          exact hi (Fin.ext (Option.some.inj h).symm)
      · rw [ite_eq_right ha]
        symm
        rw [tsum_eq_zero_iff]
        intro i
        rw [ite_eq_right]
        intro h
        have hi : i.val < r := lt_of_lt_of_eq i.isLt hmax
        exact ha (lt_of_eq_of_lt (Option.some.inj h) hi)
  rw [DrawComp.exactEval, exactRun, drawField, OracleComp.evalWith_bind,
    OracleComp.evalWith_query, hU, PMF.bind_map]
  simp only [OracleComp.evalWith_pure, Function.comp_def, Option.getD_some]
  rfl

private abbrev ReadVars (π : TransitionParams) (r : π.R) := {v : Var π // v.r = (r : ℕ)}

private theorem mem_coin_key (π : TransitionParams) (P : π.P) (r : π.R) (v : ReadVars π r) :
    ((P : ℕ), (r : ℕ), v.1.1) ∈ decCoinKeys π := by
  simp only [decCoinKeys, List.mem_flatMap, List.mem_map]
  refine ⟨P, (Finset.mem_sort (· ≤ ·)).2 P.2, r, (Finset.mem_sort (· ≤ ·)).2 r.2, v.1.1, ?_, rfl⟩
  have hv := TransitionParams.mem_varSet.mp v.1.2
  have hvr := v.2
  simp only [varTriplesOf, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1]
  refine ⟨v.1.j, ?_, v.1.a, ?_, ?_⟩
  · exact (congrArg (fun s => v.1.j < π.d s) hvr).mp v.1.j_lt
  · have ha : 0 < v.1.a := hv.2.2.1
    have hlt : v.1.a < r.val := Nat.lt_of_lt_of_eq hv.2.2.2 hvr
    omega
  · change (r.val, v.1.j, v.1.a) = (v.1.r, v.1.j, v.1.a)
    exact congrArg (fun s => (s, v.1.j, v.1.a)) hvr.symm

private theorem field_prime_mem (π : TransitionParams) (i : Fin (decCoinKeys π).length) :
    ((decCoinKeys π).get i).2.1 ∈ π.R := by
  have h := List.get_mem (decCoinKeys π) i
  generalize (decCoinKeys π).get i = k at h ⊢
  simp only [decCoinKeys, List.mem_flatMap, List.mem_map] at h
  obtain ⟨P, _, r, hr, v, _, rfl⟩ := h
  exact (Finset.mem_sort (· ≤ ·)).mp hr

private noncomputable def coinPosition (π : TransitionParams) (P : π.P) (r : π.R) (v : ReadVars π r) :
    Fin (decCoinKeys π).length :=
  ⟨(decCoinKeys π).idxOf ((P : ℕ), (r : ℕ), v.1.1), List.idxOf_lt_length_iff.mpr (mem_coin_key π P r v)⟩

private theorem get_coinPosition (π : TransitionParams) (P : π.P) (r : π.R) (v : ReadVars π r) :
    (decCoinKeys π).get (coinPosition π P r v) = ((P : ℕ), (r : ℕ), v.1.1) := by
  rw [List.get_eq_getElem]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_coin_key π P r v))

private noncomputable def coinEmbedding (π : TransitionParams) (P : π.P) (r : π.R) :
    ReadVars π r ↪ Fin (decCoinKeys π).length where
  toFun := coinPosition π P r
  inj' := by
    intro v w h
    have h' := congrArg (decCoinKeys π).get h
    rw [get_coinPosition, get_coinPosition] at h'
    exact Subtype.ext (Subtype.ext (congrArg (fun k => k.2.2) h'))

private abbrev CoinType (π : TransitionParams) (i : Fin (decCoinKeys π).length) :=
  Fin (max ((decCoinKeys π).get i).2.1 1)

private theorem coinType_eq (π : TransitionParams) (P : π.P) (r : π.R) (v : ReadVars π r) :
    max ((decCoinKeys π).get (coinEmbedding π P r v)).2.1 1 = max r.val 1 := by
  change max ((decCoinKeys π).get (coinPosition π P r v)).2.1 1 = _
  rw [get_coinPosition]

private theorem exactEval_decCoins_marginal (π : TransitionParams) (P : π.P) (r : π.R)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val) :
    (DrawComp.exactEval (drawDecCoins π)).map (fun u (v : ReadVars π r) => u P r v.1) =
      PMF.uniformOfFintype (ReadVars π r → Fin (max r.val 1)) := by
  classical
  let o := fun q : SamplerRequest => q.sampler.exact
  let ks := decCoinKeys π
  let e := coinEmbedding π P r
  let p (i : Fin ks.length) : PMF (CoinType π i) := PMF.uniformOfFintype _
  let enc (i : Fin ks.length) : CoinType π i → ℕ := Fin.val
  let castCoin (v : ReadVars π r) : CoinType π (e v) ≃ Fin (max r.val 1) :=
    finCongr (coinType_eq π P r v)
  have hraw : OracleComp.evalWith o (ks.mapM fun k => drawField π.t k.2.1) =
      (PMF.pi p).map (fun x => List.ofFn fun i => enc i (x i)) :=
    evalWith_mapM_of_pi o ks (fun k => drawField π.t k.2.1) p enc
      (fun i => hfield _ (field_prime_mem π i))
  have hcoin (x : ∀ i : Fin ks.length, CoinType π i) (v : ReadVars π r) :
      decCoinsOf π (List.ofFn fun i => enc i (x i)) P r v.1 = castCoin v (x (e v)) := by
    apply Fin.ext
    change (List.ofFn fun i => enc i (x i)).getD (e v).val 0 % max r.val 1 = (castCoin v (x (e v))).val
    have hi : (e v).val < (List.ofFn fun i => enc i (x i)).length := by
      rw [List.length_ofFn]
      exact (e v).isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    change (x (e v)).val % max r.val 1 = (x (e v)).val
    apply Nat.mod_eq_of_lt
    rw [← coinType_eq π P r v]
    exact (x (e v)).isLt
  change (OracleComp.evalWith o (drawDecCoins π)).map _ = _
  rw [drawDecCoins, OracleComp.evalWith_bind, hraw]
  simp only [OracleComp.evalWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
  change (PMF.pi p).map (fun x (v : ReadVars π r) => decCoinsOf π (List.ofFn fun i => enc i (x i)) P r v.1) = _
  simp only [hcoin]
  change ((PMF.pi p).map ((fun x v => castCoin v (x v)) ∘ (fun x v => x (e v)))) = _
  rw [← PMF.map_comp, pi_map_coordinates, ← PMF.pi_map, ← PMF.pi_uniformOfFintype]
  congr 1
  funext v
  exact PMF.uniformOfFintype_map_equiv (castCoin v)

private def fillReadCoins {π : TransitionParams} {r : π.R}
    (u : ReadVars π r → Fin (max r.val 1)) : ReadCoins π r :=
  fun v => if h : v.r = (r : ℕ) then u ⟨v, h⟩ else 0

private theorem liftedRead_eq_fillReadCoins {π : TransitionParams} (pub : TransitionPublic π)
    (r : π.R) (ω : Fin (4 * π.t) → ZMod r.val) (u : ReadCoins π r) :
    liftedRead pub r ω (fillReadCoins fun v : ReadVars π r => u v.1) = liftedRead pub r ω u := by
  rw [liftedRead, liftedRead]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v.r = (r : ℕ)
  · simp only [h, dite_eq_left, fillReadCoins]
  · simp only [dite_eq_right h]

/-- An exact read has the law of `liftedRead` at uniform coins, even though the tape sampled by
`drawDecCoins` only contains the coordinates used by each read. -/
theorem exactEval_decRead (π : TransitionParams) (pub : TransitionPublic π) (c : ZMod (pub.N ^ 2))
    (P : π.P) (r : π.R)
    (hfield : ∀ s ∈ π.R, DrawComp.exactEval (drawField π.t s) =
      (PMF.uniformOfFintype (Fin (max s 1))).map Fin.val) :
    (DrawComp.exactEval (drawDecCoins π)).map (decRead pub c P r) =
      (PMF.uniformOfFintype (ReadCoins π r)).map
        (liftedRead pub r fun i => (checksumWeights π pub.N c P i : ZMod r.val)) := by
  classical
  let f := liftedRead pub r fun i => (checksumWeights π pub.N c P i : ZMod r.val)
  let enc : (ReadVars π r → Fin (max r.val 1)) → MvPolynomial (Var π) ℤ := f ∘ fillReadCoins
  let e : ReadVars π r ↪ Var π := ⟨Subtype.val, Subtype.val_injective⟩
  have hu : (PMF.uniformOfFintype (ReadCoins π r)).map (fun (x : ReadCoins π r) v => x (e v)) =
      PMF.uniformOfFintype (ReadVars π r → Fin (max r.val 1)) := by
    rw [← PMF.pi_uniformOfFintype (ι := Var π), pi_map_coordinates, PMF.pi_uniformOfFintype]
  calc
    _ = ((DrawComp.exactEval (drawDecCoins π)).map (fun u (v : ReadVars π r) => u P r v.1)).map enc := by
      rw [PMF.map_comp]
      congr 1
      funext u
      exact (liftedRead_eq_fillReadCoins pub r _ (u P r)).symm
    _ = ((PMF.uniformOfFintype (ReadCoins π r)).map (fun (x : ReadCoins π r) v => x (e v))).map enc := by
      rw [exactEval_decCoins_marginal π P r hfield, hu]
    _ = _ := by
      rw [PMF.map_comp]
      congr 1
      funext u
      exact liftedRead_eq_fillReadCoins pub r _ u

end LevelledHE.Lib.Lanes

end
