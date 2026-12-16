module

public import LevelledHE.Defs.Closed
public import LevelledHE.Lib.Lanes.ExactRead
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Sanity.Params

/-! Counts and exact distributions for the field-three draws in a closed lane. -/

@[expose] public section

namespace LevelledHE.Lib.Closed

open Cslib Cslib.Probability MvPolynomial Lib.Lanes
open scoped ENNReal

private abbrev ReadVars (π : TransitionParams) := {v : Var π // v.r = 3}

private theorem mem_fieldThreeTriple (π : TransitionParams) (v : ReadVars π) :
    v.val.val ∈ varTriplesOf π 3 := by
  have hv := TransitionParams.mem_varSet.mp v.val.property
  have hvr : v.val.r = 3 := v.property
  simp only [varTriplesOf, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1]
  refine ⟨v.val.j, ?_, v.val.a, ?_, ?_⟩
  · simpa only [hvr] using v.val.j_lt
  · have h0 : 0 < v.val.a := hv.2.2.1
    have h3 : v.val.a < 3 := hv.2.2.2.trans_le hvr.le
    omega
  · exact congrArg (fun r => (r, v.val.j, v.val.a)) hvr.symm

private def fieldThreePosition (π : TransitionParams) (v : ReadVars π) :
    Fin (varTriplesOf π 3).length :=
  ⟨(varTriplesOf π 3).idxOf v.val.val, List.idxOf_lt_length_iff.mpr (mem_fieldThreeTriple π v)⟩

private def fieldThreeEmbedding (π : TransitionParams) :
    ReadVars π ↪ Fin (varTriplesOf π 3).length where
  toFun := fieldThreePosition π
  inj' := by
    intro v w h
    have hget (v : ReadVars π) :
        (varTriplesOf π 3)[(fieldThreePosition π v).val] = v.val.val :=
      List.getElem_idxOf (fieldThreePosition π v).isLt
    exact Subtype.ext (Subtype.ext ((hget v).symm.trans ((congrArg
      (fun i : Fin (varTriplesOf π 3).length => (varTriplesOf π 3)[i.val]) h).trans (hget w))))

private def fillFieldThree {π : TransitionParams} (u : ReadVars π → Fin 3) : ReadCoins π 3 :=
  fun v => if h : v.r = 3 then u ⟨v, h⟩ else 0

private theorem derivedBitRead_fillFieldThree {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) (u : ReadCoins π 3) :
    derivedBitRead pub i (fillFieldThree fun v : ReadVars π => u v.val) = derivedBitRead pub i u := by
  unfold derivedBitRead
  rw [liftedRead, liftedRead]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v.r = 3
  · simp only [h, dite_eq_left, fillFieldThree]
  · simp only [dite_eq_right h]

private theorem derivedBit_of_read_eq {π : TransitionParams} (pub : TransitionPublic π)
    (i : Fin (4 * π.t)) {u v : ReadCoins π 3}
    (h : derivedBitRead pub i u = derivedBitRead pub i v) :
    derivedBit pub i u = derivedBit pub i v := by
  simp only [derivedBit, derivedBitPolynomial, h]

/-- The encoded list of exact field-three samples gives precisely the uniform active marginal. -/
private theorem exact_fieldThree_marginal (π : TransitionParams)
    (hfield : DrawComp.exactEval (drawField π.t 3) = (PMF.uniformOfFintype (Fin 3)).map Fin.val) :
    (DrawComp.exactEval (drawReadCoins π 3)).map
        (fun u (v : ReadVars π) => readCoinsOf π 3 u v.val) =
      PMF.uniformOfFintype (ReadVars π → Fin 3) := by
  let o := fun q : SamplerRequest => q.sampler.exact
  let xs := varTriplesOf π 3
  let e := fieldThreeEmbedding π
  let U := PMF.uniformOfFintype (Fin 3)
  have hlaw : DrawComp.exactEval (drawReadCoins π 3) =
      (PMF.pi fun _ : Fin xs.length => U).map (fun v => List.ofFn fun i => (v i).val) := by
    exact evalWith_mapM_of_pi o xs (fun _ => drawField π.t 3) (fun _ => U) (fun _ => Fin.val)
      (fun _ => hfield)
  have hval (u : Fin xs.length → Fin 3) (v : ReadVars π) :
      readCoinsOf π 3 (List.ofFn fun i => (u i).val) v.val = u (e v) := by
    apply Fin.ext
    change (List.ofFn fun i => (u i).val).getD (e v).val 0 % 3 = _
    have hi : (e v).val < (List.ofFn fun i => (u i).val).length := by
      rw [List.length_ofFn]
      exact (e v).isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn, Nat.mod_eq_of_lt (u (e v)).isLt]
  have hf : (fun u (v : ReadVars π) => readCoinsOf π 3 u v.val) ∘
      (fun (u : Fin xs.length → Fin 3) => List.ofFn fun i => (u i).val) =
      (fun u v => u (e v)) := by
    funext u v
    exact hval u v
  rw [hlaw, PMF.map_comp, hf, pi_map_coordinates, PMF.pi_uniformOfFintype]

/-- One derived ciphertext under exact field draws is distributed as the derived ciphertext
from uniform coins on all variables. Only the field-three coordinates affect its read. -/
theorem exactEval_derivedBit (π : TransitionParams) (pub : TransitionPublic π)
    (i : Fin (4 * π.t))
    (hfield : DrawComp.exactEval (drawField π.t 3) = (PMF.uniformOfFintype (Fin 3)).map Fin.val) :
    (DrawComp.exactEval (drawReadCoins π 3)).map (fun u => derivedBit pub i (readCoinsOf π 3 u)) =
      (PMF.uniformOfFintype (ReadCoins π 3)).map (derivedBit pub i) := by
  let pr := fun (u : ReadCoins π 3) (v : ReadVars π) => u v.val
  let f := derivedBit pub i ∘ fillFieldThree
  have he (u : ReadCoins π 3) : f (pr u) = derivedBit pub i u :=
    derivedBit_of_read_eq pub i (derivedBitRead_fillFieldThree pub i u)
  have hm : (PMF.uniformOfFintype (ReadCoins π 3)).map pr =
      PMF.uniformOfFintype (ReadVars π → Fin 3) := by
    change (PMF.uniformOfFintype (Var π → Fin 3)).map
      (fun x v => x ((⟨Subtype.val, Subtype.val_injective⟩ : ReadVars π ↪ Var π) v)) = _
    rw [← PMF.pi_uniformOfFintype (ι := Var π), pi_map_coordinates, PMF.pi_uniformOfFintype]
  have hleft : f ∘ (pr ∘ readCoinsOf π 3) = fun u => derivedBit pub i (readCoinsOf π 3 u) :=
    funext fun u => he (readCoinsOf π 3 u)
  have hright : f ∘ pr = derivedBit pub i := funext he
  have hmap (μ : PMF (List ℕ)) : μ.map (fun u => derivedBit pub i (readCoinsOf π 3 u)) =
      (μ.map (pr ∘ readCoinsOf π 3)).map f := by
    rw [PMF.map_comp, hleft]
  have hμ : (DrawComp.exactEval (drawReadCoins π 3)).map (pr ∘ readCoinsOf π 3) =
      (PMF.uniformOfFintype (ReadCoins π 3)).map pr :=
    (exact_fieldThree_marginal π hfield).trans hm.symm
  rw [hmap, hμ, PMF.map_comp, hright]

/-- The field-three coin list cannot be longer than the full list of indicator variables. -/
theorem fieldThreeCoinCount_le (π : TransitionParams) (h3 : 3 ∈ π.R) :
    (varTriplesOf π 3).length ≤ numVars π := by
  simp only [varTriplesOf, List.length_flatMap, List.length_map, List.length_range',
    List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, List.length_range]
  rw [Sanity.Params.numVars_eq]
  exact Finset.single_le_sum (f := fun r => π.d r * (r - 1)) (fun _ _ => Nat.zero_le _) h3

/-- Each derivation uses one capped field request for every field-three variable. -/
theorem drawDerivedBits_drawsAtMost {π : TransitionParams} {ε : ENNReal}
    (pub : TransitionPublic π)
    (h : (SamplerRequest.field π.t 3).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawDerivedBits pub)
      (4 * π.t * (varTriplesOf π 3).length) := by
  have hsingle : DrawsAtMost SamplerRequest.sampler ε (drawField π.t 3) 1 :=
    DrawsAtMost.queryBind (sampler := SamplerRequest.sampler) (SamplerRequest.field π.t 3)
      (fun o => pure (o.getD 0)) 0 h fun o _ => .pure (o.getD 0) 0
  have hlist : DrawsAtMost SamplerRequest.sampler ε (drawReadCoins π 3) (varTriplesOf π 3).length := by
    simpa only [drawReadCoins, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, mul_one] using
      drawsAtMost_mapM (varTriplesOf π 3) (fun _ => drawField π.t 3) (fun _ => 1)
        (fun _ _ => hsingle)
  have hbit (i : Fin (4 * π.t)) :
      DrawsAtMost SamplerRequest.sampler ε
        (drawReadCoins π 3 >>= fun u => pure (derivedBit pub i (readCoinsOf π 3 u)))
        (varTriplesOf π 3).length := by
    simpa only [Nat.add_zero] using drawsAtMost_bind hlist
      (fun u => DrawsAtMost.pure (derivedBit pub i (readCoinsOf π 3 u)) 0)
  simpa only [drawDerivedBits, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul,
    List.length_finRange] using
      drawsAtMost_mapM (List.finRange (4 * π.t)) _ (fun _ => (varTriplesOf π 3).length)
        (fun i _ => hbit i)

end LevelledHE.Lib.Closed

end
