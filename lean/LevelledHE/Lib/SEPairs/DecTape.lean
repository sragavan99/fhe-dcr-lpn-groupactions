module

public import LevelledHE.Lib.SEPairs.ReadLaws
public import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.SEPairs

open Cslib Cslib.Probability
open scoped ENNReal

private noncomputable abbrev cappedRequestLaw (q : SE.SamplerRequest) := ProbComp.eval q.sampler.run

private def rangeCoin (r a : ℕ) : Fin (max r 1) :=
  ⟨a % max r 1, Nat.mod_lt _ (lt_max_of_lt_right Nat.one_pos)⟩

private noncomputable def rangeCoinLaw (t r : ℕ) : PMF (Fin (max r 1)) :=
  (OracleComp.evalWith cappedRequestLaw (SE.drawRange t r)).map (rangeCoin r)

private theorem capped_drawRange_as_map {t r : ℕ} (ht : 64 ≤ t) (hr : r.Prime) :
    OracleComp.evalWith cappedRequestLaw (SE.drawRange t r) = (rangeCoinLaw t r).map Fin.val := by
  let law := OracleComp.evalWith cappedRequestLaw (SE.drawRange t r)
  have hlaw : law = (ProbComp.eval (SE.SamplerRequest.range t r).sampler.run).map
      (fun a => a.getD 0) := by
    simp only [law, SE.drawRange, ite_eq_right hr.one_lt.not_ge, SE.DrawComp.ofPartI,
      OracleComp.evalWith_substitute, drawField, OracleComp.evalWith_bind, OracleComp.evalWith_query,
      OracleComp.evalWith_pure, SE.SamplerRequest.ofPartI]
    rfl
  change law = (law.map (rangeCoin r)).map Fin.val
  rw [PMF.map_comp]
  conv_lhs => rw [← PMF.map_id law]
  symm
  apply PMF.map_congr_on_support
  intro a ha
  have hlt : a < r := by
    rw [hlaw, PMF.mem_support_map_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    cases b with
    | none => exact hr.pos
    | some b =>
      change b < r
      by_contra h
      rw [PMF.mem_support_iff, show ((SE.SamplerRequest.range t r).sampler) =
          (LevelledHE.SamplerRequest.field t r).sampler from rfl,
        (Samplers.field_sampler t r ht hr).2.2, ite_eq_right h, mul_zero] at hb
      exact hb rfl
  exact Nat.mod_eq_of_lt (hlt.trans_le (le_max_left ..))

private theorem mem_se_coinKey (π : SE.TransitionParams) (P : π.P) (r : π.R) (i : SE.Var π) :
    (P.val, r.val, i.val) ∈ SE.decCoinKeys π := by
  simp only [SE.decCoinKeys, List.mem_flatMap, List.mem_map]
  exact ⟨P.val, (Finset.mem_sort (· ≤ ·)).2 P.2,
    r.val, (Finset.mem_sort (· ≤ ·)).2 r.2, i.val, List.mem_range.mpr i.isLt, rfl⟩

private def coinPos (π : SE.TransitionParams) (P : π.P) (r : π.R) (i : SE.Var π) :
    Fin (SE.decCoinKeys π).length :=
  ⟨(SE.decCoinKeys π).idxOf (P.val, r.val, i.val),
    List.idxOf_lt_length_iff.mpr (mem_se_coinKey π P r i)⟩

private theorem get_coinPos (π : SE.TransitionParams) (P : π.P) (r : π.R) (i : SE.Var π) :
    (SE.decCoinKeys π).get (coinPos π P r i) = (P.val, r.val, i.val) :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_se_coinKey π P r i))

private def coinEmbed (π : SE.TransitionParams) (P : π.P) (r : π.R) :
    SE.Var π ↪ Fin (SE.decCoinKeys π).length where
  toFun := coinPos π P r
  inj' i j h := by
    have he := congrArg (SE.decCoinKeys π).get h
    rw [get_coinPos, get_coinPos] at he
    exact Fin.ext (congrArg (fun k => k.2.2) he)

private theorem coinKey_R_mem (π : SE.TransitionParams) (i : Fin (SE.decCoinKeys π).length) :
    ((SE.decCoinKeys π).get i).2.1 ∈ π.R := by
  have h := List.get_mem (SE.decCoinKeys π) i
  generalize (SE.decCoinKeys π).get i = k at h ⊢
  simp only [SE.decCoinKeys, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, s, hs, _, _, rfl⟩ := h
  exact (Finset.mem_sort (· ≤ ·)).mp hs

/-- A block projected from the capped decryption tape has exactly the sequential
`drawReadCoins` law. This uses the injective coordinate selection of Part I's
`Lib.Lanes.pi_map_coordinates`, without replacing capped draws by uniform draws. -/
theorem capped_decCoins_marginal {π : SE.TransitionParams} (ht : 64 ≤ π.t)
    (hprime : ∀ r ∈ π.R, r.Prime) (P : π.P) (r : π.R) :
    (ProbComp.eval (SE.DrawComp.run (SE.drawDecCoins π))).map (fun u => u P r) =
      ProbComp.eval (SE.DrawComp.run (SE.drawReadCoins π r)) := by
  let ks := SE.decCoinKeys π
  let e := coinEmbed π P r
  let R (i : Fin ks.length) := (ks.get i).2.1
  let U (i : Fin ks.length) := rangeCoinLaw π.t (R i)
  let encode (i : Fin ks.length) := @Fin.val (max (R i) 1)
  have hre (v : SE.Var π) : R (e v) = r.val := by
    change ((SE.decCoinKeys π).get (coinPos π P r v)).2.1 = r.val
    rw [get_coinPos]
  let castCoin (i : SE.Var π) : Fin (max (R (e i)) 1) → Fin (max r.val 1) :=
    Fin.cast (congrArg (max · 1) (hre i))
  have hstep (i : Fin ks.length) :
      OracleComp.evalWith cappedRequestLaw (SE.drawRange π.t (R i)) = (U i).map (encode i) :=
    capped_drawRange_as_map ht (hprime (R i) (coinKey_R_mem π i))
  have hraw : OracleComp.evalWith cappedRequestLaw (ks.mapM fun k => SE.drawRange π.t k.2.1) =
      (PMF.pi U).map (fun u => List.ofFn fun i => encode i (u i)) :=
    Lanes.evalWith_mapM_of_pi cappedRequestLaw ks _ U encode hstep
  have hdecode (u : ∀ i : Fin ks.length, Fin (max (R i) 1)) (i : SE.Var π) :
      SE.decCoinsOf π (List.ofFn fun j => encode j (u j)) P r i = castCoin i (u (e i)) := by
    apply Fin.ext
    change (List.ofFn fun j => encode j (u j)).getD (e i).val 0 % max r.val 1 = (u (e i)).val
    have hidx : (e i).val < (List.ofFn fun j => encode j (u j)).length := by simpa only [List.length_ofFn] using (e i).isLt
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_ofFn]
    exact Nat.mod_eq_of_lt (by rw [← hre i]; exact (u (e i)).isLt)
  have hfield (i : SE.Var π) : (U (e i)).map (castCoin i) = rangeCoinLaw π.t r := by
    have hlaw : OracleComp.evalWith cappedRequestLaw (SE.drawRange π.t (R (e i))) =
        OracleComp.evalWith cappedRequestLaw (SE.drawRange π.t r) := by rw [hre]
    simp only [U, rangeCoinLaw, PMF.map_comp, hlaw]
    congr 1
    funext a
    exact Fin.ext (by simp only [Function.comp_apply, castCoin, Fin.val_cast, rangeCoin, hre])
  simp only [eval_seDraw]
  change (OracleComp.evalWith cappedRequestLaw (SE.drawDecCoins π)).map _ =
    OracleComp.evalWith cappedRequestLaw (SE.drawReadCoins π r)
  rw [SE.drawDecCoins, bind_pure_comp, OracleComp.evalWith_map]
  change ((OracleComp.evalWith cappedRequestLaw (ks.mapM fun k => SE.drawRange π.t k.2.1)).map
    (SE.decCoinsOf π)).map (fun u => u P r) = _
  simp only [hraw, PMF.map_comp, Function.comp_def]
  change (PMF.pi U).map (fun u i => SE.decCoinsOf π (List.ofFn fun j => encode j (u j)) P r i) = _
  simp only [hdecode]
  rw [evalWith_drawReadCoins_of_map cappedRequestLaw π r (rangeCoinLaw π.t r)
    (capped_drawRange_as_map ht (hprime r r.2))]
  change (PMF.pi U).map ((fun u i => castCoin i (u i)) ∘ (fun u i => u (e i))) = _
  rw [← PMF.map_comp, Lanes.pi_map_coordinates, ← PMF.pi_map]
  congr 1
  exact funext hfield

end LevelledHE.Lib.SEPairs

end
