module

public import LevelledHE.Lib.SecurityFill.MaskMachine
public import LevelledHE.Lib.EvidenceAlt.MaskProjection
import LevelledHE.Lib.CostsAlt.MaskMachineBody
import LevelledHE.Lib.Secure.DrawCount
import LevelledHE.Sanity.Chain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Cslib.Probability
open Lib.Security Lib.SecurityAlt Lib.Secure Lib.Efficiency Lib.EfficiencyAlt
open Lib.CostsAlt (maskMachineTable_eq maskMachineView_eq)
open Lib.EvidenceAlt (maskViewShift maskJointOutput)

private theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
    List.getElem_map, List.getElem_range]

private theorem getD_of_collected_range {α β : Type} {n i : ℕ} (hi : i < n)
    {f : ℕ → DrawComp α} {g : α → Option β} {xs : List α} {ys : List β} (d : β)
    (hx : xs ∈ OracleComp.supportWith (fun q : SamplerRequest => q.sampler.run.eval.support)
      ((List.range n).mapM f)) (hy : xs.mapM g = some ys) :
    ∃ x ∈ OracleComp.supportWith (fun q : SamplerRequest => q.sampler.run.eval.support) (f i),
      g x = some (ys.getD i d) := by
  have hxs := Sanity.Chain.forall₂_of_mem_supportWith_mapM f (List.range n) xs hx
  have hys := List.mapM_eq_some_iff_forall₂.mp hy
  have hlen : xs.length = n := by simpa only [List.length_range] using hxs.length_eq.symm
  have hlen' : ys.length = n := hys.length_eq.symm.trans hlen
  have hx' : i < xs.length := hlen ▸ hi
  have hy' : i < ys.length := hlen' ▸ hi
  have hidx : i < (List.range n).length := by simpa only [List.length_range] using hi
  have hchoice := Sanity.Chain.forall₂_getElem hxs i hidx hx'
  have hcollected := Sanity.Chain.forall₂_getElem hys i hx' hy'
  rw [List.getElem_range] at hchoice
  rw [List.getD_eq_getElem _ _ hy']
  exact ⟨xs[i], hchoice, hcollected⟩

private theorem factors_in_maskTable (P : SchemeParams) (v L : ℕ)
    {raw : KeyGenOptionalFactors} {table : KeyGenFactorTables}
    (hr : raw ∈ (drawModulusTable L P.Gamma (.boundary 0) (drawModulus P.t v)
      (drawModulus P.t v)).run.eval.support)
    (hc : collectModulusTable raw = some table) {place : ModulusPlace}
    (hp : place.Valid L P.Gamma) :
    some (rawFactorsAt table place) ∈
      OracleComp.supportWith (fun q : SamplerRequest => q.sampler.run.eval.support)
        (drawModulus P.t v) := by
  rw [Sanity.Samplers.support_run, drawModulusTable_same] at hr
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨bn, hb, ins, hi, rfl⟩ := hr
  obtain ⟨hbn, hins⟩ := (collectModulusTable_eq_some (bn, ins) table).mp hc
  cases place with
  | boundary i =>
    obtain ⟨x, hx, he⟩ := getD_of_collected_range (Nat.lt_succ_of_le hp) (0, 0) hb hbn
    exact he ▸ hx
  | inner i h =>
    obtain ⟨row, hrow, he⟩ := getD_of_collected_range hp.1 [] hi hins
    obtain ⟨x, hx, hval⟩ := getD_of_collected_range hp.2 (0, 0) hrow he
    exact hval ▸ hx

private theorem prime_pair_of_maskDraw {t v : ℕ} {pq : KeyGenFactors}
    (h : some pq ∈ OracleComp.supportWith (fun q : SamplerRequest => q.sampler.run.eval.support)
      (drawModulus t v)) : pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨a, hb, h⟩ := h
    cases a with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa using h
      subst pq
      have hp := Sanity.Samplers.good_of_mem_support_prime ha
      have hq := Sanity.Samplers.good_of_mem_support_prime hb
      exact ⟨hp.1, hq.1, fun e => hq.2 (congrArg some e.symm)⟩

private theorem maskMachineShift_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables)
    (he : exponentFromFactors P.toTransitionParams.Q (rawFactorsAt table (.inner s.layer s.transition)) =
      decExp (rawTableModulus table.1 table.2 (.inner s.layer s.transition)) P.toTransitionParams.Q) :
    machineMaskShift (maskCoordinates s) (maskPlannedState (maskMachinePlan P v L b s) table) =
      maskShift P.t ((decExp (rawTableModulus table.1 table.2 (.inner s.layer s.transition))
        P.toTransitionParams.Q).testBit) := by
  simp only [machineMaskShift, machineMaskExponent, maskCoordinates, maskPlannedState, maskMachinePlan,
    show factorsAtCode table (true, s.layer, s.transition) = rawFactorsAt table (.inner s.layer s.transition)
      from rfl, he]

private theorem maskViewShift_on_body (P : SchemeParams) (L : ℕ) (b : Bool) (s : MaskSlot)
    (table : KeyGenFactorTables) (hs : s.Valid P L)
    {v : View} (hv : v ∈ (drawPaillierBody P L b (s.index P) (rawTableModulus table.1 table.2)
      (rawTableModulus table.1 table.2) (ordinaryCipherRule P (s.index P))).run.eval.support) :
    maskViewShift P s v = maskShift P.t
      ((decExp (rawTableModulus table.1 table.2 (.inner s.layer s.transition)) P.toTransitionParams.Q).testBit) := by
  have hv' := Sanity.Chain.mem_supportWith_of_run hv
  unfold drawPaillierBody at hv'
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv'
  obtain ⟨c, -, layers, -, rfl⟩ := hv'
  unfold maskViewShift
  let inner i := (List.range P.Gamma).map
    (fun h => rawTableModulus table.1 table.2 (transitionModulusPlace P i h))
  change maskShift P.t
    (decExp (((List.range L).map inner).getD s.layer [] |>.getD s.transition 0)
      P.toTransitionParams.Q).testBit = _
  rw [getD_map_range _ _ hs.1]
  unfold inner
  rw [getD_map_range _ _ hs.2.1, transitionModulusPlace, ite_eq_left hs.2.1]

/-- Capped execution agrees with the ordinary capped hybrid projected onto its joint mask output. -/
theorem eval_drawMaskMachine_eq (S : LevelledSetup) (lam L : ℕ) (b : Bool) (s : MaskSlot)
    (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L) :
    let P := S.prm lam
    (drawMaskMachine (maskCoordinates s, maskMachinePlan P (logLam lam) L b s)).run.eval =
      (chainHybrid S lam L b (s.index P)).run.eval.map (maskJointOutput P s) := by
  let P := S.prm lam
  let plan := maskMachinePlan P (logLam lam) L b s
  let p := drawModulus P.t (logLam lam)
  let rawDraw := drawModulusTable L P.Gamma (.boundary 0) p p
  change (drawMaskMachine (maskCoordinates s, plan)).run.eval =
    (chainHybrid S lam L b (s.index P)).run.eval.map (maskJointOutput P s)
  rw [chainHybrid_eq_drawPaillierBody, ite_eq_left hTests]
  simp only [drawMaskMachine, drawRun_bind, ProbComp.eval_bind, PMF.map_bind]
  rw [show drawPaillierMachineTable plan.1 = rawDraw from maskMachineTable_eq P (logLam lam) L b s]
  apply PMF.bind_congr_on_support
  intro raw hr
  split
  · next bs ins hb hi =>
    have hk : collectModulusTable raw = some (bs, ins) :=
      (collectModulusTable_eq_some _ _).mpr ⟨hb, hi⟩
    have hexp (place : ModulusPlace) (hp : place.Valid L P.Gamma) (Q : ℕ) :
        exponentFromFactors Q (rawFactorsAt (bs, ins) place) =
          decExp (rawTableModulus bs ins place) Q := by
      rw [rawTableModulus_eq_modOf (bs, ins) place]
      exact exponentFromFactors_eq Q (prime_pair_of_maskDraw (factors_in_maskTable P (logLam lam) L hr hk hp))
    simp only [hk, Option.elim_some, drawMaskMachineBody, drawRun_map, ProbComp.eval_map]
    change ((drawMachineView (maskPlannedState plan (bs, ins))).run.eval.map _) = _
    rw [maskMachineView_eq P (logLam lam) L b s (bs, ins) hexp]
    apply PMF.map_congr_on_support
    intro view hv
    have hsource := maskMachineShift_eq P (logLam lam) L b s (bs, ins)
      (hexp (.inner s.layer s.transition) ⟨hs.1, hs.2.1⟩ P.toTransitionParams.Q)
    have hshift := maskViewShift_on_body P L b s (bs, ins) hs hv
    change machineMaskPack (maskCoordinates s) view (machineMaskShift (maskCoordinates s)
      (maskPlannedState plan (bs, ins))) = maskJointOutput P s view
    rw [hsource, maskJointOutput, hshift]
    rfl
  · next habsent =>
    have hn : collectModulusTable raw = none := by
      cases hc : collectModulusTable raw with
      | none => rfl
      | some out =>
        obtain ⟨hb, hi⟩ := (collectModulusTable_eq_some raw out).mp hc
        exact (habsent out.1 out.2 hb hi).elim
    simp only [hn, Option.elim_none, drawRun_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl


end LevelledHE.Lib.SecurityFill

end
