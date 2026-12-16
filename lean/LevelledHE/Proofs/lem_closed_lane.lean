module

public import LevelledHE.Statements.lem_closed_lane
public import LevelledHE.Proofs.lem_derived_bits
public import LevelledHE.Proofs.lem_recurrence
public import LevelledHE.Proofs.lem_samplers
public import LevelledHE.Lib.Closed.DerivedDraws
public import LevelledHE.Lib.Closed.LaneCircuit
public import LevelledHE.Lib.Lanes.ExactRun
public import CslibFrontier.Probability.PMF.ToReal

/-! One closed lane with exact-read failure and capped-draw coupling. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Lib.Closed Lib.Lanes
open scoped ENNReal

private def CorrectDerivedBits {π : TransitionParams} (N : ℕ) (inputs : List ℕ) : Prop :=
  inputs.length = 4 * π.t ∧ ∀ i : Fin (4 * π.t),
    EncryptsBit N (inputs.getD i 0) (exponentBits π N i) (1 / (2 * Nstar π.t))

private theorem exact_derived_inputs_failure {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam)
    (key : TransitionKey (params α θ δ' lam).toTransitionParams) (hkey : key.IsClosed)
    (hfield : DrawComp.exactEval (drawField (params α θ δ' lam).t 3) =
      (PMF.uniformOfFintype (Fin 3)).map Fin.val) :
    let P := params α θ δ' lam
    let π := P.toTransitionParams
    Pr[DrawComp.exactEval (drawDerivedBits key.pub), {B | ¬ CorrectDerivedBits (π := π) key.pub.N B}]
      ≤ (4 * π.t : ℕ) * (2 / (P.Xi : ℝ)) := by
  let P := params α θ δ' lam
  let π := P.toTransitionParams
  let N := key.pub.N
  let d := 4 * π.t
  let o := fun q : SamplerRequest => q.sampler.exact
  let xs := List.finRange d
  let f := fun i : Fin d => drawReadCoins π 3 >>= fun u =>
    pure (derivedBit key.pub i (readCoinsOf π 3 u))
  let μ := DrawComp.exactEval (drawDerivedBits key.pub)
  let bad (i : Fin d) : Set ℕ := {c | ¬ EncryptsBit N c (exponentBits π N i) (1 / (2 * Nstar π.t))}
  let E (i : Fin d) : Set (List ℕ) := {B | B.getD i 0 ∈ bad i}
  have hpoint (i : Fin d) : Pr[μ, E i] ≤ 2 / (P.Xi : ℝ) := by
    let j : Fin xs.length := ⟨i, by simpa only [xs, List.length_finRange] using i.isLt⟩
    have hej : xs.get j = i := by
      rw [List.get_eq_getElem]
      exact Fin.ext (congrArg Fin.val (List.getElem_finRange j.isLt))
    have hm : μ.map (fun B => B.getD i 0) = OracleComp.evalWith o (f i) := by
      change (OracleComp.evalWith o (xs.mapM f)).map (fun B => B.getD j 0) = _
      rw [evalWith_mapM_getD o xs f 0 j, hej]
    change Pr[μ, (fun B => B.getD i 0) ⁻¹' bad i] ≤ _
    rw [← PMF.toOuterMeasure_map_apply, hm]
    have hmap : OracleComp.evalWith o (f i) =
        (PMF.uniformOfFintype (ReadCoins π 3)).map (derivedBit key.pub i) := by
      have h := exactEval_derivedBit π key.pub i hfield
      change (OracleComp.evalWith o (drawReadCoins π 3)).map _ = _ at h
      dsimp only [f]
      rw [OracleComp.evalWith_bind]
      simp only [OracleComp.evalWith_pure]
      exact h
    rw [hmap, PMF.toOuterMeasure_map_apply]
    obtain ⟨hBits, hFail, hBound⟩ := lem_derived_bits α θ δ' lam htests key hkey i
    refine (PMF.toOuterMeasure_toReal_mono _ (t := {u | ¬ IntervalEvent key 3 (derivedBitRead key.pub i u)}) ?_).trans
      (hFail.trans hBound.le)
    intro u hu hui
    exact hu ⟨(hBits u).2.2.1, ((hBits u).2.2.2.2 hui).2.2.2⟩
  change Pr[μ, {B | ¬ CorrectDerivedBits (π := π) N B}] ≤ (d : ℕ) * (2 / (P.Xi : ℝ))
  calc
    _ ≤ Pr[μ, ⋃ i, E i] := by
      apply PMF.toOuterMeasure_toReal_mono_on_support
      intro B hB hbad
      have hlen : B.length = d := by
        have hlen := length_of_mem_evalWith_mapM o xs f hB
        simpa only [xs, List.length_finRange] using hlen
      by_contra hn
      apply hbad
      refine ⟨hlen, fun i => ?_⟩
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨i, h⟩)
    _ ≤ ∑ i, Pr[μ, E i] := prob_iUnion_le_sum μ E
    _ ≤ ∑ _ : Fin d, 2 / (P.Xi : ℝ) := Finset.sum_le_sum fun i _ => hpoint i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem drawBudget_arithmetic (H K V : ℕ) (hH : 1 ≤ H) :
    K * V + H * (2 * (K * V)) ≤ 3 * H * K * V := by
  have h := Nat.mul_le_mul_right (K * V) hH
  calc
    _ ≤ H * (K * V) + H * (2 * (K * V)) := Nat.add_le_add_right (by simpa using h) _
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem lem_closed_lane : Statements.lem_closed_lane := by
  intro S hgen lam htests key hkey ty selected hselected hshape
  let P := S.prm lam
  let π := S.tp lam
  let N := key.pub.N
  let C := S.closedLaneCircuit lam N ty selected
  let x := List.ofFn (exponentBits π N)
  let hnum := 4 * π.t
  let prog := S.closedLaneWithSelections lam key.pub ty selected
  let bad : Set ℕ := {c | ¬ (IsUnit (c : ZMod (N ^ 2)) ∧
    decodedBit N c = (C.valuesAt x P.Gamma).getD 0 false)}
  let cap := 3 * P.H * P.Kstar * numVars π
  let ε := ((2 : ENNReal) ^ (P.t ^ 2))⁻¹
  change DrawsAtMost SamplerRequest.sampler ε prog cap ∧ Pr[ProbComp.eval prog.run, bad] < 1 / 1024
  obtain ⟨ha, hP, _, _⟩ := (lem_admissible S.alpha S.theta S.delta' lam).2 htests
  have h3 : 3 ∈ π.R := by
    obtain ⟨l, hl⟩ := Sanity.Params.Rlist_cons S.alpha S.theta S.delta' lam
    exact List.mem_toFinset.mpr (hl ▸ List.mem_cons_self)
  have hmod : IsModulus π.t N := hkey.1.modulus
  obtain ⟨hlevels, hinputs, hsize, hWell, hwidth, _⟩ :=
    closedLaneCircuit_spec S hgen lam N htests.t_ge hmod ty selected hselected
      (fun B hB => (hshape B hB).1)
  have hWidth : C.width P.Gamma = 1 := hlevels ▸ hwidth
  have ht : 1 ≤ P.t := by
    have h64 : 64 ≤ P.t := htests.t_ge
    omega
  have hH : 1 ≤ P.H := by
    change 1 ≤ (params S.alpha S.theta S.delta' lam).H
    rw [Sanity.Params.H_eq]
    change 1 ≤ 1201 * P.t * (16 * P.t ^ 2 + 1) ^ 3 * P.Gamma
    have hGamma : 0 < P.Gamma := gamma_pos S.alpha S.theta S.delta' lam
    exact Nat.succ_le_of_lt (by positivity)
  have hK : π.K ≤ P.Kstar := by
    rw [TransitionParams.K, ← Finset.card_range P.Kstar]
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (hP p hp))
  have hR : π.R.card = P.Rlist.length :=
    List.toFinset_card_of_nodup
      ((Sanity.Params.lists_sorted S.alpha S.theta S.delta' lam).2.imp ne_of_lt)
  have htK : hnum ≤ P.Kstar := by
    change 4 * (params S.alpha S.theta S.delta' lam).t ≤ (params S.alpha S.theta S.delta' lam).Kstar
    rw [Sanity.Params.Kstar_eq]
    change 4 * P.t ≤ 2 ^ 14 * P.t ^ 2
    rw [sq, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hp : 1 ≤ P.t := ht
    omega
  have hfieldCap : ∀ r ∈ π.R, (SamplerRequest.field π.t r).sampler.exhaustion ≤ ε := by
    intro r hr
    have hl : r ∈ P.Rlist := List.mem_toFinset.mp hr
    have hlt := lem_samplers.2.2.2.1 S.alpha S.theta S.delta' lam htests.t_ge r hl
    exact (lem_samplers.2.2.1 P.t r htests.t_ge (ha.oddPrime_R r hr).1 hlt).2.1.le
  let fieldExact (r : ℕ) (hr : r ∈ π.R) : DrawComp.exactEval (drawField π.t r) =
      (PMF.uniformOfFintype (Fin (max r 1))).map Fin.val := by
    have hp := (ha.oddPrime_R r hr).1
    obtain ⟨h0, h1⟩ := lem_samplers.2.2.2.2.2.2.2.2.2.2.2 π.t r hp
    exact exactEval_drawField_eq_uniform π.t r hp.pos h0 h1
  have hbudget : DrawsAtMost SamplerRequest.sampler ε prog cap := by
    have hrun := drawsAtMost_bind (drawDerivedBits_drawsAtMost key.pub (hfieldCap 3 h3))
      (laneRun_drawsAtMost hfieldCap P.Gamma (fun _ => key.pub) C)
    apply drawsAtMost_mono hrun
    rw [length_decCoinKeys]
    calc
      hnum * (varTriplesOf π 3).length + C.size * (2 * (π.K * numVars π))
        ≤ P.Kstar * numVars π + P.H * (2 * (P.Kstar * numVars π)) :=
          Nat.add_le_add (Nat.mul_le_mul htK (fieldThreeCoinCount_le π h3))
            (Nat.mul_le_mul hsize (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)))
      _ ≤ cap := drawBudget_arithmetic P.H P.Kstar (numVars π) hH
  refine ⟨hbudget, ?_⟩
  let β : ℝ := 2 / (P.Xi : ℝ)
  have hβ : 0 ≤ β := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  let q := 2 * C.size * π.K * π.R.card
  let keys : ℕ → TransitionKey π := fun _ => key
  have hsingle (inputs : List ℕ) (hi : CorrectDerivedBits (π := π) N inputs) :
      Pr[DrawComp.exactEval (laneRun π P.Gamma (fun _ => key.pub) C inputs), bad] ≤ (q : ℕ) * β := by
    have hreads := exact_run_read_failure_le π C inputs keys β hβ fieldExact
      (fun h _ r ω => ((lem_interval_failure π ha key hkey.1).1 r r.2 ω).trans
        (readFailureBound_lt_two_div_Xi htests r.2 ha).le)
    have hx : x.length = C.inputs := List.length_ofFn.trans hinputs.symm
    have hin : inputs.length = C.inputs := hi.1.trans hinputs.symm
    have henc (i : ℕ) (hix : i < C.inputs) :
        EncryptsBit N (inputs.getD i 0) (x.getD i false) (1 / (2 * Nstar π.t)) := by
      let k : Fin hnum := ⟨i, by change i < 4 * (S.tp lam).t; rw [← hinputs]; exact hix⟩
      have he : x.getD i false = exponentBits π N k := by
        rw [List.getD_eq_getElem _ _ (hx.symm ▸ hix)]
        exact List.getElem_ofFn _
      rw [he]
      exact hi.2 k
    have hrec := lem_recurrence π ha P.Gamma (errorBound_gamma_le htests) C hWell hlevels hWidth
      (fun _ => N) keys hmod (fun _ _ => ⟨hkey.1, rfl, hkey.2⟩) x inputs hx hin henc
    have hmap : DrawComp.exactEval (laneRun π P.Gamma (fun _ => key.pub) C inputs) =
        (DrawComp.exactEval (drawRunCoins π C)).map
          (fun u => (runSlots (fun _ => key.pub) C inputs u P.Gamma).getD 0 0) := by
      simp only [laneRun, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map, Function.comp_def]
      rfl
    rw [hmap, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure_toReal_mono _ (t := {u | ¬ RunReadsInInterval keys C inputs u}) ?_).trans hreads
    intro u hbad hgood
    have hr := (hrec u hgood P.Gamma le_rfl).2 0 (hWidth ▸ Nat.zero_lt_one)
    exact hbad ⟨hr.1.1, hr.2.2⟩
  have hDerived : Pr[DrawComp.exactEval (drawDerivedBits key.pub),
      {B | ¬ CorrectDerivedBits (π := π) N B}] ≤ (hnum : ℝ) * β :=
    exact_derived_inputs_failure htests key hkey (fieldExact 3 h3)
  have hexact : Pr[DrawComp.exactEval prog, bad] ≤ (hnum + q : ℕ) * β := by
    have hstep := prob_bind_le_add (DrawComp.exactEval (drawDerivedBits key.pub))
      (fun inputs => DrawComp.exactEval (laneRun π P.Gamma (fun _ => key.pub) C inputs))
      {B | ¬ CorrectDerivedBits (π := π) N B} bad
      (mul_nonneg (Nat.cast_nonneg q) hβ) (fun inputs _ hgood => hsingle inputs (not_not.mp hgood))
    have hprog : DrawComp.exactEval prog = (DrawComp.exactEval (drawDerivedBits key.pub)).bind
        (fun inputs => DrawComp.exactEval (laneRun π P.Gamma (fun _ => key.pub) C inputs)) := by
      exact OracleComp.evalWith_bind _ _ _
    rw [hprog]
    have hsum : (hnum : ℝ) * β + (q : ℝ) * β = ((hnum + q : ℕ) : ℝ) * β := by
      push_cast
      exact (add_mul ..).symm
    calc
      _ ≤ Pr[DrawComp.exactEval (drawDerivedBits key.pub),
          {B | ¬ CorrectDerivedBits (π := π) N B}] + (q : ℝ) * β := hstep
      _ ≤ (hnum : ℝ) * β + (q : ℝ) * β := add_le_add_left hDerived _
      _ = _ := hsum
  have hnumq : hnum + q ≤ 3 * P.H * P.Kstar * P.Rlist.length := by
    have hq : q ≤ 2 * P.H * P.Kstar * P.Rlist.length := by
      dsimp only [q]
      rw [hR]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsize) hK)
    have hRn : 1 ≤ P.Rlist.length := List.length_pos_of_mem (List.mem_toFinset.mp h3)
    have hlarge : P.Kstar ≤ P.H * P.Kstar * P.Rlist.length :=
      (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ hRn)
    exact (Nat.add_le_add (htK.trans hlarge) hq).trans_eq (by ring)
  have hreadBound : ((hnum + q : ℕ) : ℝ) * β ≤ 3 / 8192 := by
    have hXi : 0 < P.Xi := by
      change 0 < (params S.alpha S.theta S.delta' lam).Xi
      rw [Sanity.Params.Xi_eq]
      change 0 < 2 ^ 14 * P.H * P.Kstar * P.Rlist.length
      have hKp : 0 < P.Kstar := (show 0 < hnum from Nat.mul_pos (by decide) ht).trans_le htK
      have hRn : 0 < P.Rlist.length := List.length_pos_of_mem (List.mem_toFinset.mp h3)
      positivity
    have heq : ((3 * P.H * P.Kstar * P.Rlist.length : ℕ) : ℝ) * β = 3 / 8192 := by
      unfold β
      have hXi' : 0 < (P.Xi : ℝ) := by exact_mod_cast hXi
      apply (eq_div_iff (by norm_num : (8192 : ℝ) ≠ 0)).mpr
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      apply (div_eq_iff hXi'.ne').mpr
      have h := Sanity.Params.Xi_eq S.alpha S.theta S.delta' lam
      change P.Xi = 2 ^ 14 * P.H * P.Kstar * P.Rlist.length at h
      rw [h]
      push_cast
      ring
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnumq) hβ).trans_eq heq
  have hclose : CloseTo (ProbComp.eval prog.run) (DrawComp.exactEval prog) (cap * ε) :=
    (lem_samplers.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ hbudget).2
  have hfin : (cap : ENNReal) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num)))
  have hcap : ((cap : ENNReal) * ε).toReal < 1 / 4096 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    change (cap : ℝ) * (((2 : ENNReal) ^ (P.t ^ 2))⁻¹).toReal < _
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← div_eq_mul_inv]
    dsimp only [cap]
    push_cast
    exact htests.sampler_caps
  rw [← ENNReal.ofReal_toReal hfin] at hclose
  have hdist := (abs_le.mp (hclose.abs_toReal_sub_le ENNReal.toReal_nonneg bad)).2
  linarith only [hexact.trans hreadBound, hcap, hdist]

end LevelledHE

end
