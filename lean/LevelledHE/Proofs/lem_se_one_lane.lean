module

public import LevelledHE.Statements.lem_se_one_lane
public import LevelledHE.Proofs.lem_se_admissible
public import LevelledHE.Proofs.lem_se_derived_bits
public import LevelledHE.Proofs.lem_se_one_slot
public import LevelledHE.Proofs.lem_se_recurrence
public import CslibFrontier.Probability.PMF.ToReal
public import LevelledHE.Lib.Samplers.Retry
public import LevelledHE.Lib.SEPairs.RunTape

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability

theorem lem_se_one_lane : Statements.lem_se_one_lane := by
  intro lam tests
  dsimp only
  intro N hN x hx tables ht C hw hlevels hinputs hwidth hsize
  let p := SE.params lam
  let π := p.toTransitionParams
  change C.levels = p.Gamma at hlevels
  change C.width p.Gamma = 1 at hwidth
  change C.size ≤ p.H at hsize
  change (∀ h ≤ p.Gamma + 1, x h < 2 ^ p.ell) at hx
  change (∀ h ≤ p.Gamma, _) at ht
  let keys : ℕ → SE.TransitionKey π := fun h => tables (h + 1)
  let inputs := SE.derivedInputs (tables 0).pub
  let bits := List.ofFn (fun i : Fin p.ell => (x 0).testBit i.val)
  have ht₀ := ht 0 (Nat.zero_le _)
  have ht' (h : ℕ) (hh : h < p.Gamma) :
      (keys h).Valid ∧ (keys h).pub.N = N ∧
        (keys h).src = x (h + 1) ∧ (keys h).dst = x (h + 1 + 1) :=
    ht (h + 1) (by omega)
  have hγ : 0 < p.Gamma := by
    change 0 < paramΓ p.t
    unfold paramΓ
    omega
  have hderived (i : Fin p.ell) :
      SE.IsPairPlaintext N (x 1) (SE.derivedBit (tables 0).pub i)
        (N / 2 * (x 0 |>.testBit i.val).toNat) ∧
      SE.EncryptsBit N (x 1) (SE.derivedBit (tables 0).pub i) ((x 0).testBit i.val)
        (1 / (2 * (Nstar π.t : ℝ))) := by
    simpa only [ht₀.2.1, ht₀.2.2.1, ht₀.2.2.2, SE.truePoint] using
      lem_se_derived_bits lam tests (tables 0) ht₀.1 i
  have hi : inputs.length = C.inputs := List.length_ofFn.trans hinputs.symm
  have hrange : ∀ c ∈ inputs, SE.PairInRange N c := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact (hderived i).1.1.1
  have hlam : 1 ≤ lam := by
    by_contra! h
    have h0 : lam = 0 := by omega
    subst lam
    have ht := tests.t_ge
    change 64 ≤ Nat.clog 2 (0 + 2) ^ 4 at ht
    exact (by decide +kernel : ¬ 64 ≤ Nat.clog 2 (0 + 2) ^ 4) ht
  obtain ⟨_, _, _, hkeymod, _, _, _, _, _, _, herr, _, _, hcap, htail⟩ :=
    (lem_se_admissible lam hlam).2.2 tests
  have hkeymod' := hkeymod N hN
  constructor
  · intro coins
    obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero hγ.ne'
    have hs : (C.layers.getD h []).length = 1 := by simpa only [hh, LeveledCircuit.width] using hwidth
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp hs
    have hslot := (lem_se_one_slot lam tests (keys h) (ht' h (by omega)).1).1
      (SE.slotOfGate (SE.runSlots (fun i => (keys i).pub) C inputs coins h) g) (coins h 0)
    obtain ⟨m, hm, _⟩ := hslot
    rw [(ht' h (by omega)).2.1, (ht' h (by omega)).2.2.2] at hm
    change SE.ValidLane N (x (p.Gamma + 1))
      ((SE.runSlots (fun i => (keys i).pub) C inputs coins p.Gamma).getD 0 (1, 1))
    rw [hh, SE.runSlots, hg]
    exact ⟨m, hm⟩
  · let bad : Set SE.Pair := {c | SE.bitX N (x (p.Gamma + 1)) c ≠
      (C.valuesAt bits p.Gamma).getD 0 false}
    let out := fun u => (SE.runSlots (fun i => (keys i).pub) C inputs u p.Gamma).getD 0 (1, 1)
    let tapes := ProbComp.eval (SE.DrawComp.run (SE.drawRunCoins π C))
    change Pr[ProbComp.eval (SE.DrawComp.run (SE.laneRun π p.Gamma (fun i => (keys i).pub) C inputs)),
      bad] < 1 / 2048
    have hlaw : ProbComp.eval (SE.DrawComp.run (SE.laneRun π p.Gamma (fun i => (keys i).pub) C inputs)) =
        tapes.map out := by
      simp only [SE.laneRun, SE.DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_bind,
        OracleComp.evalWith_pure, PMF.map, tapes, out, Function.comp_def]
    rw [hlaw, PMF.toOuterMeasure_map_apply]
    have hsub : out ⁻¹' bad ⊆ {u | ¬ SE.RunReadsInInterval keys C inputs u} := by
      intro u hbad hgood
      have hr := lem_se_recurrence lam tests p.Gamma (herr.trans (by norm_num)) C hw hlevels hwidth
        N (fun h => x (h + 1)) keys hkeymod' ht' bits inputs
        (List.length_ofFn.trans hinputs.symm) hi (fun i h => ?_) u hgood p.Gamma le_rfl
      · exact hbad (hr.2.2 0 (by rw [hwidth]; decide)).2.1
      · have hi' : i < p.ell := hinputs ▸ h
        have ha : i < inputs.length := hi.symm ▸ h
        have hb : i < bits.length := by simpa only [bits, List.length_ofFn] using hi'
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
        simp only [inputs, bits, SE.derivedInputs, List.getElem_ofFn]
        exact (hderived ⟨i, hi'⟩).2
    have hbudget := Lib.SEPairs.lane_tape_bound lam tests N hkeymod' (fun h => x (h + 1)) keys C
      (fun h hh => by rw [hlevels] at hh; exact hx (h + 1) (by omega))
      (fun h hh => by rw [hlevels] at hh; exact ⟨(ht' h hh).2.1, (ht' h hh).2.2.1⟩)
      inputs hrange
    have hscale : 2 * (C.size : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) ≤
        2 * (p.H : ℝ) * π.K * π.R.card * (2 / p.Xi + p.ell * (1 / (2 : ℝ) ^ (p.t ^ 2))) := by
      gcongr
    exact ((PMF.toOuterMeasure_toReal_mono tapes hsub).trans (hbudget.trans hscale)).trans_lt
      (hcap.trans htail)

end LevelledHE

end
