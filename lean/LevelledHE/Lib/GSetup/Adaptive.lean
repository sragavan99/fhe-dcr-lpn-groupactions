module

public import LevelledHE.Defs.G.Procedures
public import LevelledHE.Lib.GInfra.Coherent
public import LevelledHE.Lib.GSetup.Mixture

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib Cslib.Probability Cslib.Quantum
open P2 (Density QWord PrimitiveCode)
open scoped ENNReal

noncomputable def actionState {b n : ℕ} (D : GroupAction b)
    (s : FixedSchedule b D.pointBits) (wires : Fin (b + D.pointBits + D.pointBits) ↪ Fin n)
    (ρ : Density (QWord n)) : PMF (Density (QWord n)) := by
  classical
  exact ((PrimitiveCode.action (κ := b) (p := D.pointBits)).placeRun wires
    (s.runLocal D.coherentGate) ρ).map Prod.snd

noncomputable def runProjected {b n : ℕ} {α : Type} (D : GroupAction b)
    (s : FixedSchedule b D.pointBits) :
    P2.Program b D.pointBits n α → Density (QWord n) → List Bool →
      PMF (List Bool × α × Density (QWord n))
  | .done a, ρ, history => PMF.pure (history, a, ρ)
  | .gate g h next, ρ, history =>
      runProjected D s next (ρ.applyUnitary (g.matrix h)) history
  | .measure wire next, ρ, history =>
      (ρ.measure (fun w => w wire)).bind fun (bit, post) =>
        runProjected D s (next bit) post (history ++ [bit])
  | .primitive code wires next, ρ, history =>
      match code with
      | .action =>
          (actionState D s wires ρ).bind fun post => runProjected D s (next Fin.elim0) post history
      | .fourier => runProjected D s (next Fin.elim0) ρ history
      | .rotated _ _ => runProjected D s (next (fun _ => false)) ρ history

theorem runJointFrom_map_eq_projected {b n : ℕ} {α : Type} (D : GroupAction b)
    (s : FixedSchedule b D.pointBits) (prog : P2.Program b D.pointBits n α)
    (ρ : Density (QWord n)) (history record : List Bool) :
    (Program.runJointFrom D.coherentGate s prog ρ history record).map
        (fun (history, _, a, state) => (history, a, state)) =
      runProjected D s prog ρ history := by
  classical
  induction prog generalizing ρ history record with
  | done => simp [Program.runJointFrom, runProjected]
  | gate g h next ih =>
    simpa only [Program.runJointFrom, runProjected] using ih _ _ _
  | measure wire next ih =>
    simp only [Program.runJointFrom, runProjected, PMF.map_bind]
    congr 1
    funext result
    exact ih result.1 result.2 _ _
  | primitive code wires next ih =>
    cases code with
    | action =>
      simp only [Program.runJointFrom, runProjected, PMF.map_bind, actionState, PMF.bind_map]
      congr 1
      funext result
      exact ih Fin.elim0 result.2 _ _
    | fourier =>
      simpa only [Program.runJointFrom, runProjected] using ih Fin.elim0 _ _ _
    | rotated =>
      simpa only [Program.runJointFrom, runProjected] using ih (fun _ => false) _ _ _

theorem exactActionState {b n : ℕ} (D : GroupAction b)
    (wires : Fin (b + D.pointBits + D.pointBits) ↪ Fin n) (ρ : Density (QWord n)) :
    actionState D .exact wires ρ = ((PrimitiveCode.action (κ := b) (p := D.pointBits)).placeExact
      D.toGroupAction wires ρ).map Prod.snd := by
  classical
  simp only [actionState, PrimitiveCode.placeExact, PrimitiveCode.placeRun,
    FixedSchedule.runLocal, PrimitiveCode.exact, PMF.pure_map]

private noncomputable def tapeLaw (F : ActionFamily) (b : ℕ) : PMF (List Bool) :=
  ProbComp.eval (BitString.sampleList (F.tapeBits b))

private def tapeWorks {b : ℕ} (F : ActionFamily) (D : GroupAction b) : Set (List Bool) :=
  {tape | (F.coh (D.pp, tape)).GoodFor D}

private noncomputable def goodMass {b : ℕ} (F : ActionFamily) (D : GroupAction b) : ℝ≥0∞ :=
  (tapeLaw F b).toOuterMeasure (tapeWorks F D)

private theorem goodMass_le_one {b : ℕ} (F : ActionFamily) (D : GroupAction b) :
    goodMass F D ≤ 1 := PMF.toOuterMeasure_le_one _ _

private theorem local_action_dominate {b n : ℕ} (F : ActionFamily) (D : GroupAction b)
    (valid : F.ValidDescription D) (wires : Fin (b + D.pointBits + D.pointBits) ↪ Fin n)
    (ρ : Density (QWord n))
    (hs : (ρ.reindex (splitEquiv wires).symm).SupportedOn {x | x.1 ∈ D.coherentBasis})
    (out : Density (QWord n)) :
    goodMass F D * actionState D .exact wires ρ out ≤
      actionState D (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)) wires ρ out := by
  classical
  let ρlocal := ρ.reindex (splitEquiv wires).symm
  let circuit (tape : List Bool) := F.coh (D.pp, tape)
  let sel (tape : List Bool) :=
    if h : (circuit tape).WellFormed (b + D.pointBits + D.pointBits) then (circuit tape).implementation h
    else (ReversibleCircuit.mk 0 []).implementation (by simp [ReversibleCircuit.WellFormed])
  let outsideLaw := fun tape => ((sel tape).runWithRecord ρlocal).map
    fun (result, state) => state.reindex (splitEquiv wires)
  have law_eq : actionState D (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)) wires ρ =
      (tapeLaw F b).bind outsideLaw := by
    dsimp only [actionState, PrimitiveCode.placeRun, FixedSchedule.ofCoh, FixedSchedule.runLocal,
      tapeLaw, outsideLaw, ρlocal, sel, circuit]
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  rw [law_eq]
  apply event_mul_apply_le_bind
  intro tape htape htape'
  have hlength : tape.length = F.tapeBits b := by
    simpa only [tapeLaw, BitString.eval_sampleList, BitString.mem_support_uniformList_iff] using htape
  have hstep : (sel tape).runWithRecord ρlocal =
      PMF.pure (([], Fin.elim0), ρlocal.applyUnitary (onFirst D.coherentGate)) :=
    GInfra.ofCoh_goodTape_exact F D valid tape ⟨hlength, htape'⟩ ρlocal hs
  dsimp only [outsideLaw]
  rw [hstep, PMF.pure_map]
  simp only [actionState, PrimitiveCode.placeRun, FixedSchedule.runLocal, PMF.pure_map,
    PrimitiveCode.restore, ρlocal]

private theorem runProjected_dominate {b n : ℕ} {α : Type} (F : ActionFamily) (D : GroupAction b)
    (valid : F.ValidDescription D) (prog : P2.Program b D.pointBits n α)
    (ρ : Density (QWord n)) (history : List Bool) (M : ℕ)
    (honly : Program.OnlyAction prog) (hM : prog.maxOperations true ≤ M)
    (hs : prog.SupportedCalls D.toGroupAction ρ) (out : List Bool × α × Density (QWord n)) :
    goodMass F D ^ M * runProjected D .exact prog ρ history out ≤
      runProjected D (FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)) prog ρ history out := by
  classical
  induction prog generalizing M ρ history out with
  | done =>
    simp only [runProjected]
    exact mul_le_of_le_one_left' (pow_le_one₀ (zero_le : 0 ≤ goodMass F D) (goodMass_le_one F D))
  | gate g h next ih =>
    simp only [runProjected]
    exact ih _ _ M honly (by simpa only [P2.Program.maxOperations, ite_true, zero_add] using hM) hs out
  | measure wire next ih =>
    simp only [runProjected]
    let m := ρ.measure fun w => w wire
    change goodMass F D ^ M * (m.bind _) out ≤ (m.bind _) out
    rw [← one_mul (goodMass F D ^ M)]
    apply mul_le_bind_apply m m (by simp)
    intro result hresult target
    obtain ⟨bit, post⟩ := result
    have hnext : (next bit).maxOperations true ≤ M := by
      have h := calc
        (next bit).maxOperations true ≤ max ((next false).maxOperations true)
            ((next true).maxOperations true) := by cases bit <;> simp
        _ ≤ M := by simpa only [P2.Program.maxOperations, ite_true, zero_add] using hM
      exact h
    exact ih bit post (history ++ [bit]) M (honly bit) hnext (hs (bit, post) hresult) target
  | primitive code wires next ih =>
    cases code with
    | fourier => exact False.elim honly
    | rotated => exact False.elim honly
    | action =>
      simp only [runProjected]
      let N := Finset.univ.sup (fun bits => (next bits).maxOperations true)
      change 1 + N ≤ M at hM
      have hN : N ≤ M - 1 := by
        simpa only [Nat.add_comm 1, Nat.add_sub_cancel] using Nat.sub_le_sub_right hM 1
      have hnext : (next Fin.elim0).maxOperations true ≤ M - 1 :=
        (Finset.le_sup (Finset.mem_univ Fin.elim0)).trans hN
      have hMpos : 0 < M := by omega
      have hpow : goodMass F D ^ M = goodMass F D * goodMass F D ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hMpos]
      rw [hpow]
      apply mul_le_bind_apply _ _ (fun x => local_action_dominate F D valid wires ρ hs.1 x)
      intro post hpost target
      apply ih Fin.elim0 post history (M - 1) honly hnext (out := target)
      rw [exactActionState, PMF.mem_support_map_iff] at hpost
      obtain ⟨⟨bits, ρ'⟩, hx, rfl⟩ := hpost
      have hb : bits = (Fin.elim0 : QWord 0) := Subsingleton.elim _ _
      rw [hb] at hx
      exact hs.2 (Fin.elim0, ρ') hx

/-- The fresh-tape controller law includes the exact law with retained mass at least
`1 - M * actionError b`. -/
theorem controller_coin_of_coh {b n : ℕ} {α : Type} (F : ActionFamily) (D : GroupAction b)
    (valid : F.ValidDescription D) (hcoh : CohBound F.coh (F.tapeBits b) D)
    (prog : P2.Program b D.pointBits n α) (ρ : Density (QWord n)) (M : ℕ)
    (honly : Program.OnlyAction prog) (hM : prog.maxOperations true ≤ M)
    (hs : prog.SupportedCalls D.toGroupAction ρ) :
    let ideal := Program.runController D .exact prog ρ
    let installed := FixedSchedule.ofCoh F b D.pointBits D.pp (F.tapeBits b)
    let actual := Program.runController D installed prog ρ
    ∃ (p : Set.Icc (0 : ℝ) 1) (bad : PMF (List Bool × α × Density (QWord n))),
      (p : ℝ) ≤ M * actionError b ∧
        actual = (PMF.coin p).bind fun isBad => if isBad then bad else ideal := by
  dsimp only
  simp only [Program.runController, Program.runJoint, runJointFrom_map_eq_projected]
  have hq : goodMass F D ^ M ≤ 1 := pow_le_one₀ (zero_le : 0 ≤ goodMass F D) (goodMass_le_one F D)
  obtain ⟨p, bad, hp, he⟩ := exists_coin_bind_of_le _ _ hq
    (runProjected_dominate F D valid prog ρ [] M honly hM hs)
  refine ⟨p, bad, ?_, he⟩
  rw [hp, ENNReal.toReal_pow]
  have hcompl := PMF.toOuterMeasure_add_compl_ennreal (tapeLaw F b) (tapeWorks F D)
  have hsum :
      (goodMass F D).toReal + ((tapeLaw F b).toOuterMeasure (tapeWorks F D)ᶜ).toReal = 1 := by
    rw [goodMass, ← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _),
      hcompl, ENNReal.toReal_one]
  let err := ((tapeLaw F b).toOuterMeasure (tapeWorks F D)ᶜ).toReal
  have hle : err ≤ actionError b := hcoh
  have herr : err ≤ 1 := by
    change (goodMass F D).toReal + err = 1 at hsum
    linarith only [hsum, ENNReal.toReal_nonneg (a := goodMass F D)]
  have hq_eq : (goodMass F D).toReal = 1 + -err := by linarith only [hsum]
  have hBern := one_add_mul_le_pow (show -(2 : ℝ) ≤ -err by linarith only [herr]) M
  rw [hq_eq]
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hBern, hmul]

end LevelledHE.Lib.GSetup
end
