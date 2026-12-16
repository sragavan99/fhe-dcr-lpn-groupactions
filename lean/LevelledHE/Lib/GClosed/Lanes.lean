module

public import LevelledHE.Proofs.lem_g_lane
public import LevelledHE.Proofs.lem_g_gate
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GClosed.FairWord
public import LevelledHE.Lib.GClosed.Selection
public import LevelledHE.Lib.GRead.LaneProgram
public import CslibFrontier.Probability.PMF.EventCalculus

/-! Initial and gate lanes shared by the closed and levelled evaluators. -/

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Crypto Cslib.Probability Filter
open P2 (QWord PointPair RawPointPair Density)
open scoped NNReal ENNReal

theorem eventually_evalParametersReady : ∀ᶠ lam : ℕ in atTop, EvalParametersReady (G.params lam) := by
  obtain ⟨hparams, _, _, _, _, htests, _⟩ := LevelledHE.lem_g_params
  filter_upwards [htests, eventually_ge_atTop (1 : ℕ)] with lam h h1
  let p := G.params lam
  obtain ⟨hb, _, _, hv, hj⟩ := hparams lam
  have hJ : 1 ≤ p.J := by
    change 1 ≤ ∑ i ∈ Finset.range (min p.b p.g + 1), p.b.choose i
    simpa only [Nat.choose_zero_right] using
      (Finset.single_le_sum (f := fun i => p.b.choose i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos (min p.b p.g))))
  exact ⟨hv h1, hb, hj, hJ, h.1, h.2.1, h.2.2⟩

theorem laneReadProbability_eq_Pr {p : Grid} (law : PMF (Lane p)) (actor : ℕ) (bit : Bool) :
    laneReadProbability law actor bit = Pr[law, {l | l.read actor = bit}] := by
  rw [laneReadProbability, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 2
  ext x
  simp

theorem coe_laneSuccess {p : Grid} (law : PMF (List Bool × Lane p)) (actor : ℕ)
    (bit : Bool) :
    (Game.succProbability (law.map fun (_, lane) => lane.read actor == bit) : ℝ) =
      laneReadProbability (law.map Prod.snd) actor bit := by
  simp only [Game.succProbability, laneReadProbability, PMF.map_comp]
  rfl

private theorem phaseLane_ofFn {p : Grid} (D : GroupAction p.b) (J v m : ℕ)
    (pairs : Fin m → PointPair D.Point) (coeff : Fin m → ℚ) :
    phaseLaneProcedure p D J v (List.ofFn fun j => (pairs j, coeff j)) =
      ⟨_, phaseLaneProgramRaw p D.order D.pointBits J v
        (List.ofFn fun j => (encodePointPair D (pairs j), coeff j))⟩ := by
  unfold phaseLaneProcedure
  rw [List.map_ofFn]
  rfl

/-- The local lane law under every fixed schedule meeting the per-call error. -/
def LaneSucceeds {b : ℕ} {p : Grid} (D : GroupAction b)
    (proc : P2.Procedure b D.pointBits (Lane p)) (actor : ℕ) (bit : Bool) (bound : ℝ≥0) : Prop :=
  Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState ∧
    ∀ schedule : FixedSchedule b D.pointBits, schedule.HasError (D := D) (actionError b) →
      bound < Game.succProbability ((Procedure.runWithSchedule D schedule proc).map
        fun (_, lane) => lane.read actor == bit)

private theorem phaseLane_vote (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    {m : ℕ} (hm : m ≤ p.J) (actor : D.Group) (bit : Bool)
    (pairs : Fin m → PointPair D.Point) (bits : Fin m → Bool) (coefficients : Fin m → ℚ)
    (hshift : ∀ k, HasHiddenShift D (pairs k) (actor + (P2.bitNat (bits k) : D.Group)))
    (hcoeff : ∀ k, 0 ≤ coefficients k ∧ coefficients k < 1)
    (hnear : distToInt (phaseTarget coefficients bits - (P2.bitNat bit : ℝ) / 2) ≤
      1 / (2 : ℝ) ^ 20) :
    LaneSucceeds D (phaseLaneProcedure p.grid D p.J p.v (List.ofFn fun k => (pairs k, coefficients k)))
      actor.val bit (74 / 100) := by
  obtain ⟨hv, hb, _, hJ, hJv, horder, hPrimes⟩ := hP
  obtain ⟨hAction, hSupport, _, _, _, hLower, _, _, hSched⟩ :=
    LevelledHE.lem_g_lane.2 p.grid F D hD (hF.2.2 D hD) p.J p.v m hJ hv hJv hb hm
      (horder.trans D.orderLower) hPrimes actor bit pairs bits coefficients hshift hcoeff hnear
  refine ⟨hAction, hSupport, fun schedule h => ?_⟩
  apply NNReal.coe_lt_coe.mp
  rw [coe_laneSuccess]
  exact hLower.trans_le (hSched schedule h)

/-- The initial lane is a placed one-term phase lane with coefficient one half. -/
theorem initialLane_correct (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor : D.Group) (bit : Bool) (pair : PointPair D.Point) (capacity : ℕ)
    (hshift : HasHiddenShift D pair (actor + (P2.bitNat bit : D.Group))) :
    LaneSucceeds D
      ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity (encodePointPair D pair)⟩
      actor.val bit (74 / 100) := by
  let proc : P2.Procedure p.b D.pointBits (Lane p.grid) := phaseLaneProcedure p.grid D p.J p.v [(pair, 1/2)]
  have hnear : distToInt (phaseTarget (fun _ : Fin 1 => 1 / 2) (fun _ => bit) -
      (P2.bitNat bit : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20 := by
    cases bit <;> norm_num [phaseTarget, P2.bitNat, distToInt]
  have hv := phaseLane_vote F p D hP hF hD hP.2.2.2.1 actor bit
    (fun _ : Fin 1 => pair) (fun _ => bit) (fun _ => 1 / 2) (fun _ => hshift)
      (fun _ => by norm_num) hnear
  have hs : (List.ofFn fun _ : Fin 1 => (pair, (1 / 2 : ℚ))) = [(pair, 1 / 2)] := by simp
  rw [hs] at hv
  let outer : Fin proc.qubits ↪ Fin (evalLaneQubits p.grid D.pointBits p.J p.v capacity) :=
    (Fin.castLEEmb (phaseLaneQubits_mono p.grid D.pointBits p.J p.v
      (Nat.le_max_left 1 p.dictionaryList.length))).trans (Fin.natAddEmb capacity)
  have hproc : (⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (encodePointPair D pair)⟩ : P2.Procedure p.b D.pointBits (Lane p.grid)) =
      ⟨_, proc.program.rewire outer⟩ := rfl
  rw [hproc]
  have hlocal : LaneSucceeds D proc actor.val bit (74 / 100) := hv
  refine ⟨Lib.GTransition.onlyAction_rewire proc.program outer hlocal.1, ?_, fun schedule hschedule => ?_⟩
  · change (proc.program.rewire outer).SupportedCalls D.toGroupAction (Density.basis (fun _ => false))
    rw [← Lib.GInfra.density_basis_split outer (fun _ => false), Lib.GInfra.supportedCalls_rewire]
    exact hlocal.2.1
  · rw [Lib.GInfra.runWithSchedule_rewire D schedule proc outer]
    exact hlocal.2.2 schedule hschedule

/-- The two gate choices produce coefficient vectors with their paper's range and
phase accuracy at the previous actor's representative. -/
theorem gate_selected_coefficients (p : Grid) (hb : 1 ≤ p.b) (input : EvalLaneInput p)
    (coins : QWord input.selectionBits) {a : ℕ} (ha : a < 2 ^ p.b) :
    (∀ j, 0 ≤ input.coefficients coins j ∧ input.coefficients coins j < 1) ∧
    distToInt (phaseTarget (input.coefficients coins)
      (fun j => monomialBit a (p.dictionaryList.get j)) -
      (P2.bitNat (selectedGateRead input coins a) : ℝ) / 2) ≤ 1 / (2 : ℝ) ^ 20 := by
  rw [← dictionaryValue_eq_phaseTarget]
  cases input with
  | identity bundle =>
    let votes := evalSelectVotes p bundle coins
    have h := LevelledHE.lem_g_gate.1 p hb (fun x _ => x) votes votes
    exact ⟨fun _ => ⟨(h.2.1 _).1, (h.2.1 _).2.1⟩, h.2.2 a ha⟩
  | nand left right =>
    let split := P2.splitWord (p.c * Nat.log2 left.length) (p.c * Nat.log2 right.length) coins
    let L := evalSelectVotes p left split.1
    let R := evalSelectVotes p right split.2
    have h := LevelledHE.lem_g_gate.1 p hb (fun x y => !(x && y)) L R
    exact ⟨fun _ => ⟨(h.2.1 _).1, (h.2.1 _).2.1⟩, h.2.2 a ha⟩

private theorem laneSucceeds_fairWord_then_rewire {b n k : ℕ} {grid : Grid} (D : GroupAction b)
    (wires : Fin k ↪ Fin n) (localProc : QWord k → P2.Procedure b D.pointBits (Lane grid))
    (outer : ∀ bits, Fin (localProc bits).qubits ↪ Fin n)
    (hdisj : ∀ bits i j, wires i ≠ outer bits j)
    (target : QWord k → Bool) (actor : ℕ)
    (hp : ∀ coins, LaneSucceeds D (localProc coins) actor (target coins) (74 / 100)) :
    let proc : P2.Procedure b D.pointBits (Lane grid) :=
      ⟨n, (P2.fairWord wires).bind (fun coins => (localProc coins).program.rewire (outer coins))⟩
    (Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState) ∧
      ∀ bit, Pr[PMF.uniformOfFintype (QWord k), {coins | target coins ≠ bit}] ≤ (2 : ℝ) / 10 ^ 7 →
        LaneSucceeds D proc actor bit (73 / 100) := by
  let tail (coins : QWord k) : P2.Program b D.pointBits n (Lane grid) :=
    (localProc coins).program.rewire (outer coins)
  let program : P2.Program b D.pointBits n (Lane grid) := (P2.fairWord wires).bind tail
  have hOnly : Program.OnlyAction program :=
    onlyAction_fairWord_bind (b := b) (width := D.pointBits) (n := n)
      (m := k) (α := Lane grid) wires tail (fun coins =>
      Lib.GTransition.onlyAction_rewire (localProc coins).program (outer coins) (hp coins).1)
  have hSupp : program.SupportedCalls D.toGroupAction (Density.basis (fun _ => false)) :=
    supportedCalls_fairWord_then_rewire D wires localProc outer hdisj (fun coins => (hp coins).2.1)
  refine ⟨⟨hOnly, hSupp⟩, ?_⟩
  intro bit hselect
  refine ⟨hOnly, hSupp, ?_⟩
  intro schedule hs
  apply NNReal.coe_lt_coe.mp
  rw [coe_laneSuccess, runWithSchedule_fairWord_then_rewire D schedule wires localProc outer hdisj,
    PMF.map_bind]
  let sampled := PMF.uniformOfFintype (QWord k)
  let branch := fun coins => (Procedure.runWithSchedule D schedule (localProc coins)).map Prod.snd
  have hmix : (fun coins =>
      ((Procedure.runWithSchedule D schedule (localProc coins)).map
        (fun (history, lane) => (List.ofFn coins ++ history, lane))).map Prod.snd) = branch := by
    funext coins
    rw [PMF.map_comp]
    rfl
  rw [hmix, laneReadProbability_eq_Pr]
  let good : Set (QWord k) := {coins | target coins = bit}
  have hgood : 1 - (2 : ℝ) / 10 ^ 7 ≤ Pr[sampled, good] := by
    change Pr[sampled, goodᶜ] ≤ (2 : ℝ) / 10 ^ 7 at hselect
    rw [PMF.toOuterMeasure_toReal_compl] at hselect
    linarith only [hselect]
  have hmix : (1 - 2 / 10 ^ 7 : ℝ) * (74 / 100) ≤
      Pr[sampled.bind branch, {lane | lane.read actor = bit}] := by
    refine PMF.toOuterMeasure_bind_ge_mul sampled branch good {lane | lane.read actor = bit}
      (by norm_num : (0 : ℝ) ≤ 74 / 100) hgood ?_
    intro coins _ hbit
    have hu := (hp coins).2.2 schedule hs
    change target coins = bit at hbit
    rw [hbit] at hu
    have hu' : (74 / 100 : ℝ) < laneReadProbability (branch coins) actor bit := by
      simpa only [coe_laneSuccess, NNReal.coe_div, NNReal.coe_ofNat] using NNReal.coe_lt_coe.mpr hu
    rw [laneReadProbability_eq_Pr] at hu'
    exact hu'.le
  exact (by norm_num : (73 / 100 : ℝ) < (1 - 2 / 10 ^ 7) * (74 / 100)).trans_le hmix

private theorem prefix_suffix_disjoint {coins capacity active reserved : ℕ}
    (hfit : coins ≤ capacity) (hbound : active ≤ reserved) (i : Fin coins) (j : Fin active) :
    ((Fin.castLEEmb hfit).trans (Fin.castAddEmb reserved)) i ≠
      ((Fin.castLEEmb hbound).trans (Fin.natAddEmb capacity)) j := by
  intro h
  have he : i.val = capacity + j.val :=
    congrArg (fun q : Fin (capacity + reserved) => q.val) h
  have hi := i.isLt.trans_le hfit
  omega

/-- A gate lane first draws the selection word, then runs the Phase lane on a disjoint
fresh register. The requested phase is the gate on the selected reads. -/
private theorem gateLane_spec (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor previous : D.Group) (pairs : PairTable p.grid D.Point)
    (hshift : ∀ j, HasHiddenShift D (pairs j) (actor +
      (P2.bitNat (monomialBit previous.val (p.dictionaryList.get j)) : D.Group)))
    (input : EvalLaneInput p.grid) (capacity : ℕ) (hfit : input.selectionBits ≤ capacity)
    :
    let proc : P2.Procedure p.b D.pointBits (Lane p.grid) :=
      ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
        (fun j => encodePointPair D (pairs j)) input⟩
    (Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState) ∧
      ∀ bit, Pr[PMF.uniformOfFintype (QWord input.selectionBits),
        {coins | selectedGateRead input coins previous.val ≠ bit}] ≤ (2 : ℝ) / 10 ^ 7 →
        LaneSucceeds D proc actor.val bit (73 / 100) := by
  dsimp only
  let n := evalLaneQubits p.grid D.pointBits p.J p.v capacity
  let wires : Fin input.selectionBits ↪ Fin n :=
    (Fin.castLEEmb hfit).trans (Fin.castAddEmb _)
  let raw (coins : QWord input.selectionBits) := List.ofFn fun j =>
    (encodePointPair D (pairs j), input.coefficients coins j)
  let localProc (coins : QWord input.selectionBits) : P2.Procedure p.b D.pointBits (Lane p.grid) :=
    ⟨_, phaseLaneProgramRaw p.grid D.order D.pointBits p.J p.v (raw coins)⟩
  let bound (coins : QWord input.selectionBits) :
      (localProc coins).qubits ≤ phaseLaneQubits p.grid D.pointBits p.J p.v (max 1 p.dictionaryList.length) :=
    phaseLaneQubits_mono p.grid D.pointBits p.J p.v
      (show (raw coins).length ≤ max 1 p.dictionaryList.length from by simp [raw])
  let outer (coins : QWord input.selectionBits) : Fin (localProc coins).qubits ↪ Fin n :=
    (Fin.castLEEmb (bound coins)).trans (Fin.natAddEmb capacity)
  have hdisj (coins : QWord input.selectionBits) (i : Fin input.selectionBits)
      (j : Fin (localProc coins).qubits) : wires i ≠ outer coins j :=
    prefix_suffix_disjoint hfit (bound coins) i j
  have hp (coins : QWord input.selectionBits) :
      LaneSucceeds D (localProc coins) actor.val (selectedGateRead input coins previous.val) (74 / 100) := by
    have hb : 1 ≤ p.grid.b := by have h := hP.2.1; change 1 ≤ p.b; omega
    have ⟨hc, hnear⟩ := gate_selected_coefficients p.grid hb input coins (previous.val_lt.trans D.orderUpper)
    have hg := phaseLane_vote F p D hP hF hD hP.2.2.1.le actor
      (selectedGateRead input coins previous.val) pairs
      (fun j => monomialBit previous.val (p.dictionaryList.get j)) (input.coefficients coins)
        hshift hc hnear
    rw [phaseLane_ofFn (p := p.grid) D p.J p.v p.dictionaryList.length pairs (input.coefficients coins)] at hg
    exact hg
  have hproc : (⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (fun j => encodePointPair D (pairs j)) input⟩ : P2.Procedure p.b D.pointBits (Lane p.grid)) =
      ⟨n, (P2.fairWord wires).bind (fun coins => (localProc coins).program.rewire (outer coins))⟩ := by
    unfold evalGateLaneProgramIn
    rw [dite_eq_left hfit]
    rfl
  let spec (proc : P2.Procedure p.b D.pointBits (Lane p.grid)) :=
    (Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState) ∧
      ∀ bit, Pr[PMF.uniformOfFintype (QWord input.selectionBits),
        {coins | selectedGateRead input coins previous.val ≠ bit}] ≤ (2 : ℝ) / 10 ^ 7 →
        LaneSucceeds D proc actor.val bit (73 / 100)
  change spec ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
    (fun j => encodePointPair D (pairs j)) input⟩
  rw [hproc]
  exact laneSucceeds_fairWord_then_rewire D wires localProc outer hdisj
    (fun coins => selectedGateRead input coins previous.val) actor.val hp

/-- A gate lane succeeds when its random selections give the intended gate bit with the
prescribed probability. -/
theorem gateLane_correct (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor previous : D.Group) (bit : Bool) (pairs : PairTable p.grid D.Point)
    (hshift : ∀ j, HasHiddenShift D (pairs j) (actor +
      (P2.bitNat (monomialBit previous.val (p.dictionaryList.get j)) : D.Group)))
    (input : EvalLaneInput p.grid) (capacity : ℕ) (hfit : input.selectionBits ≤ capacity)
    (hselect : Pr[PMF.uniformOfFintype (QWord input.selectionBits),
      {coins | selectedGateRead input coins previous.val ≠ bit}] ≤ (2 : ℝ) / 10 ^ 7) :
    LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (fun j => encodePointPair D (pairs j)) input⟩ actor.val bit (73 / 100) := by
  exact (gateLane_spec F p D hP hF hD actor previous pairs hshift input capacity hfit).2 bit hselect

/-- Arbitrary selected operands still lead to supported action calls. The selection-width
fallback has no action calls. -/
theorem gateLane_structural (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor previous : D.Group) (pairs : PairTable p.grid D.Point)
    (hshift : ∀ j, HasHiddenShift D (pairs j) (actor +
      (P2.bitNat (monomialBit previous.val (p.dictionaryList.get j)) : D.Group)))
    (input : EvalLaneInput p.grid) (capacity : ℕ) :
    let proc : P2.Procedure p.b D.pointBits (Lane p.grid) :=
      ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
        (fun j => encodePointPair D (pairs j)) input⟩
    Program.OnlyAction proc.program ∧ proc.program.SupportedCalls D.toGroupAction proc.initialState := by
  by_cases hfit : input.selectionBits ≤ capacity
  · exact (gateLane_spec F p D hP hF hD actor previous pairs hshift input capacity hfit).1
  · dsimp only
    rw [evalGateLaneProgramIn, dite_eq_right hfit]
    exact ⟨trivial, trivial⟩

/-- A good pair of operand bundles gives a successful NAND lane at the new secret. -/
theorem nandLane_correct (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor previous : D.Group) (pairs : PairTable p.grid D.Point)
    (hshift : ∀ j, HasHiddenShift D (pairs j) (actor +
      (P2.bitNat (monomialBit previous.val (p.dictionaryList.get j)) : D.Group)))
    (left right : List (Lane p.grid)) (bit bit' : Bool) (capacity : ℕ)
    (hleft : ∃ k : ℕ, left.length = 2 ^ k) (hright : ∃ k : ℕ, right.length = 2 ^ k)
    (hgleft : closedGoodBundle previous.val bit left) (hgright : closedGoodBundle previous.val bit' right)
    (hfit : (EvalLaneInput.nand left right).selectionBits ≤ capacity) :
    LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (fun j => encodePointPair D (pairs j)) (.nand left right)⟩ actor.val (!(bit && bit')) (73 / 100) :=
  gateLane_correct F p D hP hF hD actor previous (!(bit && bit')) pairs hshift (.nand left right)
    capacity hfit (selectedGateRead_nand_error left right previous.val bit bit' hleft hright hgleft hgright)

/-- A good operand bundle gives a successful identity lane at the new secret. -/
theorem identityLane_correct (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b) (hD : F.ValidDescription D)
    (actor previous : D.Group) (pairs : PairTable p.grid D.Point)
    (hshift : ∀ j, HasHiddenShift D (pairs j) (actor +
      (P2.bitNat (monomialBit previous.val (p.dictionaryList.get j)) : D.Group)))
    (bundle : List (Lane p.grid)) (bit : Bool) (capacity : ℕ)
    (hpow : ∃ k : ℕ, bundle.length = 2 ^ k) (hgood : closedGoodBundle previous.val bit bundle)
    (hfit : (EvalLaneInput.identity bundle).selectionBits ≤ capacity) :
    LaneSucceeds D ⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (fun j => encodePointPair D (pairs j)) (.identity bundle)⟩ actor.val bit (73 / 100) :=
  gateLane_correct F p D hP hF hD actor previous bit pairs hshift (.identity bundle) capacity hfit
    (selectedGateRead_identity_error bundle previous.val bit hpow hgood)

end LevelledHE.Lib.GClosed
end
