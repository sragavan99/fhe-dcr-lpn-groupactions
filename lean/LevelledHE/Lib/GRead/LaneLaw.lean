module

public import LevelledHE.Lib.GRead.Independent
public import LevelledHE.Lib.GRead.LaneSampling
import CslibFrontier.Foundations.Data.BitString.Binary

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.Probability Cslib.Quantum
open P2 (Density QWord splitWord wordNat)

private abbrev tables (p : Grid) := laneTablesQubits p.b p.primes

private def tableWires (p : Grid) : Fin (tables p) ↪ Fin (1 + laneCoinQubits p) :=
  (Fin.castAddEmb 2).trans (Fin.natAddEmb 1)

private def angleWires (p : Grid) : Fin 2 ↪ Fin (1 + laneCoinQubits p) :=
  (Fin.natAddEmb (tables p)).trans (Fin.natAddEmb 1)

private def readWires (p : Grid) : Fin (1 + 2) ↪ Fin (1 + laneCoinQubits p) :=
  laneRegister 0 (angleWires p) (by
    intro i h
    have hv : 0 = 1 + (tables p + i.val) := congrArg Fin.val h
    omega)

private theorem readWires_acc (p : Grid) : readWires p 0 = 0 := laneRegister_acc _ _ _

private theorem readWires_angle (p : Grid) :
    (Fin.natAddEmb 1).trans (readWires p) = angleWires p :=
  laneRegister_coin _ _ _

private theorem laneWires_disjoint (p : Grid) : ∀ i j, tableWires p i ≠ readWires p j := by
  intro i j
  cases j using Fin.addCases with
  | left j =>
    rw [show j = 0 from Subsingleton.elim _ _]
    have hj : (readWires p) (Fin.castAdd 2 0) = 0 := readWires_acc p
    rw [hj]
    intro h
    have hv : 1 + i.val = 0 := congrArg Fin.val h
    omega
  | right j =>
    have hj : readWires p (Fin.natAdd 1 j) = angleWires p j :=
      congrArg (fun e : Fin 2 ↪ Fin (1 + laneCoinQubits p) => e j) (readWires_angle p)
    rw [hj]
    intro h
    have hv : 1 + i.val = 1 + (tables p + j.val) := congrArg Fin.val h
    omega

private theorem laneWires_cover (p : Grid) (j : Fin (1 + laneCoinQubits p)) :
    (∃ i, tableWires p i = j) ∨ (∃ k, readWires p k = j) := by
  cases j using Fin.addCases with
  | left j =>
    rw [show j = 0 from Subsingleton.elim _ _]
    exact Or.inr ⟨0, readWires_acc p⟩
  | right j =>
    change Fin (tables p + 2) at j
    cases j using Fin.addCases with
    | left j => exact Or.inl ⟨j, rfl⟩
    | right j =>
      exact Or.inr ⟨Fin.natAdd 1 j,
        congrArg (fun e : Fin 2 ↪ Fin (1 + laneCoinQubits p) => e j) (readWires_angle p)⟩

private noncomputable def layout (p : Grid) :=
  splitPlaced (tableWires p) (readWires p) (laneWires_disjoint p) (laneWires_cover p)

private noncomputable def angleInput (ρ : Density (QWord 1)) : Density (QWord 3) :=
  (ρ.tensor (Density.basis (fun _ : Fin 2 => false))).reindex (splitWord 1 2)

private theorem formLaneInput_split (p : Grid) (ρ : Density (QWord 1)) :
    ((Density.basis (fun _ : Fin (tables p) => false)).tensor (angleInput ρ)).reindex (layout p) =
      (ρ.tensor (Density.basis (fun _ : Fin (laneCoinQubits p) => false))).reindex
        (splitWord 1 (laneCoinQubits p)) := by
  classical
  apply Subtype.ext
  ext x y
  let L := layout p
  let R := splitWord 1 (laneCoinQubits p)
  let T := splitWord 1 2
  change (Density.basis (fun _ => false)).val (L x).1 (L y).1 *
      (ρ.val (T (L x).2).1 (T (L y).2).1 * (Density.basis (fun _ => false)).val (T (L x).2).2 (T (L y).2).2) =
    ρ.val (R x).1 (R y).1 * (Density.basis (fun _ => false)).val (R x).2 (R y).2
  have hacc (z : QWord (1 + laneCoinQubits p)) : (T (L z).2).1 = (R z).1 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    change z (readWires p 0) = z 0
    rw [readWires_acc]
  have hcoins (z : QWord (1 + laneCoinQubits p)) :
      (R z).2 = (fun _ => false) ↔ (L z).1 = (fun _ => false) ∧ (T (L z).2).2 = (fun _ => false) := by
    have hangle (i : Fin 2) : (T (L z).2).2 i = (R z).2 (Fin.natAdd (tables p) i) :=
      congrArg z (congrArg (fun e : Fin 2 ↪ Fin (1 + laneCoinQubits p) => e i) (readWires_angle p))
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h (Fin.castAdd 2 j),
        funext fun j => (hangle j).trans (congrFun h (Fin.natAdd (tables p) j))⟩
    · rintro ⟨ht, ha⟩
      funext i
      change Fin (tables p + 2) at i
      cases i using Fin.addCases with
      | left j => exact congrFun ht j
      | right j => exact (hangle j).symm.trans (congrFun ha j)
  simp only [hacc, Sanity.P2.Quantum.basis_entry, hcoins]
  by_cases hx₁ : (L x).1 = (fun _ => false) <;> by_cases hy₁ : (L y).1 = (fun _ => false) <;>
    by_cases hx₂ : (T (L x).2).2 = (fun _ => false) <;> by_cases hy₂ : (T (L y).2).2 = (fun _ => false) <;>
    simp [hx₁, hy₁, hx₂, hy₂]

private def drawAngle (bits : QWord 2) : Fin 4 :=
  ⟨wordNat bits % 4, Nat.mod_lt _ (by decide)⟩

/-- A fixed row table becomes a lane when supplied with an angle and measurement outcome. -/
def laneWithRows (p : Grid) (order header : ℕ) (rows : List (List ℕ)) (theta : Fin 4) (outcome : Bool) :
    Lane p := {
  theta, outcome
  weights := laneWeights p order header
  tables := fun k y => laneTableEntry p k y ((rows[k.val]?.getD [])[y.val]?.getD 0) }

private def measureLane (p : Grid) (order width header : ℕ) (rows : List (List ℕ)) :
    P2.Program p.b width 3 (Lane p) := do
  let bits ← P2.fairWord (Fin.natAdd 1)
  let outcome ← quarterTurnMeasurement (drawAngle bits) 0
  pure (laneWithRows p order header rows (drawAngle bits) outcome)

set_option backward.isDefEq.respectTransparency false in
private theorem formLaneProgram_eq_table_then_measure (p : Grid) (order width header : ℕ) :
    formLaneProgram p order width header =
      ((laneTablesProgram p.b width p.primes).rewire (tableWires p)).bind (fun
        | none => .done (zeroLane p)
        | some rows => (measureLane p order width header rows).rewire (readWires p)) := by
  unfold formLaneProgram completeLane
  simp only [Bind.bind]
  congr 1
  funext result
  cases result with
  | none => rfl
  | some rows =>
    unfold measureLane
    simp only [Bind.bind, program_rewire_bind, fairWord_rewire, quarterTurnMeasurement_rewire]
    have hangle : (readWires p ∘ Fin.natAdd 1) = (angleWires p : Fin 2 → Fin (1 + laneCoinQubits p)) :=
      congrArg DFunLike.coe (readWires_angle p)
    rw [hangle, readWires_acc]
    rfl

/-- At fixed measurement angle the one-qubit program determines the outcome law. -/
noncomputable def quarterTurnLaw (p : Grid) (D : GroupAction p.b) (ρ : Density (QWord 1))
    (angle : Fin 4) : PMF Bool :=
  (runResult D.coherentGate .exact (quarterTurnMeasurement angle 0) ρ).map Prod.fst

private theorem uniform_drawAngle :
    (PMF.uniformOfFintype (QWord 2)).map drawAngle = PMF.uniformOfFintype (Fin 4) := by
  have h : drawAngle = ⇑(BitString.equivFin 2) := by
    funext x
    apply Fin.ext
    rw [BitString.val_equivFin_eq_ofBits]
    exact Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow x)
  rw [h, PMF.uniformOfFintype_map_equiv]

private theorem prefix_suffix_cover (n m : ℕ) (k : Fin (n + m)) :
    (∃ i : Fin n, Fin.castAdd m i = k) ∨ (∃ j : Fin m, Fin.natAdd n j = k) := by
  cases k using Fin.addCases with
  | left i => exact Or.inl ⟨i, rfl⟩
  | right j => exact Or.inr ⟨j, rfl⟩

private theorem measureLane_runResult (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (rows : List (List ℕ)) (ρ : Density (QWord 1)) :
    (runResult D.coherentGate .exact (measureLane p D.order D.pointBits header.val rows) (angleInput ρ)).map
        Prod.fst =
      (PMF.uniformOfFintype (Fin 4)).bind (fun theta =>
        (quarterTurnLaw p D ρ theta).map (laneWithRows p D.order header.val rows theta)) := by
  let e : Fin 1 ↪ Fin 3 := Fin.castAddEmb 2
  let f : Fin 2 ↪ Fin 3 := Fin.natAddEmb 1
  let σ : Density (QWord 2) := Density.basis (fun _ => false)
  let fair := P2.fairWord (κ := p.b) (width := D.pointBits) (n := 2) (fun i : Fin 2 => i)
  let hdisj : ∀ i j, e i ≠ f j := castAdd_ne_natAdd
  let hcover : ∀ k, (∃ i, e i = k) ∨ (∃ j, f j = k) := prefix_suffix_cover 1 2
  let L := splitPlaced e f hdisj hcover
  have hL : L = splitWord 1 2 := splitPlaced_eq_splitWord hdisj hcover
  have hfair : P2.fairWord (κ := p.b) (width := D.pointBits) (Fin.natAdd 1 : Fin 2 → Fin 3) =
      fair.rewire f := (fairWord_rewire (b := p.b) (width := D.pointBits) (fun i : Fin 2 => i) f).symm
  unfold measureLane angleInput
  simp only [Bind.bind]
  rw [hfair, ← hL, runResult_bind, runResult_rewire_right D.coherentGate .exact _ _ hdisj hcover,
    PMF.bind_map, PMF.map_bind, ← uniform_drawAngle, PMF.bind_map]
  have hfund := (HasBasisLaw.fairWord (ideal := D.coherentGate) (s := .exact)
    (Function.Embedding.refl (Fin 2))).result
  change (runResult D.coherentGate .exact fair σ).map Prod.fst = PMF.uniformOfFintype (QWord 2) at hfund
  rw [← hfund, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  obtain ⟨bits, state⟩ := z
  let theta := drawAngle bits
  let measure := quarterTurnMeasurement (b := p.b) (width := D.pointBits) (n := 1) theta 0
  have hmeasure : quarterTurnMeasurement (b := p.b) (width := D.pointBits) (n := 3) theta 0 =
      measure.rewire e := (quarterTurnMeasurement_rewire theta 0 e).symm
  dsimp only [Function.comp_apply]
  rw [hmeasure, runResult_bind, runResult_rewire_left D.coherentGate .exact _ _ hdisj hcover,
    PMF.bind_map, PMF.map_bind, quarterTurnLaw, PMF.map_comp]
  conv_rhs => rw [PMF.map]
  apply congrArg (PMF.bind _)
  funext z
  rcases z with ⟨bit, post⟩
  change (runResult D.coherentGate .exact (.done _) _).map Prod.fst = _
  simp only [runResult, G.Program.runJointFrom, PMF.pure_map, Function.comp_apply]

/-- The lane's capped table law followed by its uniform angle and qubit measurement. -/
theorem formLaneLaw_eq_tableDrawLaw (p : Grid) (D : GroupAction p.b) (header : D.Group)
    (ρ : Density (QWord 1)) :
    formLaneLaw p D header ρ =
      (tableDrawLaw (fun prime => ProbComp.eval (residueDrawSampler p.b prime).run) p.primes).bind
        (fun
          | none => PMF.pure (zeroLane p)
          | some rows =>
            (PMF.uniformOfFintype (Fin 4)).bind fun theta =>
              (quarterTurnLaw p D ρ theta).map (laneWithRows p D.order header.val rows theta)) := by
  let base := Density.basis (fun _ : Fin (tables p) => false)
  unfold formLaneLaw G.Program.runController G.Program.runJoint
  dsimp only
  rw [PMF.map_comp, formLaneProgram_eq_table_then_measure, ← formLaneInput_split]
  have hproj (prog : P2.Program p.b D.pointBits (1 + laneCoinQubits p) (Lane p)) :
      (runResult D.coherentGate .exact prog ((base.tensor (angleInput ρ)).reindex (layout p))).map Prod.fst =
        (G.Program.runJointFrom D.coherentGate .exact prog ((base.tensor (angleInput ρ)).reindex (layout p))
          [] []).map ((fun x => x.2.1) ∘ fun x => (x.1, x.2.2.1, x.2.2.2)) := by
    rw [runResult, PMF.map_comp]
    rfl
  rw [← hproj]
  let prog := laneTablesProgram p.b D.pointBits p.primes
  have htable : runResult D.coherentGate .exact (prog.rewire (tableWires p))
      ((base.tensor (angleInput ρ)).reindex (layout p)) =
    (runResult D.coherentGate .exact prog base).map (fun (a, post) =>
      (a, (post.tensor (angleInput ρ)).reindex (layout p))) :=
    runResult_rewire_left D.coherentGate .exact _ _ (laneWires_disjoint p) (laneWires_cover p) prog base _
  rw [runResult_bind, htable, PMF.bind_map, PMF.map_bind,
    ← (laneTablesProgram_basisLaw D.coherentGate .exact p.primes).result, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  rcases z with ⟨result, state⟩
  cases result with
  | none => simp only [Function.comp_apply, runResult, G.Program.runJointFrom, PMF.pure_map]
  | some rows =>
    dsimp only [Function.comp_apply]
    let prog := measureLane p D.order D.pointBits header.val rows
    have hmeasure : runResult D.coherentGate .exact (prog.rewire (readWires p))
        ((state.tensor (angleInput ρ)).reindex (layout p)) =
      (runResult D.coherentGate .exact prog (angleInput ρ)).map (fun (a, post) =>
        (a, (state.tensor post).reindex (layout p))) :=
      runResult_rewire_right D.coherentGate .exact _ _ (laneWires_disjoint p) (laneWires_cover p) prog state _
    rw [hmeasure, PMF.map_comp, ← measureLane_runResult p D header rows ρ]
    rfl

end LevelledHE.Lib.GRead

end
