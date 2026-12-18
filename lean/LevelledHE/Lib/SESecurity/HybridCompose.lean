module

public import LevelledHE.Lib.SESecurity.Advantage
public import LevelledHE.Lib.SEInfra.AdvisedCircuit
import LevelledHE.Proofs.lem_hardwire
public import CslibFrontier.Computability.Circuit.Boolean.Gates
import Mathlib.Data.List.GetD
import CslibFrontier.Probability.PMF.Uniform

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability SE

/-- Translate an Appendix B block to the De Morgan basis, with two shared constant gates. -/
def expandNand {n k : ℕ} (C : NandCircuit n k) : BinaryBooleanCircuit n k :=
  (C.simulate (fun _ => Boolean.nandCircuit)).comp
    (Boolean.substituteCircuit (Fin.append Sum.inl (![Sum.inr false, Sum.inr true])))

@[simp] theorem expandNand_size {n k : ℕ} (C : NandCircuit n k) :
    (expandNand C).size = 2 + 2 * C.size := by simp [expandNand]

@[simp] theorem expandNand_eval {n k : ℕ} (C : NandCircuit n k) (x : Fin n → Bool) :
    (expandNand C).eval Boolean.interpretation x = C.eval x := by
  unfold expandNand NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_simulate _ _ (by
    intro op a
    funext j
    exact Boolean.eval_nandCircuit a j)]
  congr 1
  rw [Boolean.eval_substituteCircuit]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Boolean.substitute]
  · fin_cases i <;> simp [Boolean.substitute]

theorem getD_ofFn {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) (fallback : α) :
    (List.ofFn x).getD i.val fallback = x i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

theorem getD_append_tape {n coins : ℕ} (word : List Bool) (hw : word.length = n)
    (tape : Fin coins → Bool) :
    (fun i : Fin (n + coins) => (word ++ List.ofFn tape).getD i.val false) =
      Fin.append (fun i : Fin n => word.getD i.val false) tape := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hi : i.val < word.length := hw ▸ i.isLt
    simp only [Fin.append_left, Fin.val_castAdd, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (show i.val < (word ++ List.ofFn tape).length by simp only [List.length_append, List.length_ofFn, hw]; omega),
      List.getElem_append_left hi]
  | right i =>
    rw [Fin.append_right, Fin.val_natAdd, List.getD_append_right _ _ _ _ (by omega), hw,
      Nat.add_sub_cancel_left, getD_ofFn]

/-- Compose the support-correct simulator with the adversary and fix a maximizing tape,
using Part I's `lem_hardwire` with the adversary's acceptance test. -/
theorem compose_hybrid_simulator {n c k budget : ℕ} (Sim : NandCircuit (n + c) k)
    (hBudget : n + c + 2 * Sim.size + 4 ≤ budget)
    (P Q H H' : PMF (List Bool)) (hw : ∀ word ∈ P.support ∪ Q.support, word.length = n)
    (err : ℝ) (he : 0 ≤ err)
    (D : BinaryBooleanCircuit k 1) :
    let run (word : List Bool) (coins : Fin c → Bool) :=
      List.ofFn (Sim.eval (Fin.append (fun i => word.getD i.val false) coins))
    let simulated (law : PMF (List Bool)) :=
      law.bind fun word => (PMF.uniformOfFintype (Fin c → Bool)).map (run word)
    CloseTo (simulated P) H (ENNReal.ofReal err) →
    CloseTo (simulated Q) H' (ENNReal.ofReal err) →
    let S := booleanCircuitSize D + budget
    ∃ composed : BinaryBooleanCircuit (n + c) 1,
      booleanCircuitSize composed ≤ S ∧
      (∀ word ∈ P.support ∪ Q.support, ∀ tape,
        evalBooleanWord composed (word ++ List.ofFn tape) 0 = evalBooleanWord D (run word tape) 0) ∧
      ∃ reduction : (Fin c → Bool) → BinaryBooleanCircuit n 1,
        (∀ tape, booleanCircuitSize (reduction tape) ≤ S ∧
          ∀ word ∈ P.support ∪ Q.support,
            evalBooleanWord (reduction tape) word 0 =
              evalBooleanWord composed (word ++ List.ofFn tape) 0) ∧
        ∃ worst : Fin c → Bool,
          (∀ tape, circuitAdvantage (reduction tape) P Q ≤ circuitAdvantage (reduction worst) P Q) ∧
          circuitAdvantage D H H' ≤ circuitAdvantage (reduction worst) P Q + 2 * err := by
  dsimp only
  intro hP hQ
  let C := D.comp (expandNand Sim)
  let reduce (tape : Fin c → Bool) := Lib.SEInfra.fixBooleanTape C tape
  let run (word : List Bool) (tape : Fin c → Bool) :=
    List.ofFn (Sim.eval (Fin.append (fun i => word.getD i.val false) tape))
  have hCsize : C.size = 2 + 2 * Sim.size + D.size := by
    simp only [C, Circuit.size_comp, expandNand_size]
  have hC (word : List Bool) (hs : word ∈ P.support ∪ Q.support) (tape : Fin c → Bool) :
      evalBooleanWord C (word ++ List.ofFn tape) 0 = evalBooleanWord D (run word tape) 0 := by
    simp only [C, evalBooleanWord, Circuit.eval_comp, expandNand_eval, getD_append_tape word (hw word hs),
      run, getD_ofFn]
  have hReduce (tape : Fin c → Bool) (word : List Bool) (hs : word ∈ P.support ∪ Q.support) :
      evalBooleanWord (reduce tape) word 0 = evalBooleanWord C (word ++ List.ofFn tape) 0 := by
    simp only [reduce, evalBooleanWord, Lib.SEInfra.eval_fixBooleanTape,
      getD_append_tape word (hw word hs)]
  refine ⟨C, ?_, hC, reduce, fun tape => ⟨?_, fun w hw => hReduce tape w hw⟩, ?_⟩
  · dsimp only [booleanCircuitSize]
    rw [hCsize]
    omega
  · dsimp only [booleanCircuitSize, reduce]
    rw [Lib.SEInfra.size_fixBooleanTape, hCsize]
    omega
  let tapeLaw := PMF.uniformOfFintype (Fin c → Bool)
  let sim (X : PMF (List Bool)) := X.bind fun word => tapeLaw.map (run word)
  let test (word : List Bool) : ProbComp Bool := pure (evalBooleanWord D word 0)
  let accept (X : PMF (List Bool)) := ((distinguishingGame X test).succProbability : ℝ)
  have hAccept (X : PMF (List Bool)) :
      accept X = (X.map (fun word => evalBooleanWord D word 0) true).toReal := by
    unfold accept
    rw [Game.coe_succProbability, distinguishingGame_eq_bind]
    rfl
  have hFixed (X : PMF (List Bool)) (hX : X.support ⊆ P.support ∪ Q.support) (tape : Fin c → Bool) :
      accept (X.map (fun word => run word tape)) =
        (X.map (fun word => evalBooleanWord (reduce tape) word 0) true).toReal := by
    rw [hAccept, PMF.map_comp]
    congr 2
    exact PMF.map_congr_on_support _ _ _ fun word hs =>
      (hC word (hX hs) tape).symm.trans (hReduce tape word (hX hs)).symm
  have hMix (X : PMF (List Bool)) :
      sim X = tapeLaw.bind fun tape => X.map (fun word => run word tape) := by
    unfold sim
    exact PMF.bind_comm _ _ _
  obtain ⟨hMean, worst, _, hMax, hMeanMax⟩ :=
    lem_hardwire (Fin c → Bool) (List Bool) (List Bool) tapeLaw P Q test
      (fun tape word => run word tape) (fun tape word => run word tape)
  change |accept _ - accept _| = _ at hMean
  have hDiff (tape : Fin c → Bool) :
      |accept (P.map (fun word => run word tape)) - accept (Q.map (fun word => run word tape))| =
        circuitAdvantage (reduce tape) P Q := by
    rw [hFixed P (fun _ hs => Or.inl hs), hFixed Q (fun _ hs => Or.inr hs)]
    rfl
  have hStep : circuitAdvantage D (sim P) (sim Q) ≤ circuitAdvantage (reduce worst) P Q := by
    change _ ≤ |accept (P.map (fun word => run word worst)) - accept (Q.map (fun word => run word worst))|
      at hMeanMax
    rw [hDiff] at hMeanMax
    rw [show circuitAdvantage D (sim P) (sim Q) = |accept (sim P) - accept (sim Q)| by
      rw [hAccept, hAccept]; rfl, hMix, hMix, hMean]
    exact hMeanMax
  refine ⟨worst, fun tape => ?_, ?_⟩
  · rw [← hDiff tape, ← hDiff worst]
    exact hMax tape (PMF.mem_support_uniformOfFintype tape)
  · have hLeft : circuitAdvantage D H (sim P) ≤ err := circuitAdvantage_le_closeTo D he hP.symm
    have hRight : circuitAdvantage D (sim Q) H' ≤ err := circuitAdvantage_le_closeTo D he hQ
    have hTri₁ := circuitAdvantage_triangle D H (sim P) H'
    have hTri₂ := circuitAdvantage_triangle D (sim P) (sim Q) H'
    linarith only [hLeft, hRight, hTri₁, hTri₂, hStep]

end LevelledHE.Lib.SESecurity

end
