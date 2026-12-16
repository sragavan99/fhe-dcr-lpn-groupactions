module

public import LevelledHE.Lib.GReadAlt.EvalSelection
public import LevelledHE.Lib.GInfraAlt.GateExpansionMachine

@[expose] public section

namespace LevelledHE.Lib.GLevelledAlt

open G P2 Lib.GReadAlt Lib.GInfraAlt

private theorem ofFn_read {n : ℕ} (coins : QWord n) (k : Fin n) :
    (List.ofFn coins)[k.val]?.getD false = coins k := by
  simp

/-- The coefficients computed from the observed selection bits agree with the typed gate lane. -/
theorem gateSelection_coefficients (p : Grid) (hp : 1 ≤ p.b) (input : EvalLaneInput p)
    (coins : QWord input.selectionBits) :
    gateCoefficientKernel gateMachineMasks
      (gateSelection p.b (List.ofFn coins) (encodeEvalLaneOperands input), gateClock p) =
      List.ofFn (input.coefficients coins) := by
  cases input with
  | identity bundle =>
    have h := selectedBundleWord_eq p 0 bundle (List.ofFn coins) coins
      (fun k => by simpa only [Nat.zero_add] using ofFn_read coins k)
    simp only [encodeEvalLaneOperands, gateSelection, h, EvalLaneInput.coefficients]
    exact gateCoefficientKernel_eq p hp (fun x _ => x) _ _
      (gateMachineMasks_eq p hp (fun x _ => x) _ _)
  | nand left right =>
    let leftWidth := p.c * Nat.log2 left.length
    let rightWidth := p.c * Nat.log2 right.length
    let split := splitWord leftWidth rightWidth coins
    have hLeft := selectedBundleWord_eq p 0 left (List.ofFn coins) split.1
      (fun k => by rw [Nat.zero_add]; exact ofFn_read coins (Fin.castAdd rightWidth k))
    have hRight := selectedBundleWord_eq p leftWidth right (List.ofFn coins) split.2
      (fun k => ofFn_read coins (Fin.natAdd leftWidth k))
    have hCount : selectionCount (left.map G.Lane.word) = leftWidth := by
      simp [selectionCount, leftWidth, Grid.c]
    simp only [encodeEvalLaneOperands, gateSelection, hCount, hLeft, hRight]
    exact gateCoefficientKernel_eq p hp (fun x y => !(x && y)) _ _
      (gateMachineMasks_eq p hp (fun x y => !(x && y)) _ _)

end LevelledHE.Lib.GLevelledAlt

end
