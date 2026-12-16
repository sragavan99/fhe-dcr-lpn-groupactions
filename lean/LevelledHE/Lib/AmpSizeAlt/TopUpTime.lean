module

public import LevelledHE.Lib.AmpSizeAlt.DrawTime
public import LevelledHE.Lib.AmpSizeAlt.WordOps
import CslibFrontier.Tactic.PolyTime

/-! Sample the capped top-up noise and add it to the input labels. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.AmpSize

abbrev TopUpLabelsInput := (ℕ × ℕ × ℕ) × List ℕ

/-- The modulus and cutoff are binary, and the amplifier's dimension is unary. -/
abbrev encTopUpLabelsInput : TopUpLabelsInput ↪ List Bool :=
  encProd (encProd encNat (encProd encUnary encNat)) encKernelRow

/-- The independently topped-up labels as a single list of least representatives. -/
noncomputable def cappedTopUpLabelsWords (r n cutoff : ℕ) (o : List ℕ) : ProbComp (List ℕ) :=
  addModVector r o <$> cappedTopUpVectorWords r n cutoff (ampSamples n)

theorem isPPTOn_cappedTopUpLabelsWords :
    IsPPTOn encTopUpLabelsInput encKernelRow
      (fun p : TopUpLabelsInput => cappedTopUpLabelsWords p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hr : ComputableInPolyTime (fun p : TopUpLabelsInput => p.1.1) encTopUpLabelsInput encNat := by
    polytime [encTopUpLabelsInput]
  have hn : ComputableInPolyTime (fun p : TopUpLabelsInput => p.1.2.1) encTopUpLabelsInput encUnary := by
    polytime [encTopUpLabelsInput]
  have hcutoff : ComputableInPolyTime (fun p : TopUpLabelsInput => p.1.2.2) encTopUpLabelsInput encNat := by
    polytime [encTopUpLabelsInput]
  have hlength : ComputableInPolyTime (fun p : TopUpLabelsInput => ampSamples p.1.2.1)
      encTopUpLabelsInput encUnary := by polytime [ampSamples]
  have hnoise := isPPTOn_cappedTopUpVectorWords hr hn hcutoff hlength
  have horiginal : ComputableInPolyTime (fun p : TopUpLabelsInput => (p.1.1, p.2))
      encTopUpLabelsInput (encProd encNat encKernelRow) := by polytime [encTopUpLabelsInput]
  let hinput := (horiginal.comp (fst encTopUpLabelsInput encKernelRow)).prod (snd encTopUpLabelsInput encKernelRow)
  exact hnoise.map_with (computableInPolyTime_addModVector.comp hinput)

theorem eval_cappedTopUpLabelsWords (r n cutoff : ℕ) [NeZero r]
    (o : Fin (ampSamples n) → ZMod r) :
    (cappedTopUpLabelsWords r n cutoff (kernelRowWord o)).eval =
      (ProbComp.eval ((fun e => o + e) <$> cappedTopUpVector r n cutoff (ampSamples n))).map kernelRowWord := by
  simp only [cappedTopUpLabelsWords, ProbComp.eval_map, eval_cappedTopUpVectorWords,
    PMF.map_comp, Function.comp_def]
  apply congrArg (fun f => (cappedTopUpVector r n cutoff (ampSamples n)).eval.map f)
  funext e
  exact addModVector_words o e

end LevelledHE.Lib.AmpSizeAlt

end
