module

public import LevelledHE.Lib.Security.MaskReplayWord
public import LevelledHE.Defs.Hybrids
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! A strict polynomial-time test that restores the input view from a mask challenge. -/

/-! Adapted from the first version’s `Lib/SecureAlt/MaskReplay.lean`. -/

@[expose] public section

open LevelledHE.Lib.Secure

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev MaskReplayData := MaskWordContext × List (List ℕ) × List ℕ

private abbrev encMaskReplayData : MaskReplayData ↪ List Bool :=
  encProd encMaskWordContext (encProd (encList (encList encNat)) (encList encNat))

private theorem replayMaskWord_polyTime :
    ComputableInPolyTime (fun p : MaskReplayData => replayMaskWord p.1 p.2.1 p.2.2)
      encMaskReplayData encBits := by
  let rows := encList (encList encNat)
  let vector := encList encNat
  have hctx := fst encMaskWordContext (encProd rows vector)
  have hblocks := snd encMaskWordContext (encProd rows vector)
  have hA := (fst rows vector).comp hblocks
  have hy := (snd rows vector).comp hblocks
  have hmatrices := bitsAppend
    (bitsAppend (encMaskWordContext_matricesBefore_polyTime hctx) (delimit.comp hA.encoding_comp))
    (encMaskWordContext_matricesAfter_polyTime hctx)
  have hvectors := bitsAppend
    (bitsAppend (encMaskWordContext_vectorsBefore_polyTime hctx) (delimit.comp hy.encoding_comp))
    (encMaskWordContext_vectorsAfter_polyTime hctx)
  have htransition := bitsAppend
    (bitsAppend (bitsAppend (encMaskWordContext_transitionHeader_polyTime hctx)
      (delimit.comp hmatrices)) (delimit.comp hvectors))
    (encMaskWordContext_transitionTail_polyTime hctx)
  have hlayer := bitsAppend
    (bitsAppend (encMaskWordContext_transitionsBefore_polyTime hctx) (delimit.comp htransition))
    (encMaskWordContext_transitionsAfter_polyTime hctx)
  have hbefore := encMaskWordContext_publicBefore_polyTime hctx
  have hpublic := bitsAppend (bitsAppend hbefore (delimit.comp hlayer))
    (encMaskWordContext_layersAfter_polyTime hctx)
  exact ComputableInPolyTime.ite (encMaskWordContext_passthrough_polyTime hctx) hbefore
    (bitsAppend (delimit.comp hpublic) (encMaskWordContext_challenge_polyTime hctx))

private abbrev MaskReplayChallenge := MaskWordContext × List (List ℤ) × List ℤ

private abbrev encMaskReplayChallenge : MaskReplayChallenge ↪ List Bool :=
  encProd encMaskWordContext (encProd (encList (encList encIntBin)) (encList encIntBin))

private abbrev MaskReplayTestInput := (ℕ × List Bool) × MaskReplayChallenge

private abbrev encMaskReplayTestInput : MaskReplayTestInput ↪ List Bool :=
  encProd (encProd encUnary encBits) encMaskReplayChallenge

private def maskReplayTest (D : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (p : MaskReplayTestInput) : ProbComp Bool :=
  D (p.1, replayMaskWord p.2.1 (p.2.2.1.map (List.map Int.toNat)) (p.2.2.2.map Int.toNat))

private theorem maskReplayTest_ppt {D : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hD : IsPPTOn encAdvisedInput encBool D) :
    IsPPTOn encMaskReplayTestInput encBool (maskReplayTest D) := by
  let header := encProd encUnary encBits
  let rows := encList (encList encIntBin)
  let vector := encList encIntBin
  have hadvice := fst header encMaskReplayChallenge
  have hchallenge := snd header encMaskReplayChallenge
  have hctx := (fst encMaskWordContext (encProd rows vector)).comp hchallenge
  have hblocks := (snd encMaskWordContext (encProd rows vector)).comp hchallenge
  have hA := (map (map intBin_toNat)).comp ((fst rows vector).comp hblocks)
  have hy := (map intBin_toNat).comp ((snd rows vector).comp hblocks)
  exact hD.preprocess (hadvice.prod (replayMaskWord_polyTime.comp (hctx.prod (hA.prod hy))))

/-- A strict-PPT word test agrees with the original advised test on a reconstructed public view,
for every formatted mask challenge. -/
theorem exists_maskReplay_test {D : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hD : IsPPTOn encAdvisedInput encBool D) :
    ∃ W : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool W ∧
      ∀ (r k d : ℕ) [NeZero r] (n : ℕ) (advice : List Bool) (ctx : MaskWordContext)
        (A : Matrix (Fin k) (Fin d) (ZMod r)) (y : Fin k → ZMod r),
        W ((n, advice), encMaskInput r k d (encMaskWordContext ctx, A, y)) =
          D ((n, advice), replayMaskWord ctx
            (List.ofFn fun i : Fin k => List.ofFn fun j : Fin d => (A i j).val)
            (List.ofFn fun i : Fin k => (y i).val)) := by
  obtain ⟨W, hW, heq⟩ := (maskReplayTest_ppt hD).exists_bool_factor (words := encAdvisedInput)
    (toWords := fun p => (p.1, encMaskReplayChallenge p.2)) fun _ => rfl
  refine ⟨W, hW, ?_⟩
  intro r k d _ n advice ctx A y
  let rows : List (List ℤ) := List.ofFn fun i : Fin k => List.ofFn fun j : Fin d =>
    ZMod.cast (A i j)
  let vector : List ℤ := List.ofFn fun i : Fin k => ZMod.cast (y i)
  change W ((n, advice), encMaskReplayChallenge (ctx, rows, vector)) = _
  rw [← heq ((n, advice), (ctx, rows, vector))]
  simp only [maskReplayTest, rows, vector, List.map_ofFn, Function.comp_def, ZMod.cast_eq_val,
    Int.toNat_natCast]

end LevelledHE.Lib.Security

end
