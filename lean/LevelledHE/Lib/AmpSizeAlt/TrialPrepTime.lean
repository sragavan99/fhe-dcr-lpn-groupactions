module

public import LevelledHE.Lib.AmpSizeAlt.DrawTimeRank
public import LevelledHE.Lib.AmpSizeAlt.IndicesTime
public import LevelledHE.Lib.AmpSizeAlt.WordOpsTrial
import CslibFrontier.Tactic.PolyTime

/-! Strict polynomial-time preparation of one amplifier trial. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The modulus, unary dimension, source matrix and labels of a trial. -/
abbrev TrialPrepInput := (ℕ × ℕ) × (KernelRows × List ℕ)
abbrev encTrialPrepInput : TrialPrepInput ↪ List Bool :=
  encProd (encProd encNat encUnary) (encProd encKernelRows encKernelRow)

/-- The trial matrix and labels, followed by the randomized basis and its label product. -/
abbrev TrialPrepOutput := (KernelRows × List ℕ) × (KernelRows × List ℕ)
abbrev encTrialPrepOutput : TrialPrepOutput ↪ List Bool :=
  encProd (encProd encKernelRows encKernelRow) (encProd encKernelRows encKernelRow)

/-- Reject a rank-deficient trial. Otherwise randomize the ordered basis and apply it to the labels. -/
noncomputable def cappedTrialPreparedRowsWords (r n : ℕ) (At : KernelRows) (ot : List ℕ) :
    ProbComp (Option TrialPrepOutput) :=
  if fullColumnRankWords r n At then
    (fun M =>
      let G := mulModMatrix r (4 * n + 1) M (trialLeftKernelBasisWords r n At)
      some ((At, ot), (G, mulModVector r G ot))) <$>
        cappedRankMatrixWords r (3 * n + 1) (3 * n + 1) (4 * n) (4 * n)
  else pure none

/-- Draw distinct row indices and nonzero factors, then prepare the weighted trial. -/
noncomputable def cappedTrialPreparedWords (r n : ℕ) (A : KernelRows) (oTop : List ℕ) :
    ProbComp (Option TrialPrepOutput) :=
  if 4 * n + 1 ≤ A.length then do
    let idx ← cappedEmbeddingWords (4 * n) (4 * n + 1) A.length
    let weights ← cappedNonzeroVectorWords r (4 * n + 1) (4 * n)
    cappedTrialPreparedRowsWords r n (trialRowsWords r A idx weights)
      (trialLabelsWords r oTop idx weights)
  else pure none

private theorem isPPTOn_cappedTrialPreparedRowsWords :
    IsPPTOn encTrialPrepInput (encSilentOption encTrialPrepOutput)
      (fun x => cappedTrialPreparedRowsWords x.1.1 x.1.2 x.2.1 x.2.2) := by
  let encParams := encProd encNat encUnary
  let encData := encProd encKernelRows encKernelRow
  have hp := fst encParams encData
  have hd := snd encParams encData
  have h3n := unary_add' (unary_mul' (const 3) hp.snd') (const 1)
  have h4n := unary_mul' (const 4) hp.snd'
  have hM := isPPTOn_cappedRankMatrixWords hp.fst' h3n h3n h4n h4n
  have htest := computableInPolyTime_fullColumnRankWords.comp (hp.prod hd.fst')
  let encAfter := encProd encTrialPrepInput encKernelRows
  have hi := fst encTrialPrepInput encKernelRows
  have hparams := hp.comp hi
  have hdata := hd.comp hi
  have hAt := hdata.fst'
  have hot := hdata.snd'
  have hwidth := unary_add' (unary_mul' (const 4) hparams.snd') (const 1)
  have hbasis := computableInPolyTime_trialLeftKernelBasisWords.comp (hparams.prod hAt)
  have hG := computableInPolyTime_mulModMatrix.comp
    ((hparams.fst'.prod hwidth).prod ((snd encTrialPrepInput encKernelRows).prod hbasis))
  have hy := computableInPolyTime_mulModVector.comp ((hparams.fst'.prod hG).prod hot)
  have hfinish := (optionSome encTrialPrepOutput).comp (hdata.prod (hG.prod hy))
  exact IsPPTOn.cond htest (hM.map_with hfinish)
    (ComputableInPolyTime.const none).isPPTOn

/-- One strict polynomial-time sampler implements preparation on binary matrix and label inputs. -/
theorem isPPTOn_cappedTrialPreparedWords :
    IsPPTOn encTrialPrepInput (encSilentOption encTrialPrepOutput)
      (fun x => cappedTrialPreparedWords x.1.1 x.1.2 x.2.1 x.2.2) := by
  let encParams := encProd encNat encUnary
  let encData := encProd encKernelRows encKernelRow
  have hp := fst encParams encData
  have hd := snd encParams encData
  have h4n := unary_mul' (const 4) hp.snd'
  have hwidth := unary_add' h4n (const 1)
  have hm := (length_list encKernelRow).comp hd.fst'
  have htest := unary_le.comp (hwidth.prod hm)
  have hidx := isPPTOn_cappedEmbeddingWords.preprocess (h4n.prod (hwidth.prod
    (unary_to_binary.comp hm)))
  let encWithIdx := encProd encTrialPrepInput encKernelRow
  have hi := fst encTrialPrepInput encKernelRow
  have hweights := isPPTOn_cappedNonzeroVectorWords (hp.fst'.comp hi)
    (hwidth.comp hi) (h4n.comp hi)
  have hj := fst encWithIdx encKernelRow
  have hparams := hp.comp (hi.comp hj)
  have hdata := hd.comp (hi.comp hj)
  have hsample := ((snd encTrialPrepInput encKernelRow).comp hj).prod
    (snd encWithIdx encKernelRow)
  have hAt := computableInPolyTime_trialRowsWords.comp ((hparams.fst'.prod hdata.fst').prod hsample)
  have hot := computableInPolyTime_trialLabelsWords.comp ((hparams.fst'.prod hdata.snd').prod hsample)
  have hprepared := isPPTOn_cappedTrialPreparedRowsWords.preprocess (hparams.prod (hAt.prod hot))
  exact IsPPTOn.ite htest (hidx.bind_with (hweights.bind_with hprepared))
    (ComputableInPolyTime.const none).isPPTOn

end LevelledHE.Lib.AmpSizeAlt

end
