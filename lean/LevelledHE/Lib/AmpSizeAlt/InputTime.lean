module

public import LevelledHE.Lib.AmpSize.Advice
public import LevelledHE.Lib.AmpSizeAlt.KernelBasisTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-! Decode the amplifier's header and challenge with a separate linear charge for advice. -/

public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib.Crypto Turing.MultiTapeTM
open Cslib.Encoding (undelimit dropDelimited undelimit_delimit_append dropDelimited_delimit_append
  length_encProd)

private abbrev AmplifierInput := (ℕ × List Bool) × List Bool

/-- The numeric state for the amplifier and the original adversary's size and advice. -/
abbrev DecodedAmplifierInput := (ℕ × List ℕ × KernelRows × List ℕ) × (ℕ × List Bool)

abbrev encDecodedAmplifierInput : DecodedAmplifierInput ↪ List Bool :=
  encProd (encProd encUnary (encProd (encList encNat) (encProd encKernelRows encKernelRow)))
    (encProd encUnary encBits)

private abbrev DecodeHeaderInput := ℕ × List Bool × List Bool
private abbrev encDecodeHeaderInput : DecodeHeaderInput ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

private abbrev encDecodedHeader : (ℕ × List ℕ × KernelRows × List ℕ) ↪ List Bool :=
  encProd encUnary (encProd (encList encNat) (encProd encKernelRows encKernelRow))

private def decodeLPNRow (word : List Bool) : List ℕ :=
  (frames word).map fun entry => Decoder.nat.decode entry.tail

private def decodeLPNRows (word : List Bool) : KernelRows :=
  (frames word).map decodeLPNRow

private def prepareDecodeHeader (u : AmplifierInput) : DecodeHeaderInput :=
  (u.1.1, undelimit u.1.2, u.2)

private def decodeHeader (p : DecodeHeaderInput) : ℕ × List ℕ × KernelRows × List ℕ :=
  (p.1, Decoder.nat.list.decode p.2.1,
    decodeLPNRows (undelimit p.2.2), decodeLPNRow (dropDelimited p.2.2))

private def decodeAdversaryContext (u : AmplifierInput) : ℕ × List Bool :=
  let rest := dropDelimited u.1.2
  ((undelimit rest).length, dropDelimited rest)

/-- Decode the amplifier input, taking magnitudes for signed entries in arbitrary challenge words. -/
def decodeAmplifierInput (u : (ℕ × List Bool) × List Bool) : DecodedAmplifierInput :=
  (decodeHeader (prepareDecodeHeader u), decodeAdversaryContext u)

private theorem decodeLPNRow_enc {r k : ℕ} [NeZero r] (v : Fin k → ZMod r) :
    decodeLPNRow (encZModVec k r v) = kernelRowWord v := by
  change ((frames (encList encIntBin (List.ofFn fun i => ZMod.cast (v i)))).map
    fun entry => Decoder.nat.decode entry.tail) = _
  simp only [frames_encList, List.map_ofFn, Function.comp_def, encIntBin_apply, List.tail_cons,
    ZMod.cast_eq_val, Int.natAbs_natCast, kernelRowWord]
  exact congrArg List.ofFn (funext fun i => Decoder.nat.decode_enc (v i).val)

private theorem decodeLPNRows_enc {r m n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) (ZMod r)) :
    decodeLPNRows (encZModMatrix m n r A) = kernelMatrixWords A := by
  change ((frames (encList (encList encIntBin)
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => ZMod.cast (A i j)))).map
    decodeLPNRow) = _
  simp only [frames_encList, List.map_ofFn, Function.comp_def, kernelMatrixWords]
  exact congrArg List.ofFn (funext fun i => decodeLPNRow_enc (A i))

/-- On canonical inputs the layers of framing yield each header field, least representatives
of the challenge, and the untouched adversary advice. -/
theorem decodeAmplifierInput_encode (r m n reps trials threshold cutoff k : ℕ) [NeZero r]
    (a : List Bool) (A : Matrix (Fin m) (Fin n) (ZMod r)) (o : Fin m → ZMod r) :
    decodeAmplifierInput ((n, Lib.AmpSize.encodeAmplifierAdvice r m reps trials threshold cutoff k a),
      encLPNInput r m n (A, o)) =
      ((n, ([r, m, reps, trials, threshold, cutoff], (kernelMatrixWords A, kernelRowWord o))), (k, a)) := by
  simp only [decodeAmplifierInput, prepareDecodeHeader, decodeHeader, decodeAdversaryContext,
    Lib.AmpSize.encodeAmplifierAdvice, encLPNInput, encProd_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, encBits_apply, encUnary_apply, List.length_replicate,
    Decoder.decode_enc, decodeLPNRows_enc, decodeLPNRow_enc]

private theorem computableInPolyTime_decodeLPNRow :
    ComputableInPolyTime decodeLPNRow encBits encKernelRow := by
  have hentry := Decoder.nat.computableInPolyTime.comp
    Internal.DecoderWords.tail_degree.computableInPolyTime
  exact (ComputableInPolyTime.map hentry).comp computableInPolyTime_frames

private theorem computableInPolyTime_decodeHeader :
    ComputableInPolyTime decodeHeader encDecodeHeaderInput encDecodedHeader := by
  open ComputableInPolyTime in
  have hn := fst encUnary (encProd encBits encBits)
  have htail := snd encUnary (encProd encBits encBits)
  have hparams := (Decoder.nat.list).computableInPolyTime.comp htail.fst'
  have hrows := ((map computableInPolyTime_decodeLPNRow).comp computableInPolyTime_frames).comp
    (undelimit.comp htail.snd')
  have ho := computableInPolyTime_decodeLPNRow.comp (dropDelimited.comp htail.snd')
  exact hn.prod (hparams.prod (hrows.prod ho))

private def amplifierInputLength (u : AmplifierInput) := (encAdvisedInput u).length

private theorem computableInO_prepareDecodeHeader :
    ComputableInO prepareDecodeHeader encAdvisedInput encDecodeHeaderInput
      amplifierInputLength amplifierInputLength := by
  have hfirst := ComputableInO.fst (encProd encUnary encBits) encBits
  have hx := ComputableInO.snd (encProd encUnary encBits) encBits
  have hc : ComputableInO prepareDecodeHeader encAdvisedInput encDecodeHeaderInput
      (fun u => amplifierInputLength u + (amplifierInputLength u + amplifierInputLength u))
      (fun u => amplifierInputLength u + (amplifierInputLength u + amplifierInputLength u)) :=
    hfirst.fst'.prod
      ((Internal.DecoderWords.undelimit_degree.inO_one.comp_linear hfirst.snd').prod hx)
  exact hc.mono 3 (fun _ => by omega) (fun _ => by omega)

private theorem computableInO_decodeAdversaryContext :
    ComputableInO decodeAdversaryContext encAdvisedInput (encProd encUnary encBits)
      amplifierInputLength amplifierInputLength := by
  have hfirst := ComputableInO.fst (encProd encUnary encBits) encBits
  have hdrop := Internal.DecoderWords.dropDelimited_degree.inO_one
  have hundelimit := Internal.DecoderWords.undelimit_degree.inO_one
  have hrest := hdrop.comp_linear hfirst.snd'
  have hk := Internal.DecoderWords.unary_degree.inO_one.comp_linear (hundelimit.comp_linear hrest)
  have hc : ComputableInO decodeAdversaryContext encAdvisedInput (encProd encUnary encBits)
      (fun u => amplifierInputLength u + amplifierInputLength u)
      (fun u => amplifierInputLength u + amplifierInputLength u) :=
    hk.prod (hdrop.comp_linear hrest)
  exact hc.mono 2 (fun _ => by omega) (fun _ => by omega)

private theorem length_prepareDecodeHeader_le (u : AmplifierInput) :
    (encDecodeHeaderInput (prepareDecodeHeader u)).length + 1 ≤
      3 * (u.1.1 + (undelimit u.1.2).length + u.2.length + 1) := by
  simp only [encDecodeHeaderInput, prepareDecodeHeader, length_encProd, encBits_apply,
    encUnary_apply, List.length_replicate]
  omega

/-- Input conversion has a polynomial charge in the unary size, the binary parameter header
and the challenge length, plus a linear charge for the full input. -/
theorem computableInO_decodeAmplifierInput :
    ∃ c d : ℕ, ComputableInO decodeAmplifierInput encAdvisedInput encDecodedAmplifierInput
      (fun u => c * (u.1.1 + (undelimit u.1.2).length + u.2.length + 1) ^ d +
        (encAdvisedInput u).length)
      (fun u => c * (u.1.1 + (undelimit u.1.2).length + u.2.length + 1) ^ d +
        (encAdvisedInput u).length) := by
  obtain ⟨T, S, hT, hS, hparse⟩ := computableInPolyTime_decodeHeader.exists_computableInO
  obtain ⟨c, d, hpoly⟩ := (hT.add hS).exists_le
  have hbound (u : AmplifierInput) :
      T (prepareDecodeHeader u) + S (prepareDecodeHeader u) ≤
        (c * 3 ^ d) * (u.1.1 + (undelimit u.1.2).length + u.2.length + 1) ^ d := calc
    _ ≤ c * ((encDecodeHeaderInput (prepareDecodeHeader u)).length + 1) ^ d :=
      hpoly (prepareDecodeHeader u)
    _ ≤ c * (3 * (u.1.1 + (undelimit u.1.2).length + u.2.length + 1)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (length_prepareDecodeHeader_le u) d)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hin := (hparse.comp computableInO_prepareDecodeHeader).prod computableInO_decodeAdversaryContext
  refine ⟨c * 3 ^ d, d, hin.mono 2 (fun u => ?_) (fun u => ?_)⟩
  · have h := hbound u
    simp only [amplifierInputLength]
    omega
  · have h := hbound u
    simp only [amplifierInputLength]
    omega

end LevelledHE.Lib.AmpSizeAlt

end
