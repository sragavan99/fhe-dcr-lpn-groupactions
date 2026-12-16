module

public import CslibFrontier.Crypto.Computational.Nonuniform.Advice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Extension

@[expose] public section

namespace LevelledHE.Lib.SecureAlt

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime

/-- Run a typed Paillier simulator on the encoded advice and modulus. -/
theorem exists_paillierSimulator_of_typed
    {α : Type} {enc : α ↪ List Bool}
    {G : α × ℕ → ProbComp (List Bool × ℕ)}
    (hG : IsPPTOn (encProd enc encNat) (encProd encBits encNat) G) :
    ∃ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ),
      IsPPTOn encAdvisedInput (encProd encBits encNat) Sim ∧
        ∀ n a N, Sim ((n, enc a), encNat N) = G (a, N) := by
  let D := Decoder.pair Decoder.bits Decoder.nat
  obtain ⟨W, hW, heq⟩ := hG.exists_factor (words := encProd encBits encBits)
    (toWords := fun p => (enc p.1, encNat p.2)) (fun _ => rfl)
    D.computableInPolyTime D.decode_enc
  refine ⟨fun u => W (u.1.2, u.2), ?_, fun n a N => (heq (a, N)).symm⟩
  let encHeader := encProd encUnary encBits
  exact hW.preprocess ((fst encHeader encBits).snd'.prod (snd encHeader encBits))

end LevelledHE.Lib.SecureAlt

end
