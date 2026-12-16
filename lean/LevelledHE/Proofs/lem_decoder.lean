module

public import LevelledHE.Statements.lem_decoder
public import LevelledHE.Proofs.lem_adder
public import LevelledHE.Proofs.lem_multiplier
public import LevelledHE.Lib.Decoder.Resources
public import LevelledHE.Lib.Decoder.Evaluation
public import LevelledHE.Lib.Decoder.ConstructionTime

/-! Proof of `lem_decoder`. -/

@[expose] public section

namespace LevelledHE

open Lib.Decoder

theorem lem_decoder : Statements.lem_decoder := by
  obtain ⟨⟨adder, hadd, haddSpec⟩, cmp, hcmp, hcmpSpec⟩ := lem_adder
  obtain ⟨mult, hmul, hmulSpec⟩ := lem_multiplier
  refine ⟨decoder adder mult cmp, decoder_polytime hadd hcmp hmul, ?_⟩
  intro t N ht hN c hc
  obtain ⟨hd, hs⟩ := decoder_resources
    (fun u hu => ⟨(haddSpec u hu).1, (haddSpec u hu).2.1⟩)
    (fun u a hu ha ha' => ⟨(hcmpSpec u a hu ha ha').1, (hcmpSpec u a hu ha ha').2.1⟩)
    (fun u hu => ⟨(hmulSpec u hu).1, (hmulSpec u hu).2.1⟩) ht hN c
  exact ⟨hd, hs, fun x => decoder_eval (fun u hu => (haddSpec u hu).2.2)
    (fun u a hu ha ha' => (hcmpSpec u a hu ha ha').2.2)
    (fun u hu => (hmulSpec u hu).2.2) ht hN hc x⟩

end LevelledHE

end
