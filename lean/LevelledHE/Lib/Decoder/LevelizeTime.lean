module

public import LevelledHE.Lib.Decoder.Levelize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The levelizer's running time

The construction reads the original wire numbers from the circuit encoding.
Its only loops enumerate unary input positions and repeat a layer a unary
number of times. The certificates count the entire encoded output.
-/

@[expose] public section

namespace LevelledHE.Lib.Decoder

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private theorem inputCopies_polytime :
    ComputableInPolyTime inputCopies encUnary (encList encLevelGate) :=
  (encLevelGate_id_polyTime unary_to_binary).map.comp range

private theorem roundGate_polytime :
    ComputableInPolyTime roundGate (Circuit.encGate encNandOp) encLevelGate := by
  have hw := snd encNandOp (encList encNat)
  exact encLevelGate_nand_polyTime
    (listGetD_binary 0 hw (const 0)) (listGetD_binary 0 hw (const 1))

private theorem subtract_two_polytime {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => f a - 2) enc encUnary :=
  unary_sub.comp (hf.prod (const 2))

/-- A uniform polynomial-time certificate on the complete typed input encoding. -/
theorem levelize_polytime :
    ComputableInPolyTime levelize (encProd encUnary encNandCircuit) encLeveledCircuit := by
  let encCode := Circuit.encCode encNandOp
  have hread : ComputableInPolyTime
      (fun c : Σ n, Circuit nandSignature n 1 => (c.1, c.2.code))
      encNandCircuit (encProd encUnary encCode) :=
    of_eq fun _ => rfl
  have hc := hread.comp (snd encUnary encNandCircuit)
  have hn := hc.fst'
  have hm := subtract_two_polytime hn
  have hgates := hc.snd'.fst'
  have hround := (inputCopies_polytime.comp hn).listAppend' (roundGate_polytime.map.comp hgates)
  have hinit := (inputCopies_polytime.comp hm).listAppend'
    (cons' (const (.const false)) (cons' (const (.const true))
      ((const (α := NandCode) (LevelGate.const false)).map.comp hgates)))
  have hout := listGetD_binary (encA := encNat) 0 hc.snd'.snd' (const 0)
  have hlast := listGetD_binary (encA := encLevelGate) (.const false) hround hout
  have hrepeated := replicate (subtract_two_polytime (fst encUnary encNandCircuit)) hround
  have hlayers := cons' hinit (hrepeated.listAppend' (cons' (cons' hlast (const [])) (const [])))
  exact encLeveledCircuit_mk_polyTime hm hlayers

end LevelledHE.Lib.Decoder

end
