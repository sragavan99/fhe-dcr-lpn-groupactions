module

public import LevelledHE.Defs.SE.SchemeCircuit
public import LevelledHE.Lib.FHE.ClosedCircuitTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private theorem schemeWire_toNat {m k : ℕ} (w : Wire (m + 2) k) :
    (SE.schemeWire w).toNat = w.toNat := by
  cases w with
  | input i =>
    by_cases hi : i.val < m
    · simp only [SE.schemeWire, dite_eq_left hi, Wire.toNat_input]
    · simp only [SE.schemeWire, dite_eq_right hi, Wire.toNat_input, Wire.toNat_gate]
      omega
  | gate g =>
    simp only [SE.schemeWire, Wire.toNat_gate]
    omega

private def schemeGateCode (g : MainAlt.NandGateCode) : SE.SchemeGate × List ℕ :=
  (.nand, g.2)

private def constantCodes : List (SE.SchemeGate × List ℕ) :=
  [(.const false, []), (.const true, [])]

private theorem schemeProgram_code {m k : ℕ} (p : Program nandSignature (m + 2) k) :
    (SE.schemeProgram p).code = constantCodes ++ p.code.map schemeGateCode := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [SE.schemeProgram, Program.code_gate, ih, List.map_append,
      List.map_singleton, List.append_assoc, Line.code, schemeGateCode, schemeWire_toNat]

private theorem schemeOfBoolean_code {m : ℕ} (C : Circuit Boolean.signature m 1) :
    (SE.schemeOfBoolean C).code =
      (constantCodes ++ (FHE.closedCircuit C).code.1.map schemeGateCode, (FHE.closedCircuit C).code.2) := by
  simp only [SE.schemeOfBoolean, Circuit.code, schemeProgram_code, Function.comp_apply, schemeWire_toNat]

private abbrev SchemeCode := ℕ × (List (SE.SchemeGate × List ℕ) × List ℕ)

private abbrev encSchemeCode : SchemeCode ↪ List Bool :=
  encProd encUnary (encProd (encList (Circuit.encGate SE.encSchemeGate)) (encList encNat))

private def schemeOfNandCode (c : FHE.NandCode) : SchemeCode :=
  (c.1 - 2, constantCodes ++ c.2.1.map schemeGateCode, c.2.2)

private theorem schemeOfNandCode_polyTime :
    ComputableInPolyTime schemeOfNandCode FHE.encNandCode encSchemeCode := by
  let e := FHE.encNandCode
  let h := id' (encIn := e)
  have hGate : ComputableInPolyTime schemeGateCode
      MainAlt.encNandGateCode (Circuit.encGate SE.encSchemeGate) :=
    (const SE.SchemeGate.nand).prod (snd encNandOp (encList encNat))
  have hCount : ComputableInPolyTime (fun c : FHE.NandCode => c.1 - 2) e encUnary :=
    unary_sub.comp (h.fst'.prod (const 2))
  have hRows := (map (f := schemeGateCode) hGate).comp h.snd'.fst'
  have hRows' := cons' (const (SE.SchemeGate.const false, ([] : List ℕ)))
    (cons' (const (SE.SchemeGate.const true, ([] : List ℕ))) hRows)
  change ComputableInPolyTime schemeOfNandCode e encSchemeCode
  refine (hCount.prod (hRows'.prod h.snd'.snd')).of_enc_eq ?_
  intro a
  rfl

/-- The D6 Boolean-to-scheme compiler is polynomial time. The two new leading gates replace the
NAND compiler's last two inputs, preserving all numeric wire references. This reuses Part I's
`closedCircuit_polyTime` and `Circuit.code` encoding. -/
theorem schemeOfBoolean_polyTime :
    ComputableInPolyTime (fun C : Σ m, Circuit Boolean.signature m 1 => (⟨C.1, SE.schemeOfBoolean C.2⟩ :
      Σ m, SE.SchemeCircuit m)) (Boolean.encCircuit 1) SE.encSchemeCircuit := by
  have hnand : ComputableInPolyTime (fun C : Σ m, Circuit Boolean.signature m 1 =>
      (C.1 + 2, (FHE.closedCircuit C.2).code)) (Boolean.encCircuit 1) FHE.encNandCode :=
    FHE.closedCircuit_polyTime.of_enc_eq fun _ => rfl
  refine (schemeOfNandCode_polyTime.comp hnand).of_enc_eq ?_
  intro C
  change encSchemeCode (C.1, (SE.schemeOfBoolean C.2).code) = _
  simp only [Function.comp_apply, schemeOfNandCode, schemeOfBoolean_code, Nat.add_sub_cancel]

end LevelledHE.Lib.SEClosed

end
