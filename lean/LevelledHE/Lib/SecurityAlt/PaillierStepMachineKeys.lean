module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineTables
import LevelledHE.Lib.Efficiency.SamplerComposite
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Tactic.PolyTime

/-! The Paillier step's challenge and encrypted boundary key bits. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineKeys.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open LevelledHE.Lib.Security
open LevelledHE.Lib.SecureAlt (listMapM_congr)
open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open LevelledHE.Lib.Secure Efficiency EfficiencyAlt

private theorem halfTurn_polyTime {α : Type} {enc : α ↪ List Bool}
    {N : α → ℕ} {bit : α → Bool} (hN : ComputableInPolyTime N enc encNat)
    (hb : ComputableInPolyTime bit enc encBool) :
    ComputableInPolyTime (fun a => halfTurn (N a) (bit a)) enc encNat :=
  hb.ite (binary_div' hN (const 2)) (const 0)

/-- Draw the challenge ciphertext using the boundary-zero modulus. -/
noncomputable def drawMachineChallenge (a : PaillierMachineState) : DrawComp ℕ :=
  let N := machineBoundaryModulus a 0
  drawMachineCipher a.shape.t N (halfTurn N a.shape.bit) a.shape.challengeMode

theorem isPPTOn_drawMachineChallenge :
    IsPPTOn encPaillierMachineState encNat (fun a => (drawMachineChallenge a).run) := by
  let e := encPaillierMachineState
  have hs := encPaillierMachineState_shape_polyTime (id' (encIn := e))
  have hN := polyTime_machineBoundaryModulus.comp ((id' (encIn := e)).prod (const 0))
  have ht := encPaillierMachineShape_t_polyTime hs
  have hb := encPaillierMachineShape_bit_polyTime hs
  have hm := encPaillierMachineShape_challengeMode_polyTime hs
  exact isPPTOn_drawMachineCipher.preprocess (ht.prod (hN.prod ((halfTurn_polyTime hN hb).prod hm)))

theorem drawMachineChallenge_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) :
    drawMachineChallenge ⟨paillierMachineShape P v L b s, N, table⟩ =
      let M := readModulusTable table.1 table.2 (paillierModulusPlace P s) N (.boundary 0)
      paillierCipherRule P s (fun _ m => pure m) .challenge M (halfTurn M b) := by
  unfold drawMachineChallenge
  rw [machineBoundaryModulus_eq]
  exact drawMachineCipher_eq P s .challenge _ _

/-- The boundary exponent used for the encrypted key bits. -/
def machineKeyExponent (a : PaillierMachineState) (i : ℕ) : ℕ :=
  exponentFromFactors 1 (factorsAtCode a.factors (false, i, 0))

/-- The mode at a key-bit slot in the supplied advice. -/
def machineKeyMode (a : PaillierMachineState) (i j : ℕ) : PaillierCipherMode :=
  (a.shape.keyModes.getD i []).getD j (false, false)

/-- Encrypt the successive bits of the boundary decryption exponent for the next modulus. -/
noncomputable def drawMachineKeyBits (a : PaillierMachineState) (i : ℕ) : DrawComp (List ℕ) :=
  let N := machineInnerModulus a i 0
  let e := machineKeyExponent a i
  (List.range (4 * a.shape.t)).mapM fun j =>
    drawMachineCipher a.shape.t N (halfTurn N (e.testBit j)) (machineKeyMode a i j)

private theorem machineKeyExponent_polyTime :
    ComputableInPolyTime (fun p : PaillierMachineLayer => machineKeyExponent p.1 p.2)
      encPaillierMachineLayer encNat := by
  let e := encPaillierMachineLayer
  have hArg : ComputableInPolyTime
      (fun p : PaillierMachineLayer => (p.1.factors, (false, p.2, 0))) e
      (encProd encKeyGenFactorTables encPaillierPlaceCode) := by
    polytime [e, encPaillierMachineLayer, encPaillierPlaceCode]
  exact polyTime_exponentFromFactors.comp ((const 1).prod (polyTime_factorsAtCode.comp hArg))

private theorem machineKeyMode_polyTime :
    ComputableInPolyTime (fun p : PaillierMachineTransitionSite => machineKeyMode p.1.1 p.1.2 p.2)
      encPaillierMachineTransitionSite encPaillierCipherMode := by
  let em := encList encPaillierCipherMode
  have hLayer := fst encPaillierMachineLayer encNat
  have hModes := encPaillierMachineShape_keyModes_polyTime (encPaillierMachineState_shape_polyTime hLayer.fst')
  have hRow := listGetD_binary (encA := em) [] hModes hLayer.snd'
  exact listGetD_binary (encA := encPaillierCipherMode) (false, false) hRow (snd encPaillierMachineLayer encNat)

theorem isPPTOn_drawMachineKeyBits :
    IsPPTOn encPaillierMachineLayer (encList encNat)
      (fun p : PaillierMachineLayer => (drawMachineKeyBits p.1 p.2).run) := by
  let el := encPaillierMachineLayer
  have hIndex := snd el encNat
  have hLayer := fst el encNat
  have hs := encPaillierMachineState_shape_polyTime (fst encPaillierMachineState encNat)
  have ht := encPaillierMachineShape_t_polyTime hs
  have hN := polyTime_machineInnerModulus.comp ((id' (encIn := el)).prod (const 0))
  have hb := binary_testBit_binary (machineKeyExponent_polyTime.comp hLayer) hIndex
  have hm := halfTurn_polyTime (hN.comp hLayer) hb
  have hDraw := isPPTOn_drawMachineCipher.preprocess
    ((ht.comp hLayer).prod ((hN.comp hLayer).prod (hm.prod machineKeyMode_polyTime)))
  have h := IsPPTOn.mapMWith
    (program := fun (p : PaillierMachineLayer) j =>
      let N := machineInnerModulus p.1 p.2 0
      let bit := (machineKeyExponent p.1 p.2).testBit j
      (drawMachineCipher p.1.shape.t N (halfTurn N bit) (machineKeyMode p.1 p.2 j)).run)
    hDraw (range_binary.comp (unary_mul' (const 4) ht))
  exact h.congr fun p => by
    simp only [drawMachineKeyBits, drawRun_mapM, Function.comp_apply]

private theorem machineKeyMode_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) {i j : ℕ} (hi : i < L) (hj : j < 4 * P.t) :
    machineKeyMode ⟨paillierMachineShape P v L b s, N, table⟩ i j = paillierCipherMode P s (.keyBit i j) := by
  let modes := fun i => (List.range (4 * P.t)).map fun j => paillierCipherMode P s (.keyBit i j)
  change ((((List.range L).map modes).getD i []).getD j (false, false)) = _
  have hi' : i < ((List.range L).map modes).length := by simpa using hi
  have hrow : ((List.range L).map modes).getD i [] = modes i := by
    rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range]
  have hj' : j < (modes i).length := by simpa [modes] using hj
  rw [hrow, List.getD_eq_getElem _ _ hj']
  simp [modes]

theorem drawMachineKeyBits_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (table : KeyGenFactorTables) {i : ℕ} (hi : i < L)
    (hExp : exponentFromFactors 1 (rawFactorsAt table (.boundary i)) =
      decExpOne (rawTableModulus table.1 table.2 (.boundary i))) :
    drawMachineKeyBits ⟨paillierMachineShape P v L b s, N, table⟩ i =
      drawBodyKeyBits P i (readModulusTable table.1 table.2 (paillierModulusPlace P s) N
        (transitionModulusPlace P i 0))
        (decExpOne (rawTableModulus table.1 table.2 (.boundary i))).testBit
        (paillierCipherRule P s (fun _ m => pure m)) := by
  have he : machineKeyExponent ⟨paillierMachineShape P v L b s, N, table⟩ i =
      decExpOne (rawTableModulus table.1 table.2 (.boundary i)) := hExp
  simp only [drawMachineKeyBits, drawBodyKeyBits, he, machineInnerModulus_eq]
  change (List.range (4 * P.t)).mapM _ = _
  refine listMapM_congr _ fun j hj => ?_
  rw [machineKeyMode_eq P v L b s N table hi (List.mem_range.mp hj)]
  exact drawMachineCipher_eq P s (.keyBit i j) _ _

end LevelledHE.Lib.SecurityAlt

end
