module

public import LevelledHE.Lib.Security.PaillierStepBody
public import LevelledHE.Lib.EfficiencyAlt.KeyGenMachineFactors
public import LevelledHE.Lib.Efficiency.EncryptionMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import LevelledHE.Lib.Efficiency.SamplerComposite
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.EfficiencyAlt.DecMachineInverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Tactic.PolyTime

/-! The capped Paillier simulator's factor tables, exponents, and key-bit draws. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineBase.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM LevelledHE.Lib.Security
open Efficiency EfficiencyAlt
open ComputableInPolyTime

/-- A Boolean indicating an inner modulus, followed by the layer and transition indices. -/
abbrev PaillierPlaceCode := Bool × ℕ × ℕ
abbrev encPaillierPlaceCode : PaillierPlaceCode ↪ List Bool := encProd encBool (encProd encNat encNat)

def paillierPlaceCode : ModulusPlace → PaillierPlaceCode
  | .boundary i => (false, i, 0)
  | .inner i h => (true, i, h)

theorem paillierPlaceCode_injective : Function.Injective paillierPlaceCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [paillierPlaceCode]

/-- Whether the slot emits its plaintext and whether its ciphertext is kept. -/
abbrev PaillierCipherMode := Bool × Bool
abbrev encPaillierCipherMode : PaillierCipherMode ↪ List Bool := encProd encBool encBool

noncomputable def paillierCipherMode (P : SchemeParams) (s loc : PaillierSlot) :
    PaillierCipherMode :=
  (decide (loc = s), decide (loc.index P < s.index P))

/-- Advice for the modulus and key-bit parts of the simulator. -/
structure PaillierMachineShape where
  t : ℕ
  v : ℕ
  layers : ℕ
  gamma : ℕ
  Q : ℕ
  bit : Bool
  place : PaillierPlaceCode
  challengeMode : PaillierCipherMode
  keyModes : List (List PaillierCipherMode)
  deriving Inhabited

enc_structure encPaillierMachineShape : PaillierMachineShape where
  t : encUnary,
  v : encUnary,
  layers : encUnary,
  gamma : encUnary,
  Q : encNat,
  bit : encBool,
  place : encPaillierPlaceCode,
  challengeMode : encPaillierCipherMode,
  keyModes : (encList (encList encPaillierCipherMode))

noncomputable def paillierMachineShape (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) :
    PaillierMachineShape :=
  ⟨P.t, v, L, P.Gamma, P.toTransitionParams.Q, b, paillierPlaceCode (paillierModulusPlace P s),
    paillierCipherMode P s .challenge, (List.range L).map fun i =>
      (List.range (4 * P.t)).map fun j => paillierCipherMode P s (.keyBit i j)⟩

/-- A modulus in the input layer or its following boundary. -/
def transitionPlaceCode (gamma i h : ℕ) : PaillierPlaceCode :=
  if h < gamma then (true, i, h) else (false, i + 1, 0)

theorem transitionPlaceCode_eq (P : SchemeParams) (i h : ℕ) :
    transitionPlaceCode P.Gamma i h = paillierPlaceCode (transitionModulusPlace P i h) := by
  unfold transitionPlaceCode transitionModulusPlace
  split <;> rfl

theorem polyTime_transitionPlaceCode :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => transitionPlaceCode p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encPaillierPlaceCode := by
  polytime [transitionPlaceCode, encPaillierPlaceCode]

/-- Read factors indexed by an encoded physical place. -/
def factorsAtCode (table : KeyGenFactorTables) (p : PaillierPlaceCode) : KeyGenFactors :=
  if p.1 then (table.2.getD p.2.1 []).getD p.2.2 (0, 0) else table.1.getD p.2.1 (0, 0)

theorem factorsAtCode_eq (table : KeyGenFactorTables) (place : ModulusPlace) :
    factorsAtCode table (paillierPlaceCode place) =
      match place with
      | .boundary i => table.1.getD i (0, 0)
      | .inner i h => (table.2.getD i []).getD h (0, 0) := by
  cases place <;> rfl

theorem polyTime_factorsAtCode :
    ComputableInPolyTime (fun a : KeyGenFactorTables × PaillierPlaceCode => factorsAtCode a.1 a.2)
      (encProd encKeyGenFactorTables encPaillierPlaceCode) encKeyGenFactors := by
  let ei := encProd encKeyGenFactorTables encPaillierPlaceCode
  have ht : ComputableInPolyTime (fun a : KeyGenFactorTables × PaillierPlaceCode => a.1)
      ei encKeyGenFactorTables := fst _ _
  have hi : ComputableInPolyTime (fun a : KeyGenFactorTables × PaillierPlaceCode => a.2.2.1)
      ei encNat := by polytime [ei, encPaillierPlaceCode]
  have hh : ComputableInPolyTime (fun a : KeyGenFactorTables × PaillierPlaceCode => a.2.2.2)
      ei encNat := by polytime [ei, encPaillierPlaceCode]
  have hb := listGetD_binary (encA := encKeyGenFactors) ((0, 0) : KeyGenFactors) ht.fst' hi
  have hr := listGetD_binary (encA := encList encKeyGenFactors) ([] : List KeyGenFactors) ht.snd' hi
  have hin := listGetD_binary (encA := encKeyGenFactors) ((0, 0) : KeyGenFactors) hr hh
  have hm : ComputableInPolyTime (fun a : KeyGenFactorTables × PaillierPlaceCode => a.2.1)
      ei encBool := by polytime [ei, encPaillierPlaceCode]
  exact hm.ite hin hb

def machinePublicModulus (N : ℕ) (table : KeyGenFactorTables)
    (selected place : PaillierPlaceCode) : ℕ :=
  if place = selected then N else modOf (factorsAtCode table place)

theorem machinePublicModulus_eq (N : ℕ) (table : KeyGenFactorTables) (selected place : ModulusPlace) :
    machinePublicModulus N table (paillierPlaceCode selected) (paillierPlaceCode place) =
      readModulusTable table.1 table.2 selected N place := by
  by_cases h : place = selected
  · simp only [h, machinePublicModulus, readModulusTable, eq_self, ite_true]
  · have he : paillierPlaceCode place ≠ paillierPlaceCode selected :=
      fun h' => h (paillierPlaceCode_injective h')
    simp only [machinePublicModulus, readModulusTable, ite_eq_right he, ite_eq_right h, factorsAtCode_eq]
    cases place <;> rfl

abbrev PaillierPublicRead := ℕ × KeyGenFactorTables × PaillierPlaceCode × PaillierPlaceCode
abbrev encPaillierPublicRead : PaillierPublicRead ↪ List Bool :=
  encProd encNat (encProd encKeyGenFactorTables (encProd encPaillierPlaceCode encPaillierPlaceCode))

theorem polyTime_machinePublicModulus :
    ComputableInPolyTime (fun a : PaillierPublicRead =>
      machinePublicModulus a.1 a.2.1 a.2.2.1 a.2.2.2) encPaillierPublicRead encNat := by
  have he := ComputableInPolyTime.beq
    (by polytime [encPaillierPublicRead] : ComputableInPolyTime
      (fun a : PaillierPublicRead => a.2.2.2) encPaillierPublicRead encPaillierPlaceCode)
    (by polytime [encPaillierPublicRead] : ComputableInPolyTime
      (fun a : PaillierPublicRead => a.2.2.1) encPaillierPublicRead encPaillierPlaceCode)
  have hf := polyTime_factorsAtCode.comp
    (by polytime [encPaillierPublicRead] : ComputableInPolyTime
      (fun a : PaillierPublicRead => (a.2.1, a.2.2.2)) encPaillierPublicRead
      (encProd encKeyGenFactorTables encPaillierPlaceCode))
  have hm : ComputableInPolyTime modOf encKeyGenFactors encNat := by polytime [modOf, encKeyGenFactors]
  simpa only [machinePublicModulus, beq_iff_eq, Function.comp_def] using
    he.ite (fst encNat _) (hm.comp hf)

def exponentFromFactors (Q : ℕ) (pq : KeyGenFactors) : ℕ :=
  let N := modOf pq
  let φ := (pq.1 - 1) * (pq.2 - 1)
  φ * ((Q * BinaryGcd.modInv (φ % N) N) % N)

theorem polyTime_exponentFromFactors :
    ComputableInPolyTime (fun a : ℕ × KeyGenFactors => exponentFromFactors a.1 a.2)
      (encProd encNat encKeyGenFactors) encNat := by
  let ei := encProd encNat encKeyGenFactors
  have hN : ComputableInPolyTime (fun a : ℕ × KeyGenFactors => modOf a.2) ei encNat :=
    by polytime [ei, modOf, encKeyGenFactors]
  have hφ : ComputableInPolyTime (fun a : ℕ × KeyGenFactors => (a.2.1 - 1) * (a.2.2 - 1))
      ei encNat := by polytime [ei, encKeyGenFactors]
  exact binary_mul' hφ (binary_mod' (binary_mul' (fst encNat encKeyGenFactors)
    (binary_modInv' (binary_mod' hφ hN) hN)) hN)

theorem exponentFromFactors_eq {pq : KeyGenFactors} (Q : ℕ)
    (h : pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2) :
    exponentFromFactors Q pq = decExp (modOf pq) Q := by
  let N := modOf pq
  let φ := (pq.1 - 1) * (pq.2 - 1)
  have hN : 0 < N := Nat.mul_pos h.1.pos h.2.1.pos
  let _ : NeZero N := ⟨hN.ne'⟩
  have hφ : N.totient = φ := by
    rw [show N = pq.1 * pq.2 from rfl, Nat.totient_mul ((Nat.coprime_primes h.1 h.2.1).2 h.2.2),
      Nat.totient_prime h.1, Nat.totient_prime h.2.1]
  have hInv : (BinaryGcd.modInv (φ % N) N : ZMod N) = ((φ : ZMod N))⁻¹ := by
    rw [modInv_mod_eq_zmod_inv_val φ hN, ZMod.natCast_zmod_val]
  change φ * (Q * BinaryGcd.modInv (φ % N) N % N) = N.totient *
    (((Q : ℤ) : ZMod N) * ((N.totient : ZMod N))⁻¹).val
  rw [hφ, ← hInv, Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast]

theorem exponentFromFactors_zero (Q : ℕ) :
    exponentFromFactors Q (0, 0) = decExp 0 Q := by
  simp [exponentFromFactors, modOf, decExp]

/-- The capped unit draw, real encryption, or the selected plaintext. -/
noncomputable def drawMachineCipher (t N m : ℕ) (mode : PaillierCipherMode) : DrawComp ℕ :=
  if mode.1 then pure m else drawHybridEncrypt mode.2 t N (m : ℤ)

theorem drawMachineCipher_eq (P : SchemeParams) (s loc : PaillierSlot) (N m : ℕ) :
    drawMachineCipher P.t N m (paillierCipherMode P s loc) =
      paillierCipherRule P s (fun _ m => pure m) loc N m := by
  simp only [drawMachineCipher, paillierCipherMode, paillierCipherRule, ordinaryCipherRule, decide_eq_true_eq]

abbrev PaillierMachineCipherInput := ℕ × ℕ × ℕ × PaillierCipherMode
abbrev encPaillierMachineCipherInput : PaillierMachineCipherInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat encPaillierCipherMode))

theorem isPPTOn_drawMachineCipher :
    IsPPTOn encPaillierMachineCipherInput encNat
      (fun p : PaillierMachineCipherInput => (drawMachineCipher p.1 p.2.1 p.2.2.1 p.2.2.2).run) := by
  let ei := encPaillierMachineCipherInput
  have hplain : ComputableInPolyTime (fun p : PaillierMachineCipherInput => p.2.2.1) ei encNat :=
    by polytime [ei, encPaillierMachineCipherInput]
  have ht : ComputableInPolyTime (fun p : PaillierMachineCipherInput => p.1) ei encUnary :=
    by polytime [ei, encPaillierMachineCipherInput]
  have hN : ComputableInPolyTime (fun p : PaillierMachineCipherInput => p.2.1) ei encNat :=
    by polytime [ei, encPaillierMachineCipherInput]
  have he := isPPTOn_drawEncrypt.preprocess (ht.prod (hN.prod (intBin_natCast.comp hplain)))
  have hu := isPPTOn_drawUnit.preprocess (ht.prod hN)
  have hreal : ComputableInPolyTime (fun p : PaillierMachineCipherInput => p.2.2.2.2) ei encBool :=
    by polytime [ei, encPaillierMachineCipherInput, encPaillierCipherMode]
  have hselect : ComputableInPolyTime (fun p : PaillierMachineCipherInput => p.2.2.2.1) ei encBool :=
    by polytime [ei, encPaillierMachineCipherInput, encPaillierCipherMode]
  refine (IsPPTOn.cond hselect hplain.isPPTOn (IsPPTOn.cond hreal he hu)).congr fun p => ?_
  cases hs : p.2.2.2.1 <;> cases hr : p.2.2.2.2 <;>
    simp only [drawMachineCipher, drawHybridEncrypt, Function.comp_def, hs, hr,
      Bool.false_eq_true, ite_false, ite_true, drawRun_pure]

end LevelledHE.Lib.SecurityAlt

end
