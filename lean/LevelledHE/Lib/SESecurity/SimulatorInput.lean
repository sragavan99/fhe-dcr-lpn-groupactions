module

public import LevelledHE.Lib.SESecurity.Advantage
public import LevelledHE.Lib.SESecurity.Modular
public import LevelledHE.Lib.SECycle.FactoringLaw

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE

/-- The five decoded fields on either DDH support are the actual residues from the sample. -/
theorem exists_seddhInput_of_support {P : PrimeSampler} {tOf : ℕ → ℕ} {ell : ℕ}
    (ht : tOf ell ∈ P.lengths) {word : List Bool}
    (hw : word ∈ (seddhReal P tOf ell).support ∪ (seddhRandom P tOf ell).support) :
    ∃ N g h A B : ℕ, IsModulus (tOf ell) N ∧ g < N ^ 2 ∧ h < N ^ 2 ∧ A < N ^ 2 ∧ B < N ^ 2 ∧
      word = encSEDDHInput (tOf ell) (N, g, h, A, B) := by
  have hPair (z : Bool) :
      (if z then seddhRandom P tOf ell else seddhReal P tOf ell) =
        (seddhSetup P tOf ell).bind fun (N, g, x) =>
          (if z then seddhRandomPair N g else seddhRealPair N g x).map fun (A, B) =>
            encSEDDHInput (tOf ell) (N, g, publicPower N g x, A, B) := by cases z <;> rfl
  obtain ⟨z, hz⟩ : ∃ z : Bool, word ∈ (if z then seddhRandom P tOf ell else seddhReal P tOf ell).support :=
    hw.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  rw [hPair, PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨N, g, x⟩, hs, hword⟩ := hz
  rw [PMF.mem_support_map_iff] at hword
  obtain ⟨⟨A, B⟩, hAB, rfl⟩ := hword
  obtain ⟨hN, gamma, rfl⟩ := SECycle.seddhSetup_support ht hs
  let g := baseFromSeed N (gamma : ZMod (N ^ 2)).val
  have hNpos := pos_of_isModulus hN
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hNpos.ne'⟩
  refine ⟨N, g, publicPower N g x, A, B, hN, ZMod.val_lt _, ZMod.val_lt _, ?_, ?_, rfl⟩
  · cases z
    · simp only [Bool.false_eq_true, ite_false, seddhRealPair, PMF.mem_support_map_iff] at hAB
      obtain ⟨r, _, he⟩ := hAB
      rw [← (show _ = A from congrArg Prod.fst he)]
      exact ZMod.val_lt _
    · simp only [ite_true, seddhRandomPair, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hAB
      obtain ⟨r, _, s, _, a, _, he⟩ := hAB
      rw [← (show _ = A from congrArg Prod.fst he)]
      exact ZMod.val_lt _
  · cases z
    · simp only [Bool.false_eq_true, ite_false, seddhRealPair, PMF.mem_support_map_iff] at hAB
      obtain ⟨r, _, he⟩ := hAB
      rw [← (show _ = B from congrArg Prod.snd he)]
      exact ZMod.val_lt _
    · simp only [ite_true, seddhRandomPair, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hAB
      obtain ⟨r, _, s, _, a, _, he⟩ := hAB
      rw [← (show _ = B from congrArg Prod.snd he)]
      exact ZMod.val_lt _

/-- The numerical value of the indicated word field in the DDH encoding. -/
def ddhField (t : ℕ) (word : List Bool) (i : Fin 5) : ℕ :=
  natOfBits ((word.drop (i.val * (4 * t))).take (4 * t))

theorem ddhField_eq (t : ℕ) (N g h A B : ℕ) (i : Fin 5)
    (hN : N < 2 ^ (4 * t)) (hg : g < 2 ^ (4 * t)) (hh : h < 2 ^ (4 * t))
    (hA : A < 2 ^ (4 * t)) (hB : B < 2 ^ (4 * t)) :
    ddhField t (encSEDDHInput t (N, g, h, A, B)) i = (![N,g,h,A,B] : Fin 5 → ℕ) i := by
  let w := 4 * t
  have hDrop (a : ℕ) (i : ℕ) (xs : List Bool) :
      (writeBits w a ++ xs).drop ((i + 1) * w) = xs.drop (i * w) := by
    rw [Nat.succ_mul, Nat.add_comm (i * w), ← List.drop_drop,
      List.drop_left' (Sanity.Levelled.length_writeBits _ _)]
  have hHead (a : ℕ) (xs : List Bool) (ha : a < 2 ^ w) :
      natOfBits ((writeBits w a ++ xs).take w) = a := by
    rw [List.take_left' (Sanity.Levelled.length_writeBits _ _), Sanity.Levelled.natOfBits_writeBits ha]
  have hLast : natOfBits ((writeBits w B).take w) = B := by
    rw [List.take_of_length_le (Sanity.Levelled.length_writeBits _ _).le,
      Sanity.Levelled.natOfBits_writeBits hB]
  fin_cases i <;> simp only [ddhField, encSEDDHInput, List.append_assoc]
  all_goals
    repeat rw [hDrop]
    simp only [Nat.zero_mul, List.drop_zero]
    first | exact hHead N _ hN | exact hHead g _ hg | exact hHead h _ hh | exact hHead A _ hA | exact hLast

/-- All five fields fit their canonical width on both DDH supports, and the first
field names a legitimate common modulus. -/
theorem ddhFields_bounds {P : PrimeSampler} {tOf : ℕ → ℕ} {ell : ℕ}
    (ht : tOf ell ∈ P.lengths) {word : List Bool}
    (hw : word ∈ (seddhReal P tOf ell).support ∪ (seddhRandom P tOf ell).support) :
    let t := tOf ell
    let N := ddhField t word 0
    IsModulus t N ∧ (∀ i : Fin 5, ddhField t word i < 2 ^ (4 * t)) ∧
      ∀ i : Fin 5, i ≠ 0 → ddhField t word i < N ^ 2 := by
  obtain ⟨N, g, h, A, B, hN, hg, hh, hA, hB, rfl⟩ := exists_seddhInput_of_support ht hw
  have hN2 := SECycle.modulus_squared_lt_word_bound hN
  have hNw := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hN2
  have hRead (i : Fin 5) := ddhField_eq _ _ _ _ _ _ i hNw (hg.trans hN2) (hh.trans hN2)
    (hA.trans hN2) (hB.trans hN2)
  dsimp only
  simp only [hRead, Matrix.cons_val_zero]
  refine ⟨hN, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i
    exacts [hNw, hg.trans hN2, hh.trans hN2, hA.trans hN2, hB.trans hN2]
  · fin_cases i
    · contradiction
    exacts [hg, hh, hA, hB]

end LevelledHE.Lib.SESecurity

end
