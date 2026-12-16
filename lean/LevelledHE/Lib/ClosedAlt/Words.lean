module

public import LevelledHE.Defs.Closed
public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Statements.lem_samplers
import LevelledHE.Lib.Lanes.EvalOutput
import LevelledHE.Sanity.Closed

/-! The fixed-width representation connects good numerical bundles to produced words. -/

@[expose] public section

namespace LevelledHE.Lib.ClosedAlt

open Cslib Cslib.Probability Lib.Lanes

private theorem length_flatMap_writeBits (k : ℕ) (B : List ℕ) :
    (B.flatMap (writeBits k)).length = k * B.length := by
  induction B with
  | nil => simp
  | cons c B ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      Sanity.Levelled.length_writeBits, ih]
    rw [Nat.mul_succ, Nat.add_comm]

/-- Fixed-width lanes round trip for the accepted bundle lengths. -/
theorem readClosedLanes_writeBits {t ν : ℕ} {B : List ℕ}
    (ht : 0 < t) (hν : 0 < ν) (hlen : B.length = 1 ∨ B.length = ν)
    (hval : ∀ c ∈ B, c < 2 ^ (4 * t)) :
    readClosedLanes t ν (B.flatMap (writeBits (4 * t))) = some B := by
  let k := 4 * t
  let word := B.flatMap (writeBits k)
  have hk : 0 < k := by dsimp [k]; omega
  have hword : word.length = k * B.length := length_flatMap_writeBits _ _
  have hle : B.length ≤ ν := by rcases hlen with h | h <;> omega
  have htake : word.take (k * ν + 1) = word := List.take_of_length_le
    (hword ▸ (Nat.mul_le_mul_left k hle).trans (Nat.le_succ _))
  have hshape : ¬ (k = 0 ∨ ν = 0 ∨ (word.length ≠ k ∧ word.length ≠ k * ν)) := by
    rw [hword]
    rcases hlen with h | h <;> simp [h, hk.ne', hν.ne']
  have hwidth : word.length / k = B.length := by
    rw [hword, Nat.mul_div_cancel_left _ hk]
  unfold readClosedLanes
  change (if k = 0 ∨ ν = 0 ∨ ((word.take (k * ν + 1)).length ≠ k ∧
    (word.take (k * ν + 1)).length ≠ k * ν) then none else some _) = some B
  rw [htake, ite_eq_right hshape, hwidth]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hB
  rw [List.getElem_map, List.getElem_range, Sanity.Levelled.lane_flatMap k B i hB,
    List.getD_eq_getElem _ _ hB, Sanity.Levelled.natOfBits_writeBits (hval _ (List.getElem_mem _))]

/-- The range check retains every bundle whose lanes are valid residues. -/
theorem readClosedBundle_writeBits {t ν N : ℕ} {B : List ℕ}
    (ht : 0 < t) (hν : 0 < ν) (hN : N ^ 2 ≤ 2 ^ (4 * t))
    (hB : ClosedBundleShape ν N B) :
    readClosedBundle t ν N (B.flatMap (writeBits (4 * t))) = some B := by
  have hread := readClosedLanes_writeBits ht hν hB.1 (fun c hc => (hB.2 c hc).trans_le hN)
  have hall : B.all (fun c => decide (c < N ^ 2)) = true :=
    List.all_eq_true.mpr fun c hc => decide_eq_true_eq.mpr (hB.2 c hc)
  simp only [readClosedBundle, hread]
  change (if B.all (fun c => decide (c < N ^ 2)) then some B else none) = some B
  rw [ite_eq_left hall]

/-- Successful decoding proves the shape and preserves the result of the lane parser. -/
theorem readClosedBundle_sound {t ν N : ℕ} {c : List Bool} {B : List ℕ}
    (hread : readClosedBundle t ν N c = some B) :
    ClosedBundleShape ν N B ∧ readClosedLanes t ν c = some B := by
  unfold readClosedBundle at hread
  cases hlanes : readClosedLanes t ν c with
  | none => simp [hlanes] at hread
  | some B' =>
    simp only [hlanes] at hread
    change (if B'.all (fun c => decide (c < N ^ 2)) then some B' else none) = some B at hread
    split at hread
    · rename_i hall
      have he := Option.some.inj hread
      subst B'
      refine ⟨⟨?_, fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)⟩, rfl⟩
      unfold readClosedLanes at hlanes
      let k := 4 * t
      let bits := c.take (k * ν + 1)
      change (if k = 0 ∨ ν = 0 ∨ (bits.length ≠ k ∧ bits.length ≠ k * ν) then none
        else some _) = some B at hlanes
      split at hlanes
      · simp at hlanes
      · rename_i hok
        have he := Option.some.inj hlanes
        rw [← he, List.length_map, List.length_range]
        have hk : 0 < k := by omega
        have hlen : bits.length = k ∨ bits.length = k * ν := by
          tauto
        rcases hlen with hlen | hlen
        · left
          rw [hlen, Nat.div_self hk]
        · right
          rw [hlen, Nat.mul_div_cancel_left _ hk]
    · simp at hread

private theorem goodBundle_singleton (N c : ℕ) (b : Bool)
    (hunit : IsUnit (c : ZMod (N ^ 2))) (hbit : decodedBit N c = b) :
    GoodBundle N [c] b := by
  classical
  simp [goodBundle_iff_filter, hunit, hbit]

/-- Every supported fresh encryption is a good singleton. -/
theorem closedEnc_good (hs : Statements.lem_samplers) (hp : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) {N : ℕ}
    (hN : IsModulus (S.prm lam).t N) (b : Bool) {word : List Bool}
    (hw : word ∈ (ProbComp.eval (DrawComp.run (S.closedEnc lam (.modulus N) b))).support) :
    S.ClosedGood lam (.modulus N) word b := by
  let t := (S.prm lam).t
  let ν := (S.prm lam).nu
  have ht64 : 64 ≤ t := ht.t_ge
  have ht3 : 3 ≤ t := by omega
  have ht0 : 0 < t := by omega
  have hν : 0 < ν := (by decide : 0 < 4096).trans_le (Sanity.Levelled.nu_ge S lam)
  have hNpos := modulus_pos hN
  change word ∈ (ProbComp.eval (DrawComp.run (S.enc lam (.modulus N) b))).support at hw
  rw [eval_run_eq_evalWith, LevelledSetup.enc, ite_eq_left ht, ite_eq_right hNpos.ne',
    OracleComp.evalWith_map, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [← eval_run_eq_evalWith] at hc
  obtain ⟨hc_lt, hc_good, hc_bit⟩ := mem_drawCleanBit hs hp ht64 hN b hc
  refine ⟨fun _ => ⟨N, [c], rfl, ?_, goodBundle_singleton N c b hc_good.1 hc_bit⟩,
    fun hh => (hh ht).elim⟩
  have hwidth := (hp t N ht3 hN).2.2.2.2.1.le
  simpa using (readClosedBundle_writeBits (t := t) (ν := ν) (N := N) (B := [c])
    ht0 hν hwidth ⟨Or.inl rfl, by simpa⟩)

/-- Decrypting a good word with its matching prime factors returns its intended bit. -/
theorem closedDec_eq_of_good (hpai : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : IsModulus (S.prm lam).t (p * q)) {word : List Bool} {b : Bool}
    (hgood : S.ClosedGood lam (.modulus (p * q)) word b) :
    S.closedDec lam (.factors p q) word = b := by
  classical
  obtain ⟨N, B, hN', hread, hB⟩ := hgood.1 ht
  cases hN'
  obtain ⟨⟨hlen, hval⟩, hlanes⟩ := readClosedBundle_sound hread
  have hN0 : p * q ≠ 0 := (Nat.mul_pos hp.pos hq.pos).ne'
  have ht3 : 3 ≤ (S.prm lam).t := (by decide : 3 ≤ 64).trans ht.t_ge
  simp only [LevelledSetup.closedDec, ite_eq_left ht, ite_eq_right hN0, hlanes]
  have hmap : (B.map fun x => if x < (p * q) ^ 2 then laneBit (p * q) (decExpOfFactors p q) x
      else false) = B.map (fun x => laneBit (p * q) (decExpOfFactors p q) x) := by
    exact List.map_congr_left (fun x hx => ite_eq_left (hval x hx))
  rw [hmap]
  let good := fun (x : ℕ) => decide (IsUnit (x : ZMod ((p * q) ^ 2)) ∧ decodedBit (p * q) x = b)
  apply majorityBit_eq_of_filter _ _ good
  · intro x hx
    obtain ⟨_, hb⟩ := decide_eq_true_eq.mp hx
    exact (laneBit_eq_decodedBit hpai ht3 hp hq hpq hN _).trans hb
  · have hcount := (goodBundle_iff_filter (p * q) B b).mp hB
    have hn : 0 < B.length := by
      rcases hlen with h | h
      · omega
      · rw [h]
        exact (by decide : 0 < 4096).trans_le (Sanity.Levelled.nu_ge S lam)
    change 7 * B.length ≤ 8 * (B.filter good).length at hcount
    omega

end LevelledHE.Lib.ClosedAlt

end
