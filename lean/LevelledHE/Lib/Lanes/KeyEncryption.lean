module

public import LevelledHE.Statements.lem_paillier
public import LevelledHE.Statements.lem_samplers
public import LevelledHE.Sanity.Levelled
public import LevelledHE.Lib.Lanes.Traversal
import LevelledHE.Lib.Paillier.Phase
import LevelledHE.Sanity.Paillier

/-! Support properties for the capped encryptions used in KeyGen and Enc. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Probability

/-- A modulus is positive. -/
theorem modulus_pos {t N : ℕ} (h : IsModulus t N) : 0 < N := by
  obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := h
  exact Nat.mul_pos hp.pos hq.pos

/-- The initial clean-bit error is below the Paillier decoding threshold. -/
theorem initial_error_lt_quarter {t : ℕ} (ht : 64 ≤ t) :
    (1 : ℝ) / (2 * Nstar t) < 1 / 4 := by
  have h : 4 ≤ Nstar t := by
    change (2 : ℕ) ^ 2 ≤ 2 ^ (2 * t - 2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : (4 : ℝ) ≤ Nstar t := by exact_mod_cast h
  have hd : 0 < (2 : ℝ) * Nstar t := by linarith only [hr]
  exact (div_lt_div_iff₀ hd (by norm_num)).2 (by linarith only [hr])

/-- Every supported draw of a ciphertext uses a unit randomizer and returns a residue. -/
theorem mem_drawEncrypt (samplers : Statements.lem_samplers) {t N : ℕ} (ht : 64 ≤ t)
    (hN : IsModulus t N) (m : ℤ) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (DrawComp.run (drawEncrypt t N m))).support) :
    c < N ^ 2 ∧ ∃ ρ : ZMod (N ^ 2), IsUnit ρ ∧ (c : ZMod (N ^ 2)) = encrypt N m ρ := by
  have hNpos := modulus_pos hN
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hNpos.ne'⟩
  rw [eval_run_eq_evalWith, drawEncrypt, OracleComp.evalWith_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨ρ, hρ, hc⟩ := hc
  simp only [OracleComp.evalWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
  subst c
  rw [← eval_run_eq_evalWith] at hρ
  have hunit := ((samplers.2.1 t N ht hN).2.2.1 ρ hρ).2
  exact ⟨ZMod.val_lt _, ρ, hunit, ZMod.natCast_zmod_val _⟩

/-- A supported clean ciphertext encrypts and decodes to its requested bit. -/
theorem mem_drawCleanBit (samplers : Statements.lem_samplers) (paillier : Statements.lem_paillier)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (b : Bool) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (DrawComp.run (drawCleanBit t N b))).support) :
    c < N ^ 2 ∧ EncryptsBit N (c : ZMod (N ^ 2)) b (1 / (2 * Nstar t)) ∧ decodedBit N c = b := by
  obtain ⟨hlt, ρ, hunit, hcEq⟩ := mem_drawEncrypt samplers ht hN (if b then ((N / 2 : ℕ) : ℤ) else 0) hc
  change (c : ZMod (N ^ 2)) = cleanBitEncrypt N b ρ at hcEq
  have ht' : 3 ≤ t := (by decide : 3 ≤ 64).trans ht
  have hp := paillier t N ht' hN
  obtain ⟨hNgt, hNodd⟩ := Paillier.one_lt_and_odd_of_isModulus ht' hN
  let _ : NeZero N := ⟨by omega⟩
  have hstar := (Sanity.Paillier.nstar_le_of_isModulus (by omega) hN).1
  obtain ⟨hclean, _, herr⟩ := Paillier.cleanBitEncrypt_phase hNgt hNodd hp.1 hstar b ρ hunit
  have henc : EncryptsBit N (c : ZMod (N ^ 2)) b (1 / (2 * Nstar t)) :=
    ⟨hcEq ▸ hclean.1, (hcEq ▸ hclean.2).trans herr⟩
  exact ⟨hlt, henc, hp.2.2.2.2.2.2.2.2 _ _ _ henc (initial_error_lt_quarter ht)⟩

/-- A supported fresh ciphertext word reads back to a clean encryption of its bit. -/
theorem mem_enc (samplers : Statements.lem_samplers) (paillier : Statements.lem_paillier)
    (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) {N : ℕ}
    (hN : IsModulus (S.prm lam).t N) (b : Bool) {w : List Bool}
    (hw : w ∈ (ProbComp.eval (DrawComp.run (S.enc lam (.modulus N) b))).support) :
    natOfBits w < N ^ 2 ∧
      EncryptsBit N (natOfBits w : ZMod (N ^ 2)) b (1 / (2 * Nstar (S.prm lam).t)) ∧
      decodedBit N (natOfBits w) = b ∧ w.length = 4 * (S.prm lam).t := by
  let t := (S.prm lam).t
  have hNpos := modulus_pos hN
  rw [eval_run_eq_evalWith, LevelledSetup.enc, ite_eq_left ht, ite_eq_right hNpos.ne',
    OracleComp.evalWith_map, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [← eval_run_eq_evalWith] at hc
  have hclean := mem_drawCleanBit samplers paillier (show 64 ≤ t from ht.t_ge) hN b hc
  have hNlt : N ^ 2 < 2 ^ (4 * t) := (paillier t N ((by decide : 3 ≤ 64).trans (show 64 ≤ t from ht.t_ge)) hN).2.2.2.2.1
  rw [Sanity.Levelled.natOfBits_writeBits (hclean.1.trans hNlt)]
  exact ⟨hclean.1, hclean.2.1, hclean.2.2, Sanity.Levelled.length_writeBits _ _⟩

/-- Every encrypted-key-bit draw produces the expected length and encryptions of its bits. -/
theorem mem_drawKeyBits (samplers : Statements.lem_samplers) (paillier : Statements.lem_paillier)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N) (x : ℕ → Bool) {l : List ℕ}
    (hl : l ∈ (ProbComp.eval (DrawComp.run (drawKeyBits t N x))).support) :
    l.length = 4 * t ∧ ∀ i < 4 * t, EncryptsBit N (l.getD i 0 : ZMod (N ^ 2)) (x i) (1 / (2 * Nstar t)) := by
  let o := fun q : SamplerRequest => ProbComp.eval q.sampler.run
  let xs := List.range (4 * t)
  let f := fun i => drawCleanBit t N (x i)
  rw [eval_run_eq_evalWith, drawKeyBits] at hl
  have hlen := length_of_mem_evalWith_mapM o xs f hl
  refine ⟨hlen.trans List.length_range, fun i hi => ?_⟩
  let j : Fin xs.length := ⟨i, List.length_range.symm ▸ hi⟩
  have hc : l.getD j 0 ∈ ((OracleComp.evalWith o (xs.mapM f)).map (fun ys => ys.getD j 0)).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨l, hl, rfl⟩
  rw [evalWith_mapM_getD o xs f 0 j] at hc
  have hj : xs.get j = i := List.getElem_range _
  rw [hj, ← eval_run_eq_evalWith] at hc
  exact (mem_drawCleanBit samplers paillier ht hN (x i) hc).2.1

end LevelledHE.Lib.Lanes

end
