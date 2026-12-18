module

public import LevelledHE.Statements.lem_se_slot_bits
public import LevelledHE.Lib.SECircuit.SlotBitBounds
public import LevelledHE.Lib.SECircuit.PairDecoder
public import LevelledHE.Lib.SECircuit.ParamTable

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Turing.MultiTapeTM
open Lib.SECircuit

set_option maxHeartbeats 800000 in
set_option linter.constructorNameAsVariable false in
theorem lem_se_slot_bits : Statements.lem_se_slot_bits := by
  obtain ⟨q, hq⟩ := parameterMagnitudes_bounded
  let r := (q + 1) ^ 2 + Polynomial.C 7 * q + 1
  let d := r * q + Polynomial.C 6 * q + Polynomial.C 2
  let pb := q + (Polynomial.C 2 * d + Polynomial.C 8 * q + Polynomial.C 4) + Polynomial.C 2
  refine ⟨pb, ?_⟩
  intro lam htests p π key hv gate _ coins I hI
  let b := q.eval p.v
  have hpb : pb.eval p.v = b + pointExponent b + 2 := by
    simp only [pb, d, r, pointExponent, decExponent, residueExponent, b, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C]
  obtain ⟨hnums, hr, _⟩ := hq (logLam lam)
  change (∀ n ∈ [p.t, p.ell, p.y, p.Kstar, p.B, p.K, p.T, p.y', p.Rlist.length,
    p.f, p.Lambda, p.Gamma, p.H, p.B0, p.Xi, p.A, p.d, p.nu], n ≤ b) at hnums
  change (∀ r ∈ p.Rlist, r ≤ b ∧ p.W r ≤ b) at hr
  have hbound : SlotBounds π b := by
    refine ⟨hnums p.ell (List.Mem.tail _ (List.Mem.head _)),
      hnums p.T (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))),
      hnums p.K (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), ?_, ?_⟩
    · refine (List.toFinset_card_le p.Rlist).trans (hnums p.Rlist.length ?_)
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    · intro rr
      have hmem : (rr : ℕ) ∈ p.Rlist := List.mem_toFinset.mp rr.2
      exact ⟨(Lib.SEParams.prime_mem_R_atV (logLam lam) rr.2).1.pos, hr rr hmem⟩
  have ht : π.t ≤ b := hnums p.t (List.Mem.head _)
  obtain ⟨hn, hs⟩ := keyModulus_decoder_bounds htests.t_ge hv.modulus
  have hsize : key.pub.N ^ 2 ≤ 2 ^ (4 * b) :=
    hs.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 ht))
  have hN : 0 < key.pub.N := (by decide : 0 < 2).trans_le hn
  let prop (budget : ℕ) :=
    let small : ℚ → Prop := fun x => x.den ∣ 2 * key.pub.N ^ 4 ∧ (encIntBin x.num).length ≤ budget
    small (SE.slotPsi key.pub coins gate (indicatorPoint I)) ∧
      small (SE.slotCoeff key.pub gate coins I) ∧ SE.slotExponent key.pub gate coins I < key.pub.N
  change prop (pb.eval p.v)
  rw [hpb]
  with_reducible exact slotBits hbound key.pub hN hsize gate coins I hI

end LevelledHE

end
