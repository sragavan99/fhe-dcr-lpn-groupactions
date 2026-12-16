module

public import LevelledHE.Lib.SecurityFill.PaillierStep
public import LevelledHE.Lib.SecurityAlt.PaillierAdvice
public import LevelledHE.Lib.Security.PaillierFinish
public import LevelledHE.Proofs.lem_admissible
public import LevelledHE.Proofs.lem_param_asymptotics
public import LevelledHE.Lib.Efficiency.FieldBounds
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Turing.MultiTapeTM
open Lib.Security Lib.SecurityAlt Lib.Secure Lib.Efficiency

private noncomputable def paillierAt (P : SchemeParams) (i : ℕ) : PaillierSlot :=
  (slotAt P i).elim id (fun _ => .challenge)

private theorem paillierAt_valid {P : SchemeParams} {L i : ℕ} (hi : i < chainSlots P L) :
    (paillierAt P i).Valid P L := by
  have h := slotAt_valid P L i hi
  cases he : slotAt P i with
  | inl s => rw [he] at h; simpa only [paillierAt, he, Sum.elim_inl, id_eq] using h.1
  | inr s => simp only [paillierAt, he, Sum.elim_inr, PaillierSlot.Valid]

theorem exists_polynomiallyBounded_paillierAdvice_uniform (S : LevelledSetup)
    {εD δ εL : ℝ} (hT : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) :
    ∃ A : ℕ → ℕ, PolynomiallyBounded A ∧ ∀ lam b s,
      s.Valid (S.prm lam) (L lam) →
      (paillierAdvice (S.prm lam) (logLam lam) (L lam) b s).length ≤ A lam := by
  let value lam b s :=
    (encPaillierMachineAdvice (paillierMachineAdvice (S.prm lam) (logLam lam) (L lam) b s)).length
  have hmax (lam : ℕ) (b : Bool) : ∃ i < chainSlots (S.prm lam) (L lam),
      ∀ j < chainSlots (S.prm lam) (L lam), value lam b (paillierAt (S.prm lam) j) ≤
        value lam b (paillierAt (S.prm lam) i) := by
    simpa only [Finset.mem_range] using
      Finset.exists_max_image (Finset.range (chainSlots (S.prm lam) (L lam)))
        (fun j => value lam b (paillierAt (S.prm lam) j))
        ⟨0, Finset.mem_range.mpr (chainSlots_pos _ _)⟩
  choose best hbest hmax using hmax
  let select b lam := paillierAt (S.prm lam) (best lam b)
  have hselect b lam : (select b lam).Valid (S.prm lam) (L lam) := paillierAt_valid (hbest lam b)
  have hfalse : PolynomiallyBounded (fun lam => value lam false (select false lam)) :=
    polynomiallyBounded_paillierMachineAdvice_length lem_samplers lem_admissible
      lem_param_asymptotics S hT L hL false (select false) (hselect false)
  have htrue : PolynomiallyBounded (fun lam => value lam true (select true lam)) :=
    polynomiallyBounded_paillierMachineAdvice_length lem_samplers lem_admissible
      lem_param_asymptotics S hT L hL true (select true) (hselect true)
  let budget lam := chainDrawBudget (S.prm lam) (L lam)
  have hbudget : PolynomiallyBounded budget :=
    chainDrawBudget_polynomiallyBounded lem_admissible lem_param_asymptotics S hT L hL
  have ht := polynomiallyBounded_t S
  let A lam := 2 * (S.prm lam).t + 12 * budget lam +
    value lam false (select false lam) + value lam true (select true lam) + 12
  have hbase := ((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 12).mul hbudget)
  have hA : PolynomiallyBounded A :=
    ((hbase.add hfalse).add htrue).add (PolynomiallyBounded.const 12)
  refine ⟨A, hA, ?_⟩
  intro lam b s hs
  have hval : value lam b s ≤ value lam b (select b lam) := by
    have he : paillierAt (S.prm lam) (s.index (S.prm lam)) = s := by
      simp only [paillierAt, slotAt_paillierIndex _ _ _ hs, Sum.elim_inl, id_eq]
    simpa only [he, select] using hmax lam b (s.index (S.prm lam)) (PaillierSlot.index_lt hs)
  have hlen := length_encPaillierTestAdvice_le (S.prm lam).t s
    (encPaillierMachineAdvice (paillierMachineAdvice (S.prm lam) (logLam lam) (L lam) b s))
    (budget lam) (by
      cases s <;> exact paillierSlot_coordinates_le_chainDrawBudget hs)
  change (paillierAdvice (S.prm lam) (logLam lam) (L lam) b s).length ≤
    2 * (S.prm lam).t + 12 * budget lam + value lam b s + 12 at hlen
  apply hlen.trans
  dsimp only [A]
  cases b <;> omega

theorem length_chainInput (a : ChainInput) :
    (encAdvisedInput a).length = 4 * a.1.1 + 2 * a.1.2.length + a.2.length + 3 := by
  simp only [encAdvisedInput, encAdvisedInputWith, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply]
  omega

theorem length_modulusEncoding {t N : ℕ} (hN : IsModulus t N) : (encNat N).length ≤ 2 * t := by
  obtain ⟨p, q, hp, hq, hne, hpl, hpu, hql, hqu, rfl⟩ := hN
  rw [length_encNat_eq_size, Nat.size_le, pow_mul, pow_two, mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_lt hpu hqu

end LevelledHE.Lib.SecurityFill

end
