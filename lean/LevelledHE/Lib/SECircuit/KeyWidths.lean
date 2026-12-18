module

public import LevelledHE.Lib.SECircuit.ParamTable
public import LevelledHE.Lib.SELevelled.KeyData
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.SEClosed.Codecs
import LevelledHE.Sanity.Levelled
import LevelledHE.Lib.Params.Growth
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.List.Counting

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Probability

private theorem keyGen_support_cases (P : SE.PrimeSampler) (lam L : ℕ)
    {keys : SE.LevelledKeys} (h : keys ∈ (ProbComp.eval (SE.keyGen P lam L)).support) :
    keys = .clear ∨ keys = .dummy ∨
      ∃ data : SE.LevelledKeyData, data.WellFormed P lam L ∧ keys = data.words (SE.params lam) := by
  by_cases ht : SE.SetupTests lam
  · simp only [SE.keyGen, SE.paramsTestsPass, decide_eq_true ht, ite_true,
      ProbComp.eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    cases o with
    | none => exact Or.inr (Or.inl rfl)
    | some data => exact Or.inr (Or.inr ⟨data, ⟨ht, ho⟩, rfl⟩)
  · simp only [SE.keyGen, SE.paramsTestsPass, decide_eq_false ht, Bool.false_eq_true,
      ite_false, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact Or.inl h

/-- Generated public and secret words have bounded widths in every depth and key branch. -/
theorem levelledKey_words_length (P : SE.PrimeSampler) (lam L : ℕ)
    {keys : SE.LevelledKeys} (h : keys ∈ (ProbComp.eval (SE.keyGen P lam L)).support) :
    keys.pk.length ≤ 1 + 12 * (SE.params lam).t ∧
      keys.sk.length ≤ 1 + 4 * (SE.params lam).t + (SE.params lam).ell := by
  rcases keyGen_support_cases P lam L h with rfl | rfl | ⟨data, _, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.le_add_right 1 _, (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)⟩
  · simp only [SE.LevelledKeyData.words, SE.publicKeyWord, SE.publicResiduesWord,
      SE.secretKeyWord, List.length_cons, List.length_append, Sanity.Levelled.length_writeBits]
    constructor <;> omega

private theorem evalKeyWord_length (p : SE.SchemeParams) (L : ℕ) (key : SE.EvalKey)
    (hL : key.L = L) (hp : key.powers.length = p.M L)
    (hrows : key.transitions.length = p.M L - 1)
    (hr : ∀ j < p.M L - 1, (key.transitions.getD j []).length = p.J) :
    (SE.evalKeyWord p.t key).length = SE.evalKeyWidth p L := by
  have hpw : (key.powers.flatMap (writeBits (4 * p.t))).length = key.powers.length * (4 * p.t) :=
    List.length_flatMap_of_forall_length_eq (fun _ _ => Sanity.Levelled.length_writeBits _ _)
  have hrowlen : key.transitions.flatten.length = key.transitions.length * p.J := by
    rw [← List.flatMap_id]
    apply List.length_flatMap_of_forall_length_eq
    intro row hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    simpa only [id_eq, List.getD_eq_getElem _ _ hj] using hr j (hrows ▸ hj)
  simp only [SE.evalKeyWord, SE.evalKeyWidth, List.length_append, List.length_singleton,
    List.length_replicate, Sanity.Levelled.length_writeBits, SEClosed.length_flatMap_pairWord,
    hpw, hrowlen, hL, hp, hrows]
  ring

/-- The evaluation-key width is linear in the advertised depth. The dictionary budget
bounds every row even though the total parameter machine computes the binary count
at all unary scales. This uses Part I's width argument with SE's unary depth header. -/
theorem levelledEvalKey_length :
    ∃ q : Polynomial ℕ, ∀ (P : SE.PrimeSampler) (lam L : ℕ), ∀ keys ∈
      (ProbComp.eval (SE.keyGen P lam L)).support, keys.evk.length ≤ (L + 1) * q.eval lam := by
  obtain ⟨m, hm⟩ := parameterMagnitudes_bounded
  let u := m.comp (Polynomial.X + 1)
  let j := Polynomial.C 2 * (Polynomial.X + Polynomial.C 2)
  let q := Polynomial.C 2 + Polynomial.C 8 * u +
    (Polynomial.C 4 * u) * (u + 1) + (Polynomial.C 8 * u) * (u + 1) * j
  refine ⟨q + 1, fun P lam L keys hk => ?_⟩
  have hq : q.eval lam ≤ (q + 1).eval lam := by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
  rcases keyGen_support_cases P lam L hk with rfl | rfl | ⟨data, hd, rfl⟩
  · exact Nat.zero_le _
  · have h₁ : 1 ≤ (q + 1).eval lam := by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega
    exact h₁.trans (Nat.le_mul_of_pos_left _ (by omega))
  · let p := SE.params lam
    let b := u.eval lam
    let d := j.eval lam
    have hb : m.eval (logLam lam) ≤ b := by
      simp only [b, u, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact m.monotone_eval (Efficiency.logLam_le_succ lam)
    have hn := (hm (logLam lam)).1
    have ht : p.t ≤ b := (hn p.t (List.Mem.head _)).trans hb
    have hΓ : p.Gamma ≤ b := by
      apply (hn p.Gamma ?_).trans hb
      change p.Gamma ∈ paramMagnitudes p
      unfold paramMagnitudes
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))))))))
    have hJ : p.J ≤ d := by
      simp only [d, j, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact hd.1.dictionary_budget.trans (Lib.Params.pow_clog_le_two_mul (n := lam + 2) (by omega))
    have hM : p.M L ≤ (L + 1) * (b + 1) := by
      have h := Nat.mul_le_mul_left L (Nat.add_le_add_right hΓ 1)
      simp only [SE.SchemeParams.M, Nat.add_mul, one_mul]
      omega
    have hM' : p.M L - 1 ≤ (L + 1) * (b + 1) := (Nat.sub_le ..).trans hM
    have hLens := SELevelled.key_data_facts hd
    have hp : data.ek.powers.length = p.M L := by
      rw [hLens.powerList, List.length_map, hLens.exponentLength]
    have hword := evalKeyWord_length p L data.ek hLens.depth hp hLens.rowLength
      (fun j hj => (hLens.rowValid j hj).1)
    change (SE.evalKeyWord p.t data.ek).length ≤ _
    rw [hword]
    apply Nat.le_trans ?_ (Nat.mul_le_mul_left (L + 1) hq)
    have hhead : L + 2 ≤ (L + 1) * 2 := by omega
    have hmod : 8 * p.t ≤ (L + 1) * (8 * b) :=
      (Nat.mul_le_mul_left 8 ht).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hpow : 4 * p.t * p.M L ≤ (4 * b) * ((L + 1) * (b + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hM
    have hrow : 8 * p.t * (p.M L - 1) * p.J ≤ (8 * b) * ((L + 1) * (b + 1)) * d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht) hM') hJ
    change L + 2 + 8 * p.t + 4 * p.t * p.M L + 8 * p.t * (p.M L - 1) * p.J ≤ _
    calc
      _ ≤ (L + 1) * 2 + (L + 1) * (8 * b) + (4 * b) * ((L + 1) * (b + 1)) +
          (8 * b) * ((L + 1) * (b + 1)) * d :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hhead hmod) hpow) hrow
      _ = (L + 1) * q.eval lam := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        change _ = (L + 1) * (2 + 8 * b + 4 * b * (b + 1) + 8 * b * (b + 1) * d)
        ring

end LevelledHE.Lib.SECircuit

end
