module

public import LevelledHE.Statements.lem_rep
public import LevelledHE.Lib.Decoder.Arithmetic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The representative search excludes at most one offset per CRT prime. -/

@[expose] public section

namespace LevelledHE

private theorem representativeSearch_spec {π : TransitionParams} (hπ : π.Admissible)
    {N : ℕ} (hN : IsModulus π.t N) (c : ℕ) :
    let search := representativeSearch π.P N c
    let h := representativeOffset π.P N c
    search.1 = some h ∧ h ≤ π.K ∧ search.2 ≤ π.K * (π.K + 1) ∧
      (∀ P ∈ π.P, ¬ P ∣ representative π.P N c) ∧
      (∀ h' < h, ∃ P ∈ π.P, P ∣ c + h' * N ^ 2) := by
  have hNdvd (P : ℕ) (hP : P ∈ π.P) : ¬ P ∣ N := by
    have hsmall := (hπ.le_Kstar P hP).trans_lt hπ.Kstar_lt
    have hprime := hπ.prime_P P hP
    obtain ⟨p, q, hp, hq, _, hpl, _, hql, _, rfl⟩ := hN
    intro hd
    rcases hprime.dvd_mul.mp hd with hd | hd
    · rcases (Nat.dvd_prime hp).mp hd with heq | heq
      · exact hprime.ne_one heq
      · exact hsmall.not_ge (heq.symm ▸ hpl)
    · rcases (Nat.dvd_prime hq).mp hd with heq | heq
      · exact hprime.ne_one heq
      · exact hsmall.not_ge (heq.symm ▸ hql)
  have hex : ∃ a ∈ Finset.range (π.K + 1), ∀ P ∈ π.P, ¬ P ∣ c + a * N ^ 2 := by
    by_contra! h
    let exclude (a : ℕ) : ℕ :=
      if ha : a ∈ Finset.range (π.K + 1) then (h a ha).choose else 0
    have hchoose (a : ℕ) (ha : a ∈ Finset.range (π.K + 1)) :
        exclude a ∈ π.P ∧ exclude a ∣ c + a * N ^ 2 := by
      simpa only [exclude, dite_eq_left ha] using (h a ha).choose_spec
    obtain ⟨a, ha, b, hb, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show π.P.card < (Finset.range (π.K + 1)).card by
          simpa only [Finset.card_range, TransitionParams.K] using Nat.lt_succ_self π.K)
        (f := exclude) (fun a ha => (hchoose a ha).1)
    let P := exclude a
    have hP : P ∈ π.P := (hchoose a ha).1
    let : Fact P.Prime := ⟨hπ.prime_P P hP⟩
    have hnonzero : (N : ZMod P) ^ 2 ≠ 0 :=
      pow_ne_zero _ fun hz => hNdvd P hP ((ZMod.natCast_eq_zero_iff N P).mp hz)
    have hza : (c : ZMod P) + (a : ZMod P) * (N : ZMod P) ^ 2 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (c + a * N ^ 2) P).mpr (hchoose a ha).2
    have hzb : (c : ZMod P) + (b : ZMod P) * (N : ZMod P) ^ 2 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (c + b * N ^ 2) P).mpr
        (heq.symm ▸ (hchoose b hb).2)
    have hcast : (a : ZMod P) = (b : ZMod P) :=
      mul_right_cancel₀ hnonzero (add_left_cancel (hza.trans hzb.symm))
    apply hne
    have hle (i : ℕ) (hi : i ∈ Finset.range (π.K + 1)) : i < P :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt (hπ.K_lt_P P hP)
    simpa only [ZMod.val_natCast_of_lt (hle a ha), ZMod.val_natCast_of_lt (hle b hb)]
      using congrArg ZMod.val hcast
  let good (a : ℕ) : Bool := decide (∀ P ∈ π.P, ¬ P ∣ c + a * N ^ 2)
  let candidates := List.range (π.K + 1)
  let h := candidates.findIdx good
  have hlt : h < candidates.length := by
    obtain ⟨a, ha, hgood⟩ := hex
    exact List.findIdx_lt_length_of_exists ⟨a, List.mem_range.mpr (Finset.mem_range.mp ha),
      decide_eq_true hgood⟩
  have hrange : h < π.K + 1 := by simpa only [candidates, List.length_range] using hlt
  have hsearch : representativeSearch π.P N c =
      (some h, π.K * min (h + 1) (π.K + 1)) := by
    change (if h < π.K + 1 then some h else none, π.K * min (h + 1) (π.K + 1)) = _
    rw [ite_eq_left hrange]
  have hoffset : representativeOffset π.P N c = h := by
    rw [representativeOffset, hsearch]
    rfl
  dsimp only
  rw [hsearch, hoffset]
  refine ⟨rfl, Nat.lt_succ_iff.mp hrange, Nat.mul_le_mul_left _ (min_le_right ..), ?_, ?_⟩
  · have hg := List.findIdx_getElem (xs := candidates) (p := good) (w := hlt)
    have hselected : candidates[h] = h := List.getElem_range _
    rw [hselected] at hg
    simpa only [good, decide_eq_true_eq, representative, hoffset] using hg
  · intro h' hh'
    have hg := List.not_of_lt_findIdx (xs := candidates) (p := good) hh'
    have hselected : candidates[h'] = h' := List.getElem_range _
    rw [hselected] at hg
    simpa [good, decide_eq_false_iff_not, not_forall] using hg

theorem lem_rep : Statements.lem_rep := by
  intro π hπ N hN c hc
  have hchoice (i : Fin (4 * π.t)) := representativeSearch_spec hπ hN (c i)
  have hbound (i : Fin (4 * π.t)) :
      1 ≤ representative π.P N (c i) ∧ representative π.P N (c i) < (π.K + 1) * N ^ 2 ∧
        (representative π.P N (c i) : ZMod (N ^ 2)) = (c i : ZMod (N ^ 2)) := by
    unfold representative
    refine ⟨(hc i).1.trans_le (Nat.le_add_right ..), ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_of_lt_of_le (hc i).2.1 (Nat.mul_le_mul_right _ (hchoice i).2.1)
        |>.trans_eq (Nat.add_comm ..)
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  refine ⟨hchoice, hbound, ?_⟩
  intro x
  let factor (i : Fin (4 * π.t)) := if x i then representative π.P N (c i) else 1
  have hfactor (i : Fin (4 * π.t)) : 0 < factor i := by
    cases hi : x i
    · simp [factor, hi]
    · simpa [factor, hi, Nat.succ_le_iff] using (hbound i).1
  change 0 < (∏ i, factor i) ∧ (∏ i, factor i) < π.Q ∧
    ((∏ i, factor i : ℕ) : ZMod (N ^ 2)) = (∏ i, if x i then (c i : ZMod (N ^ 2)) else 1) ∧
    ∀ P ∈ π.P, ¬ P ∣ ∏ i, factor i
  refine ⟨Finset.prod_pos (fun i _ => hfactor i), ?_, ?_, ?_⟩
  · have hK : π.K + 1 ≤ π.Kstar + 1 := by
      obtain ⟨P, hP⟩ := hπ.nonempty_P
      exact Nat.succ_le_succ ((hπ.K_lt_P P hP).le.trans (hπ.le_Kstar P hP))
    have hcapacity : (π.K + 1) * N ^ 2 ≤
        2 ^ (4 * π.t + Nat.clog 2 (π.Kstar + 1)) := by
      rw [pow_add, mul_comm (2 ^ (4 * π.t))]
      exact Nat.mul_le_mul (hK.trans (Nat.le_pow_clog (by decide) _))
        (Lib.Decoder.modulus_sq_lt_two_pow (by have := hπ.t_ge; omega) hN).le
    have hlt (i : Fin (4 * π.t)) :
        factor i < 2 ^ (4 * π.t + Nat.clog 2 (π.Kstar + 1)) := by
      cases hi : x i
      · have ht := hπ.t_ge
        simpa [factor, hi] using
          Nat.one_lt_two_pow (n := 4 * π.t + Nat.clog 2 (π.Kstar + 1)) (by omega)
      · simpa only [factor, hi, ite_true] using (hbound i).2.1.trans_le hcapacity
    have hup : (∏ i, factor i) ≤ TransitionParams.crtProductBound π.t π.Kstar := by
      unfold TransitionParams.crtProductBound
      rw [Nat.mul_comm (4 * π.t), pow_mul]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_pow_card Finset.univ factor _ (fun i _ => (hlt i).le)
    exact hup.trans_lt hπ.Q_gt
  · rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : x i
    · simp [factor, hi]
    · simp [factor, hi, (hbound i).2.2]
  · intro P hP hd
    let : Fact P.Prime := ⟨hπ.prime_P P hP⟩
    have hzero := (ZMod.natCast_eq_zero_iff (∏ i, factor i) P).mpr hd
    rw [Nat.cast_prod] at hzero
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    cases hxi : x i
    · simp [factor, hxi] at hi
    · exact (hchoice i).2.2.2.1 P hP
        ((ZMod.natCast_eq_zero_iff _ P).mp (by simpa [factor, hxi] using hi))

end LevelledHE

end
