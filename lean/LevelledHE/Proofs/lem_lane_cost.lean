module

public import LevelledHE.Statements.lem_lane_cost
import LevelledHE.Lib.Efficiency.CoinMachines
import LevelledHE.Lib.Efficiency.DrawnSlotTidy
import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.EfficiencyAlt.EvalKeyShape
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import LevelledHE.Lib.EfficiencyAlt.LaneMachineTime
import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Lib.Lanes.KeyEncryption
import LevelledHE.Proofs.lem_admissible
import LevelledHE.Proofs.lem_slot_cost
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.Efficiency Lib.EfficiencyAlt

private abbrev LocalLaneInput := ℕ × EvalKey × Bool × List (List ℕ)
private abbrev encOperands : List (List ℕ) ↪ List Bool := encList (encList encNat)
private abbrev encLocalLaneInput : LocalLaneInput ↪ List Bool :=
  encProd encUnary (encProd encEvalKey (encProd encBool encOperands))

private def localLaneSupported (S : LevelledSetup) (L : ℕ) (a : LocalLaneInput) : Prop :=
  S.Tests a.1 ∧ ∃ ek i,
    i < L ∧ a.2.1 = ek.laneLayer i ∧
    (∃ keys ∈ (ProbComp.eval (S.keyGen a.1 L).run).support, keys.evk = .key ek) ∧
    a.2.2.2.length = (if a.2.2.1 then 2 else 1) ∧
    ∀ B ∈ a.2.2.2, (B.length = 1 ∨ B.length = nuL a.1 L) ∧
      ∀ c ∈ B, c < (ek.boundary.getD i 0) ^ 2

private noncomputable def prepareLocalLane (S : LevelledSetup) (a : LocalLaneInput) : LaneInput :=
  laneInputOf S a.1 a.2.1 0 (if a.2.2.1 then .nand else .ident) a.2.2.2

private theorem prepareLocalLane_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (prepareLocalLane S) encLocalLaneInput encLaneInput := by
  let e := encProd encBool encOperands
  let tail := encProd encEvalKey e
  have hlam := fst encUnary tail
  have htail := snd encUnary tail
  have hek := htail.fst'
  have hargs := htail.snd'
  have ht := (unary_t_at_lambda S htable).comp hlam
  have hg := unary_add' (unary_mul' (const 9) ((unary_pow 3).comp
    ((unary_clog_const 2).comp (unary_mul' (const 64) (unary_add' ht (const 1)))))) (const 1)
  have hb := listGetDWithInput (encEvalKey_boundary_polyTime hek) (const 0) 0
  have htr := listGetDWithInput (encEvalKey_transitions_polyTime hek) (const 0) []
  have hkb := listGetDWithInput (encEvalKey_keyBits_polyTime hek) (const 0) []
  refine (encLaneInput_mk_polyTime hlam ht hg hb htr hkb hargs.fst' hargs.snd').of_enc_eq ?_
  rintro ⟨lam, ek, nand, ops⟩
  cases nand <;> rfl

private theorem prepareLocalLane_supported (S : LevelledSetup) {L : ℕ} {a : LocalLaneInput}
    (ha : localLaneSupported S L a) : LaneSupported S (prepareLocalLane S a) := by
  obtain ⟨lam, key, nand, operands⟩ := a
  obtain ⟨hT, ek, i, hi, rfl, ⟨keys, hk, he⟩, _, _⟩ := ha
  have hA := ((lem_admissible S.alpha S.theta S.delta' lam).2 hT).1
  have ⟨hN, hlen, hform, hchain, hbits⟩ := (keyGen_evalKey_shape S lam L ek keys hT hA hk he).2 i hi
  have hhead : (ek.transitions.getD i []).headD default = (ek.transitions.getD i []).getD 0 default := by
    cases ek.transitions.getD i [] <;> rfl
  simp only [hhead] at hbits
  refine ⟨hT, Lib.Lanes.modulus_pos hN, hlen, hform, ?_, hbits⟩
  intro j hj
  exact hchain j (hlen.symm ▸ hj)

open Cslib.Encoding (length_encProd)

private theorem encLocalLaneInput_length_le (S : LevelledSetup) :
    ∃ p : Polynomial ℕ, ∀ L a, localLaneSupported S L a →
      (encLocalLaneInput a).length ≤ p.eval (a.1 + (encOperands a.2.2.2).length) := by
  obtain ⟨t, ht⟩ := (polyBounded_t S).exists_polynomial
  obtain ⟨g, hg⟩ := (PolyBounded.of_polynomiallyBounded id (polynomiallyBounded_Gamma S)).exists_polynomial
  obtain ⟨d, hd⟩ := exists_polynomial_encTransitionData_wellFormed_length_le lem_admissible S
  let modLen := Polynomial.C 4 * t + 1
  let bitsLen := Polynomial.C 4 * t * (Polynomial.C 8 * t + 1)
  let transLen := g * (Polynomial.C 2 * d + 1)
  let p := Polynomial.C 64 * (Polynomial.X + modLen + bitsLen + transLen + 1)
  refine ⟨p, ?_⟩
  rintro L ⟨lam, evk, nand, operands⟩ hlocal
  obtain ⟨hT, ek, i, hi, rfl, ⟨keys, hk, he⟩, _, _⟩ := hlocal
  have hA := ((lem_admissible S.alpha S.theta S.delta' lam).2 hT).1
  have hbounds := evaluation_key_bounds_of_mem_keyGen hT hA (fun r _ => d_le (S.prm lam) r) hk he
  have ⟨_, _, hform, _, _⟩ := (keyGen_evalKey_shape S lam L ek keys hT hA hk he).2 i hi
  let n := lam + (encOperands operands).length
  have hn : lam ≤ n := Nat.le_add_right ..
  have ht₀ := (ht lam).trans (Polynomial.eval_mono t hn)
  have hg₀ := (hg lam).trans (Polynomial.eval_mono g hn)
  have hNmem : ek.boundary.getD i 0 ∈ ek.boundary := by
    have hlt : i < ek.boundary.length := by rw [hbounds.boundary_length]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hNlt := hbounds.boundary_lt _ hNmem
  have hNlen : (encNat (ek.boundary.getD i 0)).length ≤ 2 * t.eval n := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le.mpr hNlt).trans (Nat.mul_le_mul_left 2 ht₀)
  have hBlength : (encList encNat [ek.boundary.getD i 0]).length ≤ modLen.eval n := by
    simp only [modLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    have hh := length_encList_le encNat [ek.boundary.getD i 0] (b := 2 * t.eval n)
      (by simpa only [List.mem_singleton, forall_eq] using hNlen)
    simp only [List.length_singleton, one_mul] at hh
    omega
  have hbitsmem : ek.keyBits.getD i [] ∈ ek.keyBits := by
    have hlt : i < ek.keyBits.length := by rwa [hbounds.bits_length]
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  obtain ⟨hblen, hbrange⟩ := hbounds.bits_rows _ hbitsmem
  have hBits : (encList encNat (ek.keyBits.getD i [])).length ≤ bitsLen.eval n := by
    have hh := length_encList_le encNat (ek.keyBits.getD i []) (b := 4 * t.eval n)
      (fun c hc => by
        rw [length_encNat_eq_size]
        exact (Nat.size_le.mpr (hbrange c hc)).trans (Nat.mul_le_mul_left 4 ht₀))
    simp only [bitsLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    rw [hblen] at hh
    exact hh.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht₀) (by omega))
  have hTrmem : ek.transitions.getD i [] ∈ ek.transitions := by
    have hlt : i < ek.transitions.length := by rwa [hbounds.transitions_length]
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hTr : (encList encTransitionData (ek.transitions.getD i [])).length ≤ transLen.eval n := by
    have hh := length_encList_le encTransitionData (ek.transitions.getD i []) (b := d.eval n)
      (fun key hkey => (hd lam key hT (hform key hkey)).trans (Polynomial.eval_mono d hn))
    rw [(hbounds.transitions_rows _ hTrmem).1] at hh
    simp only [transLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]
    exact hh.trans (Nat.mul_le_mul_right _ hg₀)
  have hLocal : (encEvalKey (ek.laneLayer i)).length ≤
      4 * (modLen.eval n + bitsLen.eval n + transLen.eval n + 4) := by
    simp only [modLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    enc_len [encEvalKey_apply, EvalKey.laneLayer]
  change (encLocalLaneInput (lam, ek.laneLayer i, nand, operands)).length ≤ p.eval n
  have hbit : (encBool nand).length = 1 := by cases nand <;> rfl
  simp only [encLocalLaneInput, length_encProd, encUnary_apply, List.length_replicate, hbit,
    p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

theorem lem_lane_cost : Statements.lem_lane_cost := by
  intro εD δ εL S htemplate hgen
  have hθ : 0 ≤ S.theta := zero_le_one.trans htemplate.one_le_theta
  have hparam := paramTable_polyTime S hθ (hθ.trans htemplate.theta_le_alpha) htemplate.delta'_pos.le
  have htable := paramTable_at_lambda S hparam
  obtain ⟨_, hcost⟩ := lem_slot_cost S.alpha S.theta S.delta' ⟨εD, δ, εL, htemplate⟩
  have hgiven := (hcost S.nandGen S.identGen).2.2.1
  obtain ⟨_, hslot⟩ := drawn_slot_tidy_of_coefficients S (isPPTOn_slotWithCoins S hθ htable) hgiven
  obtain ⟨pLane, T, hT, hLane⟩ := prepared_lane_tidy_of_slot S hgen hslot
  have hlane : TidyTimedOn encLaneInput encNat (preparedLane S)
      (fun _ : ℕ => {a | LaneSupported S a}) (fun _ a => pLane.eval (encLaneInput a).length) :=
    ⟨T, hT, fun _ => hLane ()⟩
  obtain ⟨p, hpre⟩ := hlane.preprocess_polytime (U := fun L => {a | localLaneSupported S L a})
    (prepareLocalLane_polyTime S htable) (fun _ _ ha => prepareLocalLane_supported S ha)
  obtain ⟨q, hq⟩ := encLocalLaneInput_length_le S
  have hrun := timedOn_congr hpre.toTimedOn (fun a =>
    congrArg ProbComp.eval (prepared_lane_eq S a.1 a.2.1 0
      (if a.2.2.1 then .nand else .ident) a.2.2.2))
  obtain ⟨T, hT, hbound⟩ := hrun
  refine ⟨p.comp q, ⟨T, hT, fun L a ha => ?_⟩, fun lam ek i nand operands => ?_⟩
  · exact (hbound L a ha).trans <| by
      simp only [Polynomial.eval_comp]
      exact Polynomial.eval_mono p (hq L a ha)
  · cases nand <;> rfl

end LevelledHE

end
