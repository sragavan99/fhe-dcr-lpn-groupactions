module

public import LevelledHE.Lib.SELevelled.Distribution
public import LevelledHE.Lib.SEClosed.Setup
import LevelledHE.Proofs.lem_se_admissible

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Probability
open LevelledHE.SE

/-- The supported ordinary key facts used by fixed-key correctness. The table properties
refer to the actual list and its successive exponent positions, as in Part I's
`Lib.Lanes.keyDrawSupport_of_mem_keyGen`. -/
structure KeyDataFacts (p : SE.SchemeParams) (L : ℕ) (data : SE.LevelledKeyData) : Prop where
  depth : data.ek.L = L
  modulus : IsModulus p.t data.ek.N
  keyModulus : SE.IsKeyModulus p.toTransitionParams data.ek.N
  base_lt : data.ek.g < data.ek.N ^ 2
  base_unit : IsUnit (data.ek.g : ZMod (data.ek.N ^ 2))
  exponentLength : data.exponents.length = p.M L
  exponentBound : ∀ x ∈ data.exponents, x < 2 ^ p.ell
  powerList : data.ek.powers = data.exponents.map (SE.publicPower data.ek.N data.ek.g)
  rowLength : data.ek.transitions.length = p.M L - 1
  rowValid : ∀ k < p.M L - 1,
    let row := data.ek.transitions.getD k []
    row.length = p.J ∧
    (∀ c ∈ row, SE.PairInRange data.ek.N c) ∧
    (SE.TransitionKey.mk ((SE.TransitionData.mk data.ek.N row).toPublic p.toTransitionParams)
      (data.exponents.getD k 0) (data.exponents.getD (k + 1) 0)).Valid

set_option maxHeartbeats 1000000 in
theorem key_data_facts {P : SE.PrimeSampler} {lam L : ℕ} {data : SE.LevelledKeyData}
    (h : data.WellFormed P lam L) : KeyDataFacts (SE.params lam) L data := by
  let p := SE.params lam
  obtain ⟨ht, hs⟩ := h
  rw [SE.keyGenAt, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨o, ho, hs⟩ := hs
  cases o with
  | none =>
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    cases hs
  | some Ng =>
    obtain ⟨N, g⟩ := Ng
    change some data ∈ (ProbComp.eval (some <$> (SE.drawLevelledKeyData p L N g).run)).support at hs
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hs
    obtain ⟨data', hd, he⟩ := hs
    cases he
    have hN := SESecurity.isModulus_of_capped_setup P (by
      have ht' := ht.t_ge
      omega) ho
    have hglt := SESecurity.capped_setup_base_lt P (by
      have ht' := ht.t_ge
      omega) ho
    have hg := SEClosed.capped_setup_base_unit P ht.t_ge ho
    have hkey : SE.IsKeyModulus p.toTransitionParams N := SESecurity.keyModulus_of_tests lem_se_admissible ht hN
    rw [SE.drawLevelledKeyData, eval_draw_bind, PMF.mem_support_bind_iff] at hd
    obtain ⟨xs, hxs, hd⟩ := hd
    rw [eval_draw_bind, PMF.mem_support_bind_iff] at hd
    obtain ⟨rows, hrows, hd⟩ := hd
    rw [eval_draw_pure, PMF.mem_support_pure_iff] at hd
    subst data
    let π := p.toTransitionParams
    let rowDraw (k : ℕ) := SE.TransitionData.monomials <$> SE.drawTransition π N g
      ((xs.map (SE.publicPower N g)).getD (k + 1) 0) (xs.getD k 0)
    have hxsLen : xs.length = p.M L := by
      simpa only [List.length_range] using length_of_mem_draw_mapM _ _ hxs
    have hrowLen : rows.length = p.M L - 1 := by
      simpa only [List.length_range] using length_of_mem_draw_mapM _ _ hrows
    have hxsBound (x : ℕ) (hx : x ∈ xs) : x < 2 ^ p.ell := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      let i : Fin (List.range (p.M L)).length := ⟨j, by rwa [List.length_range, ← hxsLen]⟩
      have hx' : xs.getD j 0 ∈ ((SE.DrawComp.run ((List.range (p.M L)).mapM
          fun _ => SE.drawBits p.ell)).eval.map (fun ys => ys.getD i 0)).support :=
        (PMF.mem_support_map_iff _ _ _).2 ⟨xs, hxs, rfl⟩
      simp only [eval_draw, Lanes.evalWith_mapM_getD] at hx'
      rw [← eval_draw, List.getD_eq_getElem _ _ hj] at hx'
      exact SEClosed.drawBits_lt hx'
    refine ⟨rfl, hN, hkey, hglt, hg, hxsLen, hxsBound, rfl, hrowLen, ?_⟩
    intro k hk
    change k < p.M L - 1 at hk
    let i : Fin (List.range (p.M L - 1)).length := ⟨k, by simpa only [List.length_range] using hk⟩
    have hr : rows.getD k [] ∈ ((SE.DrawComp.run ((List.range (p.M L - 1)).mapM rowDraw)).eval.map
        (fun ys => ys.getD i [])).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨rows, hrows, rfl⟩
    simp only [eval_draw, Lanes.evalWith_mapM_getD] at hr
    rw [← eval_draw] at hr
    have hi : (List.range (p.M L - 1)).get i = k := by
      rw [List.get_eq_getElem, List.getElem_range]
    rw [hi] at hr
    have hk₀ : k < xs.length := by omega
    have hk₁ : k + 1 < xs.length := by omega
    have hp₁ : k + 1 < (xs.map (SE.publicPower N g)).length := by
      simpa only [List.length_map] using hk₁
    have hpow : (xs.map (SE.publicPower N g)).getD (k + 1) 0 = SE.publicPower N g (xs.getD (k + 1) 0) := by
      rw [List.getD_eq_getElem _ _ hp₁, List.getD_eq_getElem _ _ hk₁, List.getElem_map]
    simp only [rowDraw, hpow, eval_draw_map, PMF.mem_support_map_iff] at hr
    obtain ⟨table, htable, hrow⟩ := hr
    have hb₀ : xs.getD k 0 < 2 ^ p.ell := hxsBound _ (by
      rw [List.getD_eq_getElem _ _ hk₀]
      exact List.getElem_mem hk₀)
    have hb₁ : xs.getD (k + 1) 0 < 2 ^ p.ell := hxsBound _ (by
      rw [List.getD_eq_getElem _ _ hk₁]
      exact List.getElem_mem hk₁)
    obtain ⟨hN', hJ, hrange, hvalid⟩ :=
      @SEClosed.drawTransition_valid π N g (xs.getD k 0) (xs.getD (k + 1) 0)
        hkey (SESecurity.one_lt_of_isModulus hN) hg hb₀ hb₁ table htable
    change (rows.getD k []).length = p.J ∧ (∀ c ∈ rows.getD k [], SE.PairInRange N c) ∧
      (SE.TransitionKey.mk ((SE.TransitionData.mk N (rows.getD k [])).toPublic π)
        (xs.getD k 0) (xs.getD (k + 1) 0)).Valid
    rw [← hrow]
    refine ⟨hJ, hrange, ?_⟩
    have htableEq : SE.TransitionData.mk N table.monomials = table := by
      cases table
      cases hN'
      rfl
    rwa [htableEq]

end LevelledHE.Lib.SELevelled

end
