module

public import LevelledHE.Statements.rem_se_uniformity
public import LevelledHE.Lib.SEParams.PowerDistance
public import LevelledHE.Lib.SEPairs.Algebra
public import LevelledHE.Sanity.Paillier
public import CslibFrontier.Probability.PMF.Symmetry
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Foundations.Data.Nat.Totient

@[expose] public section

namespace LevelledHE

open SE Cslib Cslib.Crypto Cslib.Probability Lib.SEParams
open scoped ENNReal

private theorem power_fiber_equiv {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) {g h : G}
    (hg : g ∈ Finset.univ.image (fun a : G => a ^ n))
    (hh : h ∈ Finset.univ.image (fun a : G => a ^ n)) :
    ∃ e : G ≃ G, ∀ a : G, e a ^ n = h ↔ a ^ n = g := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hh
  refine ⟨Equiv.mulRight (u⁻¹ * v), fun a => ?_⟩
  change (a * (u⁻¹ * v)) ^ n = v ^ n ↔ a ^ n = u ^ n
  rw [mul_pow, mul_pow, inv_pow, ← mul_assoc, mul_eq_right, mul_inv_eq_one]

private theorem base_order_dvd_totient {N : ℕ} [NeZero (N ^ 2)] (gamma : (ZMod (N ^ 2))ˣ) :
    orderOf (gamma ^ (2 * N)) ∣ N.totient := by
  rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_assoc, ← Nat.totient_sq, pow_mul]
  exact ZMod.pow_totient _

private theorem disjoint_message {N : ℕ} [NeZero N] [NeZero (N ^ 2)] {g : (ZMod (N ^ 2))ˣ}
    (hcop : N.Coprime N.totient) (hg : orderOf g ∣ N.totient) :
    ∃ F : (ZMod (N ^ 2))ˣ, (F : ZMod (N ^ 2)) = 1 + (N : ZMod (N ^ 2)) ∧
      Disjoint (Subgroup.zpowers g) (Subgroup.zpowers F) := by
  let F := Lib.SEPairs.messageUnit N
  refine ⟨F, rfl, Subgroup.disjoint_def.mpr ?_⟩
  intro u hu huF
  have hN := orderOf_dvd_of_mem_zpowers huF
  rw [show orderOf F = N from Lib.SEPairs.messageUnit_order] at hN
  apply orderOf_eq_one_iff.mp
  exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hN ((orderOf_dvd_of_mem_zpowers hu).trans hg))

private theorem realPair_as_powers {N : ℕ} [NeZero (N ^ 2)] (g : (ZMod (N ^ 2))ˣ) (x m : ℕ) :
    (uniformRange m).map (seddhRealPairAt N (g : ZMod (N ^ 2)).val x) =
      ((uniformRange m).map (g ^ ·)).map (fun u : (ZMod (N ^ 2))ˣ =>
        ((u : ZMod (N ^ 2)).val, ((u ^ x : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val)) := by
  rw [PMF.map_comp]
  congr 1
  funext s
  simp only [seddhRealPairAt, publicPower, Function.comp_apply, ZMod.natCast_zmod_val,
    Units.val_pow_eq_pow_val, ← pow_mul]
  rw [mul_comm x s]

private theorem randomPair_as_powers {N : ℕ} [NeZero (N ^ 2)] (g : (ZMod (N ^ 2))ˣ) (m : ℕ) :
    ((uniformRange m).bind fun rhoPrime =>
      (uniformRange m).bind fun s => (uniformRange N).map
        (seddhRandomPairAt N (g : ZMod (N ^ 2)).val rhoPrime s)) =
      ((uniformRange m).map (g ^ ·)).bind fun u : (ZMod (N ^ 2))ˣ =>
        ((uniformRange m).map (g ^ ·)).bind fun v : (ZMod (N ^ 2))ˣ =>
          (uniformRange N).map fun a => ((u : ZMod (N ^ 2)).val,
            ((v : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ a).val) := by
  rw [PMF.bind_map]
  congr 1
  funext rhoPrime
  rw [Function.comp_apply, PMF.bind_map]
  congr 1
  funext s
  simp only [Function.comp_apply, Units.val_pow_eq_pow_val]
  congr 1
  funext a
  simp only [seddhRandomPairAt, publicPower, ZMod.natCast_zmod_val]

private theorem gameTest_advantage {α : Type} {a b : PMF α} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : CloseTo a b ε) (test : α → ProbComp Bool) :
    (Game.advantage (Game.withSetup a test) (Game.withSetup b test) : ℝ) ≤ ε.toReal := by
  have hh := Game.coe_advantage_bind_le_of_closeTo h (fun x => ProbComp.eval (test x))
  simpa only [Game.withSetup, ENNReal.coe_toReal] using ENNReal.toReal_mono hε hh

private theorem advantage_change_le {G₀ G₁ H₀ H₁ : Game} :
    |(Game.advantage G₀ G₁ : ℝ) - (Game.advantage H₀ H₁ : ℝ)| ≤
      (Game.advantage G₀ H₀ : ℝ) + (Game.advantage G₁ H₁ : ℝ) := by
  simp only [Game.coe_advantage]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show ((G₀.succProbability : ℝ) - G₁.succProbability) -
      (H₀.succProbability - H₁.succProbability) =
    ((G₀.succProbability : ℝ) - H₀.succProbability) -
      (G₁.succProbability - H₁.succProbability) by ring]
  exact abs_sub _ _

theorem rem_se_uniformity : Statements.rem_se_uniformity := by
  classical
  intro t N _ ht hN
  let G := (ZMod (N ^ 2))ˣ
  let power (gamma : G) := gamma ^ (2 * N)
  let image := Finset.univ.image power
  have hfiber (g : G) (hg : g ∈ image) (g' : G) (hg' : g' ∈ image) :=
    power_fiber_equiv (2 * N) hg hg'
  have hcop := Lib.Paillier.coprime_totient_of_isModulus ht hN
  refine ⟨fun a b => mul_pow a b _, ?_, ?_, hcop, ?_⟩
  · intro g hg g' hg'
    obtain ⟨e, he⟩ := hfiber g hg g' hg'
    exact Finset.card_equiv e (fun a => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (he a).symm)
  · exact PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv power image _
      (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)) hfiber
  · intro g hg
    let o := orderOf g
    let r := N ^ 2 % o
    let a := (uniformRange (N ^ 2)).map (g ^ ·)
    let b := (uniformRange o).map (g ^ ·)
    let d : ℝ := (r : ℝ) * ((o : ℝ) - r) / (o * (N : ℝ) ^ 2)
    have hord : o ∣ N.totient := by
      obtain ⟨gamma, _, rfl⟩ := Finset.mem_image.mp hg
      exact base_order_dvd_totient gamma
    have hN1 := (Lib.Paillier.one_lt_and_odd_of_isModulus ht hN).1
    let _ : NeZero N := ⟨by omega⟩
    have ho : 0 < o := orderOf_pos g
    have hposN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hposo : (0 : ℝ) < o := by exact_mod_cast ho
    have hr : r < o := Nat.mod_lt _ ho
    have hex : (∑' u, (a u - b u)).toReal = d := by
      have h := power_distance g (m := N ^ 2) (by positivity) ho
      dsimp only at h
      rw [Nat.cast_pow] at h
      exact h
    have hupper : d ≤ (o : ℝ) / (4 * (N : ℝ) ^ 2) := by
      dsimp only [d]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right (sq_nonneg ((o : ℝ) - 2 * r))
        (sq_nonneg (N : ℝ))
      nlinarith only [h]
    have hstrict : (o : ℝ) / (4 * (N : ℝ) ^ 2) < 1 / (4 * (N : ℝ)) := by
      have h := (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hord).trans_lt (Nat.totient_lt _ hN1)
      have hR : (o : ℝ) < N := by exact_mod_cast h
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_lt_mul_of_pos_right hR (show 0 < 4 * (N : ℝ) by positivity)]
    refine ⟨hord, disjoint_message hcop hord, hex, hupper, hstrict, ?_, ?_⟩
    · change (a = b ↔ o ∣ N ^ 2)
      constructor
      · intro he
        have hz : d = 0 := by simpa [he] using hex.symm
        unfold d at hz
        have hzero := (div_eq_zero_iff.mp hz).resolve_right
          (mul_ne_zero hposo.ne' (pow_ne_zero _ hposN.ne'))
        rcases mul_eq_zero.mp hzero with h | h
        · exact Nat.dvd_of_mod_eq_zero (Nat.cast_eq_zero.mp h)
        · exact False.elim ((sub_pos.mpr (Nat.cast_lt.mpr hr : (r : ℝ) < o)).ne' h)
      · intro h
        have hr0 : r = 0 := Nat.mod_eq_zero_of_dvd h
        exact eq_of_zero_excess (by rw [hex]; simp [d, hr0])
    · intro x
      let ε : ℝ≥0∞ := 1 / (4 * (Nstar t : ℝ≥0∞))
      let εR : ℝ := 1 / (4 * (Nstar t : ℝ))
      have hstar := (Sanity.Paillier.nstar_le_of_isModulus (by omega) hN).1
      have hstarR : (Nstar t : ℝ) ≤ N := by exact_mod_cast hstar
      have hstarPos : (0 : ℝ) < Nstar t := by
        exact_mod_cast (show 0 < Nstar t from Nat.pow_pos (by decide))
      have hd : d ≤ εR := by
        apply (hupper.trans hstrict.le).trans
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hstarR (by norm_num))
      have he : ENNReal.ofReal εR = ε := by
        rw [show εR = _ from rfl, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
        norm_num [ε]
      have hc := closeTo_of_real_excess (hex.trans_le hd)
      rw [he] at hc
      have hr : CloseTo (seddhRealPair N (g : ZMod (N ^ 2)).val x)
          ((uniformRange o).map (seddhRealPairAt N (g : ZMod (N ^ 2)).val x)) ε := by
        rw [seddhRealPair, realPair_as_powers, realPair_as_powers]
        exact hc.map _
      have ha : CloseTo (seddhRandomPair N (g : ZMod (N ^ 2)).val)
          ((uniformRange o).bind fun rhoPrime => (uniformRange o).bind fun s =>
            (uniformRange N).map (seddhRandomPairAt N (g : ZMod (N ^ 2)).val rhoPrime s))
          (2 / (4 * (Nstar t : ℝ≥0∞))) := by
        rw [seddhRandomPair, randomPair_as_powers, randomPair_as_powers,
          show (2 : ℝ≥0∞) / (4 * (Nstar t : ℝ≥0∞)) = ε + ε by
            rw [← one_add_one_eq_two, ENNReal.add_div]]
        exact hc.bind (fun u _ => hc.bind_left _)
      refine ⟨hr, ha, fun test => ?_⟩
      have h1T : ε ≠ ⊤ := by rw [← he]; exact ENNReal.ofReal_ne_top
      have h2T : (2 : ℝ≥0∞) / (4 * (Nstar t : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.div_ne_top (by norm_num)
          (by simp [show Nstar t ≠ 0 from (Nat.pow_pos (by decide : 0 < 2)).ne'])
      have h1 := gameTest_advantage h1T hr test
      have h2 := gameTest_advantage h2T ha test
      rw [← he, ENNReal.toReal_ofReal (by positivity : 0 ≤ εR)] at h1
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
      norm_num at h2
      have hchange := advantage_change_le.trans (add_le_add h1 h2)
      change _ ≤ 3 / (4 * (Nstar t : ℝ)) ∧ _
      have hsum : εR + 2 / (4 * (Nstar t : ℝ)) = 3 / (4 * (Nstar t : ℝ)) := by
        dsimp only [εR]
        ring
      have hlt : (3 : ℝ) / (4 * (Nstar t : ℝ)) < 1 / (Nstar t : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hstarPos]
        linarith only [hstarPos]
      exact ⟨hchange.trans_eq hsum, (hchange.trans_eq hsum).trans_lt hlt⟩

end LevelledHE

end
