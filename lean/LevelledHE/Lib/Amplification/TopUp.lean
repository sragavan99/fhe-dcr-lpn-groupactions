module

public import LevelledHE.Lib.Amplification.Games
public import LevelledHE.Sanity.Assumptions
public import CslibFrontier.Probability.PMF.Bool

@[expose] public section

namespace LevelledHE.Lib.Amplification

open Cslib Cslib.Crypto Cslib.Probability
open LevelledHE.Sanity.Amplifier LevelledHE.Sanity.Assumptions
open scoped Matrix unitInterval

private noncomputable def replacementKernel (G : Type) [AddGroup G] [Fintype G]
    (b : Bool) : PMF G :=
  if b then PMF.uniformOfFintype G else PMF.pure 0

private theorem replacementKernel_add (G : Type) [AddGroup G] [Fintype G] (b c : Bool) :
    (replacementKernel G b).bind (fun x => (replacementKernel G c).map (x + ·)) =
      replacementKernel G (b || c) := by
  cases b <;> cases c
  · simp [replacementKernel]
  · simp [replacementKernel]
    exact PMF.map_id _
  · simp [replacementKernel]
  · simp [replacementKernel, PMF.uniformOfFintype_map_add_left, PMF.bind_const]

private theorem coin_or (p q t : I)
    (ht : (1 - (p : ℝ)) * (1 - (q : ℝ)) = 1 - (t : ℝ)) :
    (PMF.coin p).bind (fun b => (PMF.coin q).map (b || ·)) = PMF.coin t := by
  let P := (PMF.coin p).bind fun b => (PMF.coin q).map (b || ·)
  have hfalse : (P false).toReal = (PMF.coin t false).toReal := by
    simp only [P, PMF.bind_apply, tsum_bool]
    change ((PMF.coin p false) * ((PMF.coin q).map id false) +
      (PMF.coin p true) * ((PMF.coin q).map (Function.const Bool true) false)).toReal = _
    rw [PMF.map_id, PMF.map_const, PMF.pure_apply_of_ne true false Bool.false_ne_true,
      mul_zero, add_zero, ENNReal.toReal_mul]
    simp only [PMF.coin_apply_toReal, Bool.false_eq_true, ite_false]
    exact ht
  apply PMF.ext_bool
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  exact (PMF.toReal_true_eq_one_sub P).trans
    (hfalse ▸ (PMF.toReal_true_eq_one_sub (PMF.coin t)).symm)

private theorem replacementNoise_add_topUp (r : ℕ) [NeZero r] {τη τ : ℝ}
    (hτη : 0 ≤ τη) (hle : τη ≤ τ) (hτ : τ < 1) :
    (replacementNoise r τη).bind
        (fun x => (replacementNoise r (topUpRate τη τ)).map (x + ·)) =
      replacementNoise r τ := by
  have hrho := topUpRate_mem hle hτ
  have hcoin := coin_or (rate τη) (rate (topUpRate τη τ)) (rate τ) (by
    rw [rate_of_mem hτη (hle.trans hτ.le),
      rate_of_mem hrho.1 hrho.2.le, rate_of_mem (hτη.trans hle) hτ.le]
    exact topUpRate_spec (hle.trans_lt hτ))
  change ((PMF.coin (rate τη)).bind (replacementKernel (ZMod r))).bind
      (fun x => ((PMF.coin (rate (topUpRate τη τ))).bind (replacementKernel (ZMod r))).map (x + ·)) =
    (PMF.coin (rate τ)).bind (replacementKernel (ZMod r))
  simp only [PMF.bind_bind, PMF.map_bind]
  apply Eq.trans ?_ (congrArg (fun p : PMF Bool => p.bind (replacementKernel (ZMod r))) hcoin)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply congrArg (PMF.bind (PMF.coin (rate τη)))
  funext b
  rw [PMF.bind_comm (replacementKernel (ZMod r) b)]
  exact congrArg (PMF.bind (PMF.coin (rate (topUpRate τη τ))))
    (funext (replacementKernel_add (ZMod r) b))

/-- Adding independent top-up noise coordinatewise gives the target replacement law. -/
theorem replacementNoiseVec_add_topUp (r m : ℕ) [NeZero r] {τη τ : ℝ}
    (hτη : 0 ≤ τη) (hle : τη ≤ τ) (hτ : τ < 1) :
    (replacementNoiseVec r τη m).bind
        (fun e => (replacementNoiseVec r (topUpRate τη τ) m).map (e + ·)) =
      replacementNoiseVec r τ m := by
  unfold replacementNoiseVec
  have hmap (e : Fin m → ZMod r) :=
    PMF.pi_map (fun _ : Fin m => replacementNoise r (topUpRate τη τ))
      (fun i : Fin m => (e i + ·))
  rw [show ((PMF.pi fun _ : Fin m => replacementNoise r τη).bind
        fun e => (PMF.pi fun _ : Fin m => replacementNoise r (topUpRate τη τ)).map (e + ·)) =
      ((PMF.pi fun _ : Fin m => replacementNoise r τη).bind
        fun e => PMF.pi fun i : Fin m => (replacementNoise r (topUpRate τη τ)).map (e i + ·)) from
    congrArg (PMF.bind (PMF.pi fun _ : Fin m => replacementNoise r τη))
      (funext fun e => (hmap e).symm)]
  rw [← PMF.pi_bind (fun _ : Fin m => replacementNoise r τη)
    (fun _ x => (replacementNoise r (topUpRate τη τ)).map (x + ·))]
  exact congrArg PMF.pi (funext fun _ : Fin m => replacementNoise_add_topUp r hτη hle hτ)

/-- The real game after top-up uses the target replacement rate independently of the secret and
matrix. -/
theorem idealRealGame_eq_noTopUp (r n : ℕ) [Fact r.Prime] {τη τ γ : ℝ}
    (hτη : 0 ≤ τη) (hle : τη ≤ τ) (hτ : τ < 1)
    (T : PrefixTest r (2 * n + 1) (4 * n + 1)) :
    idealRealGame r n τη τ γ T =
      (realInputLaw r (ampSamples n) n (replacementNoiseVec r τ (ampSamples n))).bind
        fun p => ampNoTopUp r n γ T p.1 p.2 := by
  unfold idealRealGame
  simp only [realInputLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def, amplifier_planted]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Fin n → ZMod r)))
  funext s
  conv_lhs =>
    enter [2, e₀]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Matrix (Fin (ampSamples n)) (Fin n) (ZMod r)))]
  rw [← replacementNoiseVec_add_topUp r (ampSamples n) hτη hle hτ]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

end LevelledHE.Lib.Amplification

end
