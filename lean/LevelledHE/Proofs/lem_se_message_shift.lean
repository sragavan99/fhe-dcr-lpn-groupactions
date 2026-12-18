module

public import LevelledHE.Statements.lem_se_message_shift
public import LevelledHE.Lib.SEParams.UniformRange
public import CslibFrontier.Probability.PMF.Pointwise

@[expose] public section

namespace LevelledHE

open SE Lib.SEParams Cslib.Probability

private theorem se_publicPower_cast (N g x : ℕ) :
    (publicPower N g x : ZMod (N ^ 2)) = (g : ZMod (N ^ 2)) ^ x := by
  unfold publicPower
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.natCast_mod]

/-- Disintegrate the given joint law using its stipulated pointwise conditional law. -/
private theorem se_joint_of_conditional {W Z : Type} (N : W → ℕ)
    (joint : PMF (W × Z × ℕ))
    (h : ∀ w z a, joint (w, z, a) =
      (joint.map fun (w, z, _) => (w, z)) (w, z) * uniformRange (N w) a) :
    joint = (joint.map fun (w, z, _) => (w, z)).bind
      (fun (w, z) => (uniformRange (N w)).map (fun a => (w, z, a))) := by
  apply PMF.ext
  rintro ⟨w, z, a⟩
  rw [h]
  symm
  apply PMF.bind_map_apply_eq_of_unique
    (joint.map fun (w, z, _) => (w, z)) (a₀ := (w, z)) (b₀ := a) rfl
  rintro ⟨w', z'⟩ _ a' _ h'
  injection h' with hw hz
  injection hz with hz ha
  exact ⟨Prod.ext hw hz, ha⟩

private theorem se_shift_random_power (N g s a k : ℕ) (hN : N ≠ 0) :
    (((((g : ZMod (N ^ 2)) ^ s * (1 + (N : ZMod (N ^ 2))) ^ a).val : ℕ) :
      ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ k).val =
      ((g : ZMod (N ^ 2)) ^ s * (1 + (N : ZMod (N ^ 2))) ^ ((a + k) % N)).val := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN⟩
  have hpow := pow_mod_orderOf (1 + (N : ZMod (N ^ 2))) (a + k)
  rw [ZMod.orderOf_one_add_natCast (Nat.pos_of_ne_zero hN)] at hpow
  rw [ZMod.natCast_zmod_val, mul_assoc, ← pow_add, hpow]

theorem lem_se_message_shift : Statements.lem_se_message_shift := by
  intro P tOf ell _ _
  constructor
  · intro N g x rho message _ _
    change (publicPower N g rho,
      ((publicPower N g (x * rho) : ZMod (N ^ 2)) *
        (1 + (N : ZMod (N ^ 2))) ^ message.val).val) =
      encryptPair N g (publicPower N g x) (message.val : ℤ) rho
    simp only [encryptPair, residuePow, Nat.cast_add, Nat.cast_one, se_publicPower_cast, pow_mul]
    rfl
  · intro ζ message base joint _ h
    let view (w : ℕ × ℕ × ℕ × ℕ × ℕ) (z : ζ) (a : ℕ) :=
      let (N, g, h, A, s) := w
      (N, g, h, A, ((g : ZMod (N ^ 2)) ^ s * (1 + (N : ZMod (N ^ 2))) ^ a).val, z)
    let shifted (w : ℕ × ℕ × ℕ × ℕ × ℕ) (z : ζ) (a : ℕ) :=
      let (N, g, h, A, B, _) := view w z a
      (N, g, h, A, ((B : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^
        (message N g h z).val).val, z)
    change joint.map (fun u => shifted u.1 u.2.1 u.2.2) =
      joint.map (fun u => view u.1 u.2.1 u.2.2)
    rw [se_joint_of_conditional Prod.fst joint h, PMF.map_bind, PMF.map_bind]
    congr 1
    funext w
    rcases w with ⟨⟨N, g, h, A, s⟩, z⟩
    simp only [PMF.map_comp, Function.comp_def]
    by_cases hN : N = 0
    · subst N
      congr 1
      funext a
      dsimp only [view, shifted]
      let F : ZMod ((0 : ℕ) ^ 2) := 1 + ((0 : ℕ) : ZMod ((0 : ℕ) ^ 2))
      let B : ℕ := ((g : ZMod ((0 : ℕ) ^ 2)) ^ s * F ^ a).val
      change (0, g, h, A, ((B : ZMod ((0 : ℕ) ^ 2)) * F ^ (message 0 g h z).val).val, z) =
        (0, g, h, A, B, z)
      dsimp only [B, F]
      simp only [Nat.cast_zero, add_zero, one_pow, mul_one]
      change (0, g, h, A, (publicPower 0 g s : ZMod (0 ^ 2)).val, z) =
        (0, g, h, A, publicPower 0 g s, z)
      rw [se_publicPower_cast]
      rfl
    · conv_rhs => rw [← uniformRange_map_translate N (message N g h z).val hN, PMF.map_comp]
      congr 1
      funext a
      dsimp only [Function.comp_def, view, shifted]
      rw [se_shift_random_power N g s a (message N g h z).val hN]

end LevelledHE

end
