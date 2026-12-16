module

public import LevelledHE.Defs.P2.Assumptions
public import LevelledHE.Defs.P2.Params
public import LevelledHE.Sanity.P2.Family
public import LevelledHE.Sanity.P2.Transition
public import CslibFrontier.Probability.PMF.Uniform
import LevelledHE.Lib.Assumptions.Noise
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformEval

/-! Finite support checks for the comparison games and the quantitative bounds. -/

@[expose] public section

namespace LevelledHE.Sanity.P2.Assumptions

open LevelledHE.P2 Cslib Cslib.Crypto Cslib.Probability
open LevelledHE.Sanity.P2.Family (two)
open LevelledHE.Sanity.P2.Transition (three)
open scoped Matrix NNReal

theorem binary_rounded_rate : binaryNoiseRate (3 / 5) 8 = 1 / 4 := by
  rw [binaryNoiseRate, show (↑(8 : ℕ) : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hceil : ⌈(9 / 5 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  norm_num [hceil]

/-- The dyadic rate uses a binary logarithm. -/
theorem binary_rate_at_1024 : binaryNoiseRate (1 / 2) 1024 = 1 / 32 := by
  rw [binaryNoiseRate, show (↑(1024 : ℕ) : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The real logarithm in the assumption and the integer arithmetic in the parameters
produce the same noise rate. -/
theorem binary_rate_matches_eta (δ α : ℚ) (lam : ℕ) (hδ : 0 ≤ δ) :
    let p := LevelledHE.P2.params δ α lam
    binaryNoiseRate (δ : ℝ) p.n = p.eta := by
  intro p
  have hnum : 0 ≤ δ.num := Rat.num_nonneg.mpr hδ
  have hden : 0 < (δ.den : ℝ) := by exact_mod_cast δ.den_pos
  have hnumCast : (δ.num.toNat : ℝ) = (δ.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hcast : (δ : ℝ) = (δ.num.toNat : ℝ) / δ.den := by
    rw [Rat.cast_def, hnumCast]
  have hceil : ⌈(δ : ℝ) * Real.logb 2 p.n⌉₊ = binaryNoiseBits δ p.n := by
    apply eq_of_forall_ge_iff
    intro k
    rw [Nat.ceil_le, binaryNoiseBits, ceilDiv_le_iff_le_mul δ.den_pos,
      ← Real.natCeil_logb_natCast, Nat.ceil_le, Nat.cast_pow, Nat.cast_mul, Real.logb_pow,
      hcast, div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm (δ.den : ℝ)]
    norm_num
  change 1 / (2 : ℝ) ^ ⌈(δ : ℝ) * Real.logb 2 p.n⌉₊ =
    1 / (2 : ℝ) ^ binaryNoiseBits δ p.n
  rw [hceil]

private theorem binary_one_noise (δ : ℝ) :
    LevelledHE.lpnNoise 2 (binaryNoiseRate δ 1) = PMF.pure 1 := by
  have hrate : LevelledHE.rate (binaryNoiseRate δ 1) = 1 := by
    apply Subtype.ext
    simp [binaryNoiseRate, LevelledHE.rate, Set.projIcc]
  have hcoin : PMF.coin 1 = PMF.pure true := by
    ext b
    cases b <;> simp [PMF.coin_apply]
  have hnonempty : (Finset.univ.erase (0 : ZMod 2)).Nonempty := ⟨1, by decide⟩
  have hset : Finset.univ.erase (0 : ZMod 2) = {1} := by decide
  rw [LevelledHE.lpnNoise, hrate, hcoin, PMF.pure_bind]
  change LevelledHE.uniformNonzero 2 = _
  unfold LevelledHE.uniformNonzero
  rw [dite_eq_left hnonempty]
  ext x
  simp [PMF.uniformOfFinset_apply, PMF.pure_apply, hset]

def inconsistentBinaryRows : List Bool := [false, true, true, true]

/-- The two rows have equal directions and unequal labels. At `n = 1` the real law's
error is deterministic, so only the comparison law can produce this word. -/
theorem binary_support_control :
    inconsistentBinaryRows ∉ (binaryLPNReal (3 / 5) 1 2).support ∧
    inconsistentBinaryRows ∈ (binaryLPNRandom 1 2).support := by
  constructor
  · simp only [binaryLPNReal, LWE.realEnsemble, LWE.publicMatrixLaw,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_pi_iff, binary_one_noise]
    rintro ⟨_, ⟨s, _, A, _, error, he, rfl⟩, hw⟩
    obtain rfl : error = fun _ => (1 : ZMod 2) := funext he
    have hwrong : ∀ (A : Matrix (Fin 2) (Fin 1) (ZMod 2)) (s : Fin 1 → ZMod 2),
        Cslib.Matrix.toBinary (w := 1) (LWE.publicMatrix A s (fun _ => 1)) ≠
          inconsistentBinaryRows := by decide +kernel
    exact hwrong A s hw
  · unfold binaryLPNRandom LWE.uniformEnsemble
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![0, 1], ![1, 1]]
    exact (PMF.mem_support_map_iff _ _ _).2
      ⟨A, Cslib.Probability.PMF.mem_support_uniformOfFintype A, by decide +kernel⟩

private def binaryAtomMatrix : Matrix (Fin 1) (Fin 9) (ZMod 2) :=
  fun _ => Fin.cons 1 0

private theorem binary_atom_word :
    Cslib.Matrix.toBinary (w := 1) binaryAtomMatrix =
      [true, false, false, false, false, false, false, false, false] := by decide +kernel

private theorem public_matrix_binary_atom (s : Fin 8 → ZMod 2)
    (A : Matrix (Fin 1) (Fin 8) (ZMod 2)) (e : Fin 1 → ZMod 2) :
    LWE.publicMatrix A s e = binaryAtomMatrix ↔ A = 0 ∧ e = fun _ => 1 := by
  constructor
  · intro h
    have hA : A = 0 := by
      ext i j
      simpa [LWE.publicMatrix, binaryAtomMatrix] using congrFun (congrFun h i) j.succ
    subst A
    refine ⟨rfl, funext fun i => ?_⟩
    simpa [LWE.publicMatrix, binaryAtomMatrix] using congrFun (congrFun h i) 0
  · rintro ⟨rfl, rfl⟩
    ext i j
    simp [LWE.publicMatrix, binaryAtomMatrix]
    rfl

private theorem pure_public_matrix_binary_atom (s : Fin 8 → ZMod 2)
    (A : Matrix (Fin 1) (Fin 8) (ZMod 2)) (e : Fin 1 → ZMod 2) :
    PMF.pure (LWE.publicMatrix A s e) binaryAtomMatrix =
      if A = 0 ∧ e = fun _ => 1 then 1 else 0 := by
  classical
  rw [PMF.pure_apply, eq_comm (a := binaryAtomMatrix), public_matrix_binary_atom]
  split_ifs <;> rfl

private theorem card_binary_row (n : ℕ) :
    Fintype.card (Matrix (Fin 1) (Fin n) (ZMod 2)) = 2 ^ n := by
  change Fintype.card (Fin 1 → Fin n → ZMod 2) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, pow_one]

private theorem public_matrix_binary_atom_mass (noise : PMF (ZMod 2)) :
    (LWE.publicMatrixLaw 8 1 noise) binaryAtomMatrix =
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 8) (ZMod 2))) 0 * noise 1 := by
  classical
  simp only [LWE.publicMatrixLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  apply PMF.bind_apply_of_forall
  intro s
  rw [PMF.bind_apply_eq_of_unique _ (a₀ := 0)]
  · rw [PMF.bind_apply_eq_of_unique _ (a₀ := fun _ => 1)]
    · rw [pure_public_matrix_binary_atom, ite_eq_left ⟨rfl, rfl⟩, mul_one, PMF.pi_apply,
        Fin.prod_univ_one]
    · intro e _ he
      rw [pure_public_matrix_binary_atom, ite_eq_right fun h => he h.2]
  · intro A _ hA
    apply PMF.bind_apply_eq_zero_of_forall_eq_zero
    intro e _
    rw [pure_public_matrix_binary_atom, ite_eq_right fun h => hA h.1]

/-- The word with label one and zero direction exposes the actual ensemble noise rate. -/
theorem binary_nontrivial_noise_atom :
    let word := [true, false, false, false, false, false, false, false, false]
    (binaryLPNReal (3 / 5) 8 1 word).toReal = 1 / 1024 ∧
      (binaryLPNRandom 8 1 word).toReal = 1 / 512 := by
  dsimp only
  rw [← binary_atom_word]
  have hinj : Function.Injective
      (Cslib.Matrix.toBinary (rows := 1) (cols := 9) (w := 1)) :=
    (Cslib.Matrix.encBinary 1 9 1).injective
  constructor
  · delta binaryLPNReal
    rw [LWE.realEnsemble, PMF.map_apply_of_injective _ hinj,
      public_matrix_binary_atom_mass, ENNReal.toReal_mul, PMF.uniformOfFintype_apply_toReal,
      binary_rounded_rate, LevelledHE.Lib.Assumptions.lpnNoise_apply_toReal 2 (by decide)
        (by norm_num) (by norm_num)]
    norm_num [card_binary_row]
  · delta binaryLPNRandom
    rw [LWE.uniformEnsemble, PMF.map_apply_of_injective _ hinj,
      PMF.uniformOfFintype_apply_toReal]
    norm_num [card_binary_row]

def inconsistentAction : List Bool := encodeGADH two 0 1 1 1

theorem gadh_word :
    inconsistentAction = two.pp ++ [false, true, true, true, true, true, true, true] ∧
    inconsistentAction.length = gadhInputWidth two := by decide

/-- For the shift pair (1, 1) in the two-element action, the real relation returns to the
origin; the independent fourth point can be one. -/
theorem gadh_support_control :
    inconsistentAction ∉ (gadhReal two).support ∧ inconsistentAction ∈ (gadhRandom two).support := by
  constructor
  · simp only [gadhReal, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    rintro ⟨x, _, a, _, r, _, hw⟩
    have hwrong : ∀ (x a r : ZMod 2),
        inconsistentAction ≠ encodeGADH two x (a + x) (r + x) (a + r + x) := by decide +kernel
    exact hwrong x a r hw
  · simp only [gadhRandom, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨0, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      1, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      1, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      1, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

/-- The random fourth point can differ from both middle points, even at zero shifts. -/
theorem gadh_independent_fourth :
    encodeGADH two 0 0 0 1 ∈ (gadhRandom two).support ∧
      encodeGADH two 0 0 0 1 ∉ (gadhReal two).support := by
  constructor
  · simp only [gadhRandom, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨0, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      0, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      0, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      1, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
  · simp only [gadhReal, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    rintro ⟨x, _, a, _, r, _, h⟩
    have impossible : ∀ (x a r : ZMod 2),
        encodeGADH two x (a + x) (r + x) (a + r + x) ≠ encodeGADH two 0 0 0 1 := by
      decide +kernel
    exact impossible x a r h.symm

/-- The origin is sampled independently and can differ from the description's base point. -/
theorem gadh_nonbase_origin : encodeGADH two 1 0 0 1 ∈ (gadhReal two).support := by
  simp only [gadhReal, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  exact ⟨1, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
    1, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
    1, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

private def gadhAtom : List Bool := encodeGADH three 0 1 1 2

private theorem gadh_real_hit (x a r : ZMod 3) :
    gadhAtom = encodeGADH three x (a + x) (r + x) (a + r + x) ↔
      x = 0 ∧ a = 1 ∧ r = 1 := by
  revert x a r
  decide +kernel

private theorem gadh_random_hit (x a r u : ZMod 3) :
    gadhAtom = encodeGADH three x (a + x) (r + x) (u + x) ↔
      x = 0 ∧ a = 1 ∧ r = 1 ∧ u = 2 := by
  revert x a r u
  decide +kernel

/-- The order-three translation makes the sum of the two shifts visible in the fourth point. -/
theorem gadh_order_three_atom :
    (gadhReal three (encodeGADH three 0 1 1 2)).toReal = 1 / 27 ∧
      (gadhRandom three (encodeGADH three 0 1 1 2)).toReal = 1 / 81 := by
  classical
  change (gadhReal three gadhAtom).toReal = _ ∧ (gadhRandom three gadhAtom).toReal = _
  constructor
  · delta gadhReal
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply_eq_of_unique _ (a₀ := 0), PMF.bind_apply_eq_of_unique _ (a₀ := 1),
      PMF.bind_apply_eq_of_unique _ (a₀ := 1)]
    · norm_num [PMF.pure_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply_toReal, ZMod.card,
        gadhAtom]
    all_goals
      intro _ _ hne
      repeat (apply PMF.bind_apply_eq_zero_of_forall_eq_zero; intro _ _)
      rw [PMF.pure_apply, ite_eq_right]
      intro h
      have hit := (gadh_real_hit _ _ _).1 h
      first | exact hne hit.1 | exact hne hit.2.1 | exact hne hit.2.2
  · delta gadhRandom
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply_eq_of_unique _ (a₀ := 0), PMF.bind_apply_eq_of_unique _ (a₀ := 1),
      PMF.bind_apply_eq_of_unique _ (a₀ := 1), PMF.bind_apply_eq_of_unique _ (a₀ := 2)]
    · norm_num [PMF.pure_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply_toReal, ZMod.card,
        gadhAtom]
    all_goals
      intro _ _ hne
      repeat (apply PMF.bind_apply_eq_zero_of_forall_eq_zero; intro _ _)
      rw [PMF.pure_apply, ite_eq_right]
      intro h
      have hit := (gadh_random_hit _ _ _ _).1 h
      first | exact hne hit.1 | exact hne hit.2.1 | exact hne hit.2.2.1 | exact hne hit.2.2.2

theorem gadh_order_three_support :
    encodeGADH three 0 1 1 2 ∈ (gadhReal three).support := by
  apply (PMF.mem_support_iff _ _).2
  intro h
  have hm := gadh_order_three_atom.1
  rw [h, ENNReal.toReal_zero] at hm
  norm_num at hm

theorem subexponential_scale :
    lNotation 4 0 1 = Real.exp 2 ∧ lNotation 4 1 1 = Real.exp 4 := by
  have hlog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  simp [lNotation, hlog]

theorem binary_lpn_form (ε δ : ℝ) :
    BinaryLPNAssumption ε δ ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
        (m : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε) →
        ∀ A : QuantumTest, A.inputQubits = m * (n + 1) →
          (A.size : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε) →
          (A.advantage (binaryLPNReal δ n m) (binaryLPNRandom n m) : ℝ) ≤ 2 ^ (-((n : ℝ) ^ ε)) :=
  Iff.rfl

theorem gadh_form (F : ActionFamily) :
    GADHAssumption F ↔
      ∀ C : ℝ, 0 < C → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ hb : 0 < b,
        let D := F.description b hb
        ∀ A : QuantumTest, A.inputQubits = gadhInputWidth D →
          (A.size : ℝ) ≤ lNotation b (1 / 3) C →
          (A.advantage (gadhReal D) (gadhRandom D) : ℝ) ≤ 1 / lNotation b (1 / 3) C :=
  Iff.rfl

end LevelledHE.Sanity.P2.Assumptions

end
