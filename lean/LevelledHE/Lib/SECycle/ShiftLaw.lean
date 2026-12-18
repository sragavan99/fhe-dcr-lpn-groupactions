module

public import LevelledHE.Lib.SECycle.FactoringLaw
public import LevelledHE.Lib.SEParams.UniformRange
public import LevelledHE.Lib.Main.FormatTime
public import LevelledHE.Lib.FHE.CycleSecurity
public import LevelledHE.Lib.Efficiency.SizeBounds

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

private def shiftPair (N : ℕ) (c : SE.Pair) : SE.Pair :=
  (c.1, c.2 * (1 + N * (N / 2)) % N ^ 2)

private theorem keyCycleShift_enc (t : ℕ) (view : SE.KeyCycleView)
    (hN : view.publicData.N < 2 ^ (4 * t)) (hB : view.challenge.2 < 2 ^ (4 * t)) :
    SE.keyCycleShift t (SE.encKeyCycleView t view) =
      SE.encKeyCycleView t {view with challenge := shiftPair view.publicData.N view.challenge} := by
  let w := 4 * t
  let N := view.publicData.N
  let B := view.challenge.2
  let pref := SE.publicResiduesWord t view.publicData ++ view.table.flatMap (SE.pairWord t) ++
    writeBits w view.challenge.1
  have hword : SE.encKeyCycleView t view = pref ++ writeBits w B := by
    simp only [SE.encKeyCycleView, SE.pairWord, pref, w, B, List.append_assoc]
  have hfirst : (SE.encKeyCycleView t view).take w = writeBits w N := by
    simp only [SE.encKeyCycleView, SE.publicResiduesWord, List.append_assoc, w, N]
    exact List.take_left' (Sanity.Levelled.length_writeBits _ _)
  unfold SE.keyCycleShift
  change (SE.encKeyCycleView t view).take ((SE.encKeyCycleView t view).length - w) ++
    writeBits w (natOfBits ((SE.encKeyCycleView t view).drop ((SE.encKeyCycleView t view).length - w)) *
      (1 + natOfBits ((SE.encKeyCycleView t view).take w) *
        (natOfBits ((SE.encKeyCycleView t view).take w) / 2)) %
      (natOfBits ((SE.encKeyCycleView t view).take w)) ^ 2) = _
  rw [hfirst, Sanity.Levelled.natOfBits_writeBits hN, hword, List.length_append,
    Sanity.Levelled.length_writeBits, Nat.add_sub_cancel, List.take_left, List.drop_left,
    Sanity.Levelled.natOfBits_writeBits hB]
  simp only [SE.encKeyCycleView, SE.pairWord, pref, w, shiftPair, List.append_assoc]

private theorem shiftPair_mul (N : ℕ) (c : SE.Pair) :
    shiftPair N c =
      (c.1, ((c.2 : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ (N / 2)).val) := by
  unfold shiftPair
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    ZMod.one_add_natCast_pow, mul_comm (↑N : ZMod (N ^ 2))]

private theorem cpaPair_zero {N : ℕ} [NeZero (N ^ 2)] (g x r : ℕ) :
    SE.encryptPair N g (SE.publicPower N g x) 0 r = SE.seddhRealPairAt N g x r := by
  simp only [SE.encryptPair, SE.seddhRealPairAt, SE.publicPower, SE.residuePow, ZMod.natCast_zmod_val,
    pow_zero, mul_one, pow_mul]

private theorem shiftPair_real {N : ℕ} [NeZero (N ^ 2)] (g x r : ℕ) :
    shiftPair N (SE.seddhRealPairAt N g x r) = SE.encryptPair N g (SE.publicPower N g x) (N / 2 : ℕ) r := by
  rw [shiftPair_mul]
  simp only [SE.seddhRealPairAt, SE.publicPower, SE.encryptPair, SE.residuePow,
    Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod (N ^ 2)), ZMod.natCast_zmod_val, pow_mul]

private theorem shiftPair_random {N : ℕ} [NeZero (N ^ 2)] (hN : 0 < N) (g r s a : ℕ) :
    shiftPair N (SE.seddhRandomPairAt N g r s a) = SE.seddhRandomPairAt N g r s ((a + N / 2) % N) := by
  rw [shiftPair_mul]
  have hpow : (1 + (N : ZMod (N ^ 2))) ^ ((a + N / 2) % N) =
      (1 + (N : ZMod (N ^ 2))) ^ (a + N / 2) := by
    let F : ZMod (N ^ 2) := 1 + (N : ZMod (N ^ 2))
    have hf : orderOf F = N := ZMod.orderOf_one_add_natCast hN
    calc
      F ^ ((a + N / 2) % N) = F ^ ((a + N / 2) % orderOf F) :=
        congrArg (fun k : ℕ => F ^ ((a + N / 2) % k)) hf.symm
      _ = _ := pow_mod_orderOf F _
  simp only [SE.seddhRandomPairAt, ZMod.natCast_zmod_val, hpow, pow_add, mul_assoc]

private theorem seddhRandomPair_map_shift {N : ℕ} (hN : 0 < N) (g : ℕ) :
    (SE.seddhRandomPair N g).map (shiftPair N) = SE.seddhRandomPair N g := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  simp only [SE.seddhRandomPair, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  conv_rhs => rw [← Lib.SEParams.uniformRange_map_translate N (N / 2) hN.ne', PMF.map_comp]
  exact congrArg (fun f => (SE.uniformRange N).map f)
    (funext fun a => shiftPair_random hN g r s a)

theorem keyCycleCpaChallenge_zero {N : ℕ} (hN : 0 < N) (g x : ℕ) :
    SE.keyCycleCpaChallenge false N g x = SE.keyCycleChallenge false N g x := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  simp only [SE.keyCycleCpaChallenge, SE.keyCycleChallenge, Bool.false_eq_true, ite_false,
    SE.seddhRealPair, Bool.toNat_false, mul_zero, Nat.cast_zero]
  exact congrArg (fun f => (SE.uniformRange (N ^ 2)).map f) (funext fun r => cpaPair_zero g x r)

theorem keyCycleChallenge_high_support {N : ℕ} (hN : 0 < N) (g x : ℕ) (z : Bool)
    {c : SE.Pair} (hc : c ∈ (SE.keyCycleChallenge z N g x).support) : c.2 < N ^ 2 := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  cases z with
  | false =>
    simp only [SE.keyCycleChallenge, Bool.false_eq_true, ite_false, SE.seddhRealPair,
      PMF.mem_support_map_iff] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact ZMod.val_lt _
  | true =>
    simp only [SE.keyCycleChallenge, ite_true, SE.seddhRandomPair, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hc
    obtain ⟨r, _, s, _, a, _, rfl⟩ := hc
    exact ZMod.val_lt _

private theorem keyCycleChallenge_shift_real {N : ℕ} (hN : 0 < N) (g x : ℕ) :
    (SE.keyCycleChallenge false N g x).map (shiftPair N) = SE.keyCycleCpaChallenge true N g x := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  simp only [SE.keyCycleChallenge, Bool.false_eq_true, ite_false, SE.seddhRealPair, PMF.map_comp,
    SE.keyCycleCpaChallenge, Bool.toNat_true, mul_one]
  exact congrArg (fun f => (SE.uniformRange (N ^ 2)).map f) (funext fun r => shiftPair_real g x r)

private theorem keyCycleChallenge_shift_random {N : ℕ} (hN : 0 < N) (g x : ℕ) :
    (SE.keyCycleChallenge true N g x).map (shiftPair N) = SE.keyCycleChallenge true N g x :=
  seddhRandomPair_map_shift hN g

/-- The supported word shift agrees with multiplying the last residue by the message base.
The encoded rows and the public setup are unchanged by the shift. -/
theorem keyCycleChallenge_shift {t N g x : ℕ} (hN : 0 < N) (hbound : N < 2 ^ (4 * t)) (hB : N ^ 2 ≤ 2 ^ (4 * t))
    (table : List SE.Pair) (z : Bool) :
    ((SE.keyCycleChallenge z N g x).map (fun c =>
      SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩)).map (SE.keyCycleShift t) =
      (if z then SE.keyCycleChallenge true N g x else SE.keyCycleCpaChallenge true N g x).map
        (fun c => SE.encKeyCycleView t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩) := by
  have hshift :
      (SE.keyCycleChallenge z N g x).map (shiftPair N) =
        (if z then SE.keyCycleChallenge true N g x else SE.keyCycleCpaChallenge true N g x) := by
    cases z
    · exact keyCycleChallenge_shift_real hN g x
    · exact keyCycleChallenge_shift_random hN g x
  rw [← hshift, PMF.map_comp, PMF.map_comp]
  apply PMF.map_congr_on_support
  intro c hc
  exact keyCycleShift_enc t ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩ hbound
    ((keyCycleChallenge_high_support hN g x z hc).trans_le hB)

private theorem keyCycleView_shift (P : SE.PrimeSampler) (π : SE.TransitionParams)
    (ht : π.t ∈ P.lengths) (z : Bool) :
    ((SE.keyCycleView P π (SE.keyCycleChallenge z)).map (SE.encKeyCycleView π.t)).map
      (SE.keyCycleShift π.t) =
      (SE.keyCycleView P π (if z then SE.keyCycleChallenge true else SE.keyCycleCpaChallenge true)).map
        (SE.encKeyCycleView π.t) := by
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]
  apply PMF.bind_congr_on_support
  rintro ⟨N, g, x⟩ hw
  have hmod := (seddhSetup_support ht hw).1
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  have hbound : N < 2 ^ (4 * π.t) := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt
    (modulus_squared_lt_word_bound hmod)
  have he := keyCycleChallenge_shift (g := g) (x := x) hN.pos hbound
    (modulus_squared_lt_word_bound hmod).le table z
  rw [PMF.map_comp, PMF.map, PMF.map] at he
  cases z <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Function.comp_def] using he

private theorem keyCycleView_cpa_zero (P : SE.PrimeSampler) (π : SE.TransitionParams)
    (ht : π.t ∈ P.lengths) :
    (SE.keyCycleView P π (SE.keyCycleCpaChallenge false)).map (SE.encKeyCycleView π.t) =
      (SE.keyCycleView P π (SE.keyCycleChallenge false)).map (SE.encKeyCycleView π.t) := by
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.map_bind]
  apply PMF.bind_congr_on_support
  rintro ⟨N, g, x⟩ hw
  have hmod := (seddhSetup_support ht hw).1
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  rw [keyCycleCpaChallenge_zero hN.pos]

theorem keyCycleGame_shift_laws (P : SE.PrimeSampler) (lam : ℕ) (h : SE.KeyCycleDefined P lam) :
    SE.keyCycleCpaGame P lam false = SE.keyCycleGame P lam false ∧
    (SE.keyCycleGame P lam false).map (SE.keyCycleShift (SE.params lam).t) =
      SE.keyCycleCpaGame P lam true ∧
    (SE.keyCycleGame P lam true).map (SE.keyCycleShift (SE.params lam).t) =
      SE.keyCycleGame P lam true := by
  let π := (SE.params lam).toTransitionParams
  have hgame := keyCycleGameWith_of_defined (P := P) (lam := lam) (π := π) h.1 h.2
  have hcpa (b : Bool) : SE.keyCycleCpaGame P lam b =
      (SE.keyCycleView P π (SE.keyCycleCpaChallenge b)).map (SE.encKeyCycleView π.t) :=
    hgame (SE.keyCycleCpaChallenge b)
  have hreal (b : Bool) : SE.keyCycleGame P lam b =
      (SE.keyCycleView P π (SE.keyCycleChallenge b)).map (SE.encKeyCycleView π.t) :=
    hgame (SE.keyCycleChallenge b)
  refine ⟨?_, ?_, ?_⟩
  · rw [hcpa, hreal]
    exact keyCycleView_cpa_zero P π h.2
  · rw [hreal, hcpa]
    exact keyCycleView_shift P π h.2 false
  · rw [hreal]
    exact keyCycleView_shift P π h.2 true

theorem keyCycleShift_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => SE.keyCycleShift a.1 a.2)
      (encProd encUnary encBits) encBits := by
  let enc := encProd encUnary encBits
  have hw : ComputableInPolyTime (fun a : ℕ × List Bool => 4 * a.1) enc encUnary := by
    dsimp only [enc]
    polytime
  have hl : ComputableInPolyTime (fun a : ℕ × List Bool => a.2.length - 4 * a.1) enc encUnary := by
    dsimp only [enc] at hw ⊢
    polytime
  have hN : ComputableInPolyTime (fun a : ℕ × List Bool => natOfBits (a.2.take (4 * a.1))) enc encNat :=
    Lib.Main.natOfBits_polyTime.comp (by dsimp only [enc] at hw ⊢; polytime)
  have hB : ComputableInPolyTime
      (fun a : ℕ × List Bool => natOfBits (a.2.drop (a.2.length - 4 * a.1))) enc encNat :=
    Lib.Main.natOfBits_polyTime.comp (by dsimp only [enc] at hl ⊢; polytime)
  have hshift : ComputableInPolyTime (fun a : ℕ × List Bool =>
    let N := natOfBits (a.2.take (4 * a.1))
    natOfBits (a.2.drop (a.2.length - 4 * a.1)) * (1 + N * (N / 2)) % (N * N)) enc encNat := by
    dsimp only [enc] at hN hB ⊢
    polytime
  have hres := Lib.Main.writeBits_polyTime hw hshift
  unfold SE.keyCycleShift
  simp only [pow_two]
  dsimp only [enc] at hl hres ⊢
  polytime

private theorem distinguishingGame_map (X : PMF (List Bool)) (f : List Bool → List Bool)
    (A : List Bool → ProbComp Bool) :
    distinguishingGame (X.map f) A = distinguishingGame X (A ∘ f) := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]

theorem keyCycleCpaAdvantage_le (P : SE.PrimeSampler) (lam : ℕ) (A : List Bool → ProbComp Bool) :
    SE.keyCycleCpaAdvantage P lam A ≤
      SE.keyCycleAdvantage P lam (A ∘ SE.keyCycleShift (SE.params lam).t) +
        SE.keyCycleAdvantage P lam A := by
  by_cases h : SE.KeyCycleDefined P lam
  · rcases keyCycleGame_shift_laws P lam h with ⟨hzero, hone, hrandom⟩
    let X := SE.keyCycleGame P lam false
    let Y := SE.keyCycleGame P lam true
    let f := SE.keyCycleShift (SE.params lam).t
    have hY : distinguishingGame Y (A ∘ f) = distinguishingGame Y A := by
      rw [← distinguishingGame_map, hrandom]
    rw [SE.keyCycleCpaAdvantage, SE.wordAdvantage, hzero, ← hone, distinguishingGame_map]
    simp only [SE.keyCycleAdvantage, SE.wordAdvantage]
    change Game.advantage (distinguishingGame X A) (distinguishingGame X (A ∘ f)) ≤
      Game.advantage (distinguishingGame X (A ∘ f)) (distinguishingGame Y (A ∘ f)) +
        Game.advantage (distinguishingGame X A) (distinguishingGame Y A)
    rw [hY, add_comm, Game.advantage_comm (distinguishingGame X (A ∘ f))]
    exact Game.advantage_triangle _ _ _
  · have hd := keyCycleGameWith_off_domain (P := P) (lam := lam)
      (π := (SE.params lam).toTransitionParams) h
    simp only [SE.keyCycleCpaAdvantage, SE.wordAdvantage, SE.keyCycleCpaGame, hd, Game.advantage_self]
    exact zero_le

theorem polynomiallyBounded_params_t : PolynomiallyBounded (fun lam => (SE.params lam).t) := by
  change PolynomiallyBounded (fun lam => logLam lam ^ 4)
  exact Efficiency.polynomiallyBounded_logLam.pow 4

theorem keyCycleCpaSecurity_of_keyCycleAssumption (P : SE.PrimeSampler)
    (h : SE.KeyCycleAssumption P) : SE.KeyCycleCpaSecurity P := by
  intro advice ha A hA
  have hid := h advice ha A hA
  have hshift := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h
    polynomiallyBounded_params_t keyCycleShift_polyTime advice ha A hA
  have hshift' : Negligible (fun lam => SE.keyCycleAdvantage P lam
      ((fun w => A ((lam, advice lam), w)) ∘ SE.keyCycleShift (SE.params lam).t)) := by
    simpa only [SE.keyCycleAdvantage, SE.wordAdvantage, distinguishingGame_map] using hshift
  apply negligible_of_eventually_le (hshift'.add hid)
  exact Filter.Eventually.of_forall fun lam => keyCycleCpaAdvantage_le P lam (fun w => A ((lam, advice lam), w))

end LevelledHE.Lib.SECycle

end
