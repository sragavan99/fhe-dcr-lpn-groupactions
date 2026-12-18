module

public import LevelledHE.Lib.SEParamsAlt.HybridDraws
public import LevelledHE.Lib.SEParams.UniformRange
public import LevelledHE.Lib.SECycle.ExactView

@[expose] public section

namespace LevelledHE.Lib.SEParamsAlt

open SE Cslib Cslib.Probability Lib.SESecurity

private theorem positions_zipIdx (S : SimulatorContext) :
    S.positions.zipIdx = List.ofFn (fun i : Fin (S.p.U S.L) => (position S i, i.val)) := by
  have hlen : S.positions.length = S.p.U S.L := length_chainPositions _ _
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hi'
    have hi'' : i < S.positions.length := by simpa using hi
    simp only [List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add, position]
    rw [List.getD_eq_getElem _ _ hi'']

private theorem rangeTripleLaw_map_real (below : ℕ → PMF ℕ) (N : ℕ) {α : Type}
    (f : ℕ → α) :
    (rangeTripleLaw below N).map (fun r => f r.1) = (below (N ^ 2)).map f := by
  rw [rangeTripleLaw, PMF.map_bind]
  unfold PMF.map at *
  congr 1
  funext a
  rw [PMF.bind_bind]
  simp [Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

private theorem rangeTripleLaw_map_random (below : ℕ → PMF ℕ) (N g : ℕ) :
    (rangeTripleLaw below N).map (fun r => seddhRandomPairAt N g r.1 r.2.1 r.2.2) = (do
      let r ← below (N ^ 2)
      let s ← below (N ^ 2)
      let a ← below N
      pure (seddhRandomPairAt N g r s a)) := by
  simp only [rangeTripleLaw, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rfl

private noncomputable def hybridPairLaw (S : SimulatorContext) (cut N g : ℕ) (x h : List ℕ)
    (i : Fin (S.p.U S.L)) : PMF Pair :=
  if i.val < cut then
    (uniformRange (N ^ 2)).map fun rho =>
      let μ := (position S i).plaintext (SE.dictionaryList S.p.toTransitionParams) N S.b x
      encryptPair N g (h.getD (position S i).keyIndex 0) μ rho
  else seddhRandomPair N g

private theorem pairLaw_eq (S : SimulatorContext) (cut N g : ℕ) (x h : List ℕ)
    (i : Fin (S.p.U S.L)) :
    hybridPairLaw S cut N g x h i =
      (rangeTripleLaw uniformRange N).map (pairFromDraw S cut N g x h i) := by
  by_cases hi : i.val < cut
  · unfold hybridPairLaw
    rw [ite_eq_left hi]
    conv_rhs =>
      congr
      · ext r
        rw [pairFromDraw, ite_eq_left hi]
    rw [rangeTripleLaw_map_real]
  · unfold hybridPairLaw
    rw [ite_eq_right hi]
    conv_rhs =>
      congr
      · ext r
        rw [pairFromDraw, ite_eq_right hi]
    exact (rangeTripleLaw_map_random uniformRange N g).symm

/-- The frozen hybrid is the deterministic chain encoding on independent tuples. -/
theorem levelledHybridAt_eq_piFin (S : SimulatorContext) (cut N gamma : ℕ) :
    levelledHybridAt S.p S.L S.b cut N gamma =
      (Probability.PMF.piFin (fun _ : Fin (S.p.M S.L) => uniformRange (2 ^ S.p.ell))).bind fun x =>
        (Probability.PMF.piFin (fun _ : Fin (S.p.U S.L) => rangeTripleLaw uniformRange N)).map
          (hybridWord S cut N (baseFromSeed N gamma) x) := by
  let g := baseFromSeed N gamma
  have hr : List.range (S.p.M S.L) = List.ofFn (fun i : Fin (S.p.M S.L) => i.val) := by
    simpa using (List.map_range_eq_ofFn (S.p.M S.L) (fun i => i))
  have hzip := positions_zipIdx S
  simp only [levelledHybridAt, sampleChain, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, hr, mapM_ofFn_eq_piFin, PMF.bind_map, Function.comp_def]
  congr 1
  funext x
  rw [show (chainPositions S.p.J (S.p.M S.L)).zipIdx = _ from hzip, mapM_ofFn_eq_piFin,
    PMF.bind_map]
  let h := (List.ofFn x).map (publicPower N g)
  change (Probability.PMF.piFin (hybridPairLaw S cut N g (List.ofFn x) h)).bind
    (fun pairs => PMF.pure (encLevelledView (levelledViewWidth S.p S.L)
      (assembleChainView S.p S.L N g h (List.ofFn pairs)))) = _
  rw [show hybridPairLaw S cut N g (List.ofFn x) h = _ from funext (pairLaw_eq S cut N g _ _),
    Probability.PMF.piFin_map, PMF.bind_map]
  dsimp only [h, hybridWord, encodeChain, Function.comp_def]
  rw [List.map_ofFn]
  rfl

/-- The law of the simulator after choosing exact or capped distributions for the
nontarget range draws. The input challenge pair law is independent of these draws. -/
noncomputable def chainStepDrawLaw (S : SimulatorContext) (below : ℕ → PMF ℕ)
    (N g h : ℕ) (ab : PMF Pair) : PMF (List Bool) :=
  (Probability.PMF.piFin (fun _ : Fin (S.p.M S.L - 1) => uniformRange (2 ^ S.p.ell))).bind fun rest =>
    (Probability.PMF.piFin (fun _ : Fin (S.p.U S.L - 1) => rangeTripleLaw below N)).bind fun ranges =>
      ab.map fun c => chainStepFromDraws S N g h c rest ranges

private theorem shiftPair_real (N g x μ r : ℕ) :
    shiftPair N μ (seddhRealPairAt N g x r) = encryptPair N g (publicPower N g x) (μ : ℤ) r := by
  have castPower (a : ℕ) : (publicPower N g a : ZMod (N ^ 2)) = (g : ZMod (N ^ 2)) ^ a := by
    unfold publicPower
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.natCast_mod]
  simp only [shiftPair, seddhRealPairAt, encryptPair, residuePow, Nat.cast_add, Nat.cast_one,
    castPower, pow_mul]
  rfl

private theorem shiftPair_random (N g μ : ℕ) (hN : 0 < N) :
    (seddhRandomPair N g).map (shiftPair N μ) = seddhRandomPair N g := by
  let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  have hshift (r s a : ℕ) : shiftPair N μ (seddhRandomPairAt N g r s a) =
      seddhRandomPairAt N g r s ((a + μ) % N) := by
    have hpow := pow_mod_orderOf (1 + (N : ZMod (N ^ 2))) (a + μ)
    rw [ZMod.orderOf_one_add_natCast hN] at hpow
    unfold shiftPair seddhRandomPairAt
    rw [ZMod.natCast_zmod_val, mul_assoc, ← pow_add, hpow]
  simp only [seddhRandomPair, PMF.map_bind, PMF.map_comp]
  congr 1
  funext r
  congr 1
  funext s
  conv_rhs => rw [← Lib.SEParams.uniformRange_map_translate N μ hN.ne', PMF.map_comp]
  exact congrArg (PMF.map · (uniformRange N)) (funext (hshift r s))

/-- After exposing the target exponent and pair, the exact simulator draws give the adjacent
hybrids. The real shift produces the honest encryption, and the random shift preserves its law. -/
theorem exact_chainStepDrawLaw (S : SimulatorContext) (z : Bool) (N gamma : ℕ) (hN : 0 < N) :
    (uniformRange (2 ^ S.p.ell)).bind (fun x =>
      chainStepDrawLaw S uniformRange N (baseFromSeed N gamma) (publicPower N (baseFromSeed N gamma) x)
        (if z then seddhRandomPair N (baseFromSeed N gamma) else seddhRealPair N (baseFromSeed N gamma) x)) =
      levelledHybridAt S.p S.L S.b (if z then S.j - 1 else S.j) N gamma := by
  let g := baseFromSeed N gamma
  let e := uniformRange (2 ^ S.p.ell)
  let ρ := rangeTripleLaw uniformRange N
  let E := Probability.PMF.piFin (fun _ : Fin (S.p.M S.L - 1) => e)
  let R := Probability.PMF.piFin (fun _ : Fin (S.p.U S.L - 1) => ρ)
  rw [levelledHybridAt_eq_piFin S, piFin_fillCoordinate _ (targetExponent S), PMF.bind_bind]
  change (e.bind fun x => E.bind fun rest => R.bind fun ranges =>
      (if z then seddhRandomPair N g else seddhRealPair N g x).map fun ab =>
        chainStepFromDraws S N g (publicPower N g x) ab rest ranges) = _
  congr 1
  funext x
  rw [PMF.bind_map]
  congr 1
  funext rest
  dsimp only [Function.comp_def]
  rw [piFin_fillCoordinate _ (targetPosition S), PMF.map_bind]
  change _ = ρ.bind (fun r => (R.map (fillCoordinate (targetPosition S) r)).map _)
  simp only [PMF.map_comp]
  change _ = ρ.bind (fun r => R.bind fun ranges => PMF.pure
    (hybridWord S (if z then S.j - 1 else S.j) N g (fillCoordinate (targetExponent S) x rest)
      (fillCoordinate (targetPosition S) r ranges)))
  rw [PMF.bind_comm ρ R]
  congr 1
  funext ranges
  simp only [hybridWord_eq_with_pair]
  let μ := stepTargetPlaintext S N rest
  let finish (ab : Pair) := chainStepWithPair S N g (publicPower N g x) ab rest ranges
  cases z
  · change (seddhRealPair N g x).map (finish ∘ shiftPair N μ) =
      ρ.map (fun r => finish (encryptPair N g (publicPower N g x) (μ : ℤ) r.1))
    dsimp only [ρ]
    rw [rangeTripleLaw_map_real uniformRange N (fun r =>
      finish (encryptPair N g (publicPower N g x) (μ : ℤ) r)), seddhRealPair, PMF.map_comp]
    exact congrArg (PMF.map · (uniformRange (N ^ 2))) (funext fun r => congrArg finish (shiftPair_real N g x μ r))
  · change (seddhRandomPair N g).map (finish ∘ shiftPair N μ) =
      ρ.map (fun r => finish (seddhRandomPairAt N g r.1 r.2.1 r.2.2))
    rw [← PMF.map_comp, shiftPair_random _ _ _ hN]
    rw [show (fun r : RangeTriple => finish (seddhRandomPairAt N g r.1 r.2.1 r.2.2)) =
        finish ∘ (fun r : RangeTriple => seddhRandomPairAt N g r.1 r.2.1 r.2.2) from rfl,
      ← PMF.map_comp, rangeTripleLaw_map_random]
    rfl

end LevelledHE.Lib.SEParamsAlt

end
