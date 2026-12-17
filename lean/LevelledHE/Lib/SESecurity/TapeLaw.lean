module

public import LevelledHE.Lib.SESecurity.TapeBlocks
public import LevelledHE.Lib.SESecurity.Simulator
public import LevelledHE.Lib.SEParamsAlt.HybridExact

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE Lib.SEParamsAlt

private def threeBlocks (k w : ℕ) : Tape (3 * k * w) ≃ (Fin k → Fin 3 → Tape w) :=
  let ix : Fin k × Fin 3 ≃ Fin (3 * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
  (tapeBlocks (3 * k) w).trans
    ((Equiv.arrowCongr ix.symm (Equiv.refl (Tape w))).trans (Equiv.curry _ _ _))

private theorem threeBlocks_ofFn (k w : ℕ) (tape : Tape (3 * k * w)) (i : Fin k) (j : Fin 3) :
    List.ofFn (threeBlocks k w tape i j) =
      ((List.ofFn tape).drop ((3 * i.val + j.val) * w)).take w := by
  let ix : Fin (3 * k) :=
    finCongr (Nat.mul_comm k 3) (finProdFinEquiv (i, j))
  change List.ofFn (tapeBlocks (3 * k) w tape ix) = _
  rw [tapeBlocks_ofFn]
  simp only [ix, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Nat.add_comm]

noncomputable def reservedDraw (t m : ℕ) : PMF ℕ :=
  (PMF.uniformOfFintype (Tape (cappedRangeCoinCount t))).map
    (fun tape => cappedRangeWithCoins t m (List.ofFn tape))

private def decodeTriple (t N : ℕ) (words : Fin 3 → Tape (cappedRangeCoinCount t)) : RangeTriple :=
  (cappedRangeWithCoins t (N ^ 2) (List.ofFn (words 0)),
    cappedRangeWithCoins t (N ^ 2) (List.ofFn (words 1)),
    cappedRangeWithCoins t N (List.ofFn (words 2)))

private theorem uniformPi (k : ℕ) (α : Type) [Fintype α] [Nonempty α] :
    PMF.uniformOfFintype (Fin k → α) = PMF.piFin (fun _ : Fin k => PMF.uniformOfFintype α) := by
  rw [PMF.piFin_eq_pi, PMF.pi_uniformOfFintype]

private theorem piFin_three {α : Type} (p : Fin 3 → PMF α) :
    (PMF.piFin p).map (fun xs => (xs 0, xs 1, xs 2)) =
      (p 0).bind fun a => (p 1).bind fun b => (p 2).map fun c => (a, b, c) := by
  simp only [PMF.piFin, PMF.map_bind, PMF.pure_map]
  rfl

private theorem decodeTriple_law (t N : ℕ) :
    (PMF.uniformOfFintype (Fin 3 → Tape (cappedRangeCoinCount t))).map (decodeTriple t N) =
      rangeTripleLaw (reservedDraw t) N := by
  let size (i : Fin 3) := if i = 2 then N else N ^ 2
  let sample (i : Fin 3) (tape : Tape (cappedRangeCoinCount t)) :=
    cappedRangeWithCoins t (size i) (List.ofFn tape)
  have h : decodeTriple t N = (fun xs : Fin 3 → ℕ => (xs 0, xs 1, xs 2)) ∘ (fun xs i => sample i (xs i)) := rfl
  rw [h, ← PMF.map_comp, uniformPi,
    ← PMF.piFin_map (fun _ => PMF.uniformOfFintype _) sample, piFin_three]
  rfl

private theorem rangeWords_law (k t N : ℕ) :
    (PMF.uniformOfFintype (Tape (3 * k * cappedRangeCoinCount t))).map
      (fun tape i => decodeTriple t N (threeBlocks k (cappedRangeCoinCount t) tape i)) =
    PMF.piFin (fun _ : Fin k => rangeTripleLaw (reservedDraw t) N) := by
  let e := threeBlocks k (cappedRangeCoinCount t)
  change (PMF.uniformOfFintype _).map ((fun z i => decodeTriple t N (z i)) ∘ e) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv, uniformPi,
    ← PMF.piFin_map (fun _ : Fin k => PMF.uniformOfFintype _) (fun _ => decodeTriple t N)]
  simp only [decodeTriple_law]

private theorem exponentWords_law (M ell : ℕ) :
    (PMF.uniformOfFintype (Tape (M * ell))).map (fun tape i =>
      natOfBits (List.ofFn (tapeBlocks M ell tape i))) =
      PMF.piFin (fun _ : Fin M => uniformRange (2 ^ ell)) := by
  let e := tapeBlocks M ell
  change (PMF.uniformOfFintype _).map ((fun z i => natOfBits (List.ofFn (z i))) ∘ e) = _
  rw [← PMF.map_comp, tapeBlocks_law,
    ← PMF.piFin_map (fun _ : Fin M => PMF.uniformOfFintype _) (fun _ tape => natOfBits (List.ofFn tape))]
  simp only [natOfBits_uniformTape]

private theorem skipCoordinate_offset {n : ℕ} (k : Fin n) (i : Fin (n - 1)) :
    (if (skipCoordinate k i).val < k.val then (skipCoordinate k i).val
      else (skipCoordinate k i).val - 1) = i.val := by
  rw [skipCoordinate_val]
  split_ifs <;> omega

private def exponentTape (S : SimulatorContext) (tape : Tape ((S.p.M S.L - 1) * S.p.ell)) :
    Fin (S.p.M S.L - 1) → ℕ :=
  fun i => natOfBits (List.ofFn (tapeBlocks (S.p.M S.L - 1) S.p.ell tape i))

private def rangeTape (S : SimulatorContext) (N : ℕ)
    (tape : Tape (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t)) :
    Fin (S.p.U S.L - 1) → RangeTriple :=
  fun i => decodeTriple S.p.t N (threeBlocks (S.p.U S.L - 1) (cappedRangeCoinCount S.p.t) tape i)

private def tapeHalves (S : SimulatorContext) : Tape (chainStepCoinCount S.p S.L) ≃
    Tape ((S.p.M S.L - 1) * S.p.ell) × Tape (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t) :=
  splitTape ((S.p.M S.L - 1) * S.p.ell) (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t)

private theorem exponentTape_eq (S : SimulatorContext) (a : S.Input) (i : Fin (S.p.M S.L - 1)) :
    S.exponent (skipCoordinate (targetExponent S) i).val a =
      exponentTape S (tapeHalves S a.tape).1 i := by
  have hne : (skipCoordinate (targetExponent S) i).val ≠ S.targetKey :=
    fun h => skipCoordinate_ne (targetExponent S) i (Fin.ext h)
  have hOff := skipCoordinate_offset (targetExponent S) i
  change (if (skipCoordinate (targetExponent S) i).val < S.targetKey then
    (skipCoordinate (targetExponent S) i).val else (skipCoordinate (targetExponent S) i).val - 1) = i.val at hOff
  have hTake : List.ofFn (tapeHalves S a.tape).1 = (List.ofFn a.tape).take ((S.p.M S.L - 1) * S.p.ell) :=
    (splitTape_ofFn ((S.p.M S.L - 1) * S.p.ell)
    (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t) a.tape).1
  have hLen := Nat.mul_le_mul_right S.p.ell i.isLt
  rw [Nat.succ_mul] at hLen
  simp only [SimulatorContext.exponent, ite_eq_right hne, SimulatorContext.exponentOffset,
    hOff, exponentTape, tapeBlocks_ofFn, hTake, List.drop_take,
    List.take_take, Nat.min_eq_left (show S.p.ell ≤ (S.p.M S.L - 1) * S.p.ell - i.val * S.p.ell by omega),
    ChainInput.tapeNumber]

private theorem rangeTape_eq (S : SimulatorContext) (a : S.Input) (i : Fin (S.p.U S.L - 1))
    (j : Fin 3) (m : ℕ) (hw : Nat.clog 2 m ≤ simWordWidth S.p.t) :
    S.drawRange (skipCoordinate (targetPosition S) i).val j.val m a =
      cappedRangeWithCoins S.p.t m (List.ofFn
        (threeBlocks (S.p.U S.L - 1) (cappedRangeCoinCount S.p.t) (tapeHalves S a.tape).2 i j)) := by
  have hDrop : List.ofFn (tapeHalves S a.tape).2 = (List.ofFn a.tape).drop ((S.p.M S.L - 1) * S.p.ell) :=
    (splitTape_ofFn ((S.p.M S.L - 1) * S.p.ell)
    (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t) a.tape).2
  have hOff := skipCoordinate_offset (targetPosition S) i
  have hCut : ∀ z : ℕ, z + 1 < S.j ↔ z < (targetPosition S).val := by
    intro z
    have h := S.j_pos
    change z + 1 < S.j ↔ z < S.j - 1
    omega
  simp only [SimulatorContext.drawRange, SimulatorContext.rangeOffset, hCut, hOff, threeBlocks_ofFn,
    hDrop, List.drop_drop, cappedRangeWithCoins_take _ _ hw]

private theorem tape_exponents_eq (S : SimulatorContext) (a : S.Input) :
    S.exponents a = List.ofFn (fillCoordinate (targetExponent S) 0 (exponentTape S (tapeHalves S a.tape).1)) := by
  apply List.ext_getElem
  · simp only [SimulatorContext.exponents, List.length_map, List.length_range, List.length_ofFn]
  · intro i hi h
    simp only [List.length_ofFn] at h
    let ix : Fin (S.p.M S.L) := ⟨i, h⟩
    simp only [SimulatorContext.exponents, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change S.exponent ix.val a = fillCoordinate (targetExponent S) 0 (exponentTape S (tapeHalves S a.tape).1) ix
    by_cases he : ix = targetExponent S
    · simp [he, SimulatorContext.exponent, targetExponent]
    · obtain ⟨k, hk⟩ := exists_skipCoordinate he
      rw [← hk, fillCoordinate_skipCoordinate, exponentTape_eq]

private theorem tape_powers_eq (S : SimulatorContext) (a : S.Input) :
    S.powers a = List.ofFn (fillCoordinate (targetExponent S) (a.field 2)
      (fun i => publicPower a.modulus (a.field 1) (exponentTape S (tapeHalves S a.tape).1 i))) := by
  apply List.ext_getElem
  · simp only [SimulatorContext.powers, List.length_map, List.length_range, List.length_ofFn]
  · intro i hi h
    simp only [List.length_ofFn] at h
    let ix : Fin (S.p.M S.L) := ⟨i, h⟩
    simp only [SimulatorContext.powers, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change S.power ix.val a = fillCoordinate (targetExponent S) (a.field 2) _ ix
    by_cases he : ix = targetExponent S
    · simp [he, SimulatorContext.power, targetExponent]
    · obtain ⟨k, hk⟩ := exists_skipCoordinate he
      have hne : ix.val ≠ S.targetKey := fun h => he (Fin.ext h)
      rw [SimulatorContext.power, ite_eq_right hne, ← hk, fillCoordinate_skipCoordinate, exponentTape_eq]

private theorem tape_pairs_eq (S : SimulatorContext) (a : S.Input) :
    S.pairs a = List.ofFn
      (fillCoordinate (targetPosition S)
        (shiftPair a.modulus
          ((position S (targetPosition S)).plaintext
            (SE.dictionaryList S.p.toTransitionParams) a.modulus S.b (S.exponents a))
          (a.field 3, a.field 4))
        (fun i => pairFromDraw S (S.j - 1) a.modulus (a.field 1) (S.exponents a) (S.powers a)
          (skipCoordinate (targetPosition S) i) (rangeTape S a.modulus (tapeHalves S a.tape).2 i))) := by
  have hSq : Nat.clog 2 (a.modulus ^ 2) ≤ S.w := Nat.clog_le_of_le_pow (S.modulus_sq_lt_word a).le
  have hN : Nat.clog 2 a.modulus ≤ S.w :=
    (Nat.clog_mono_right 2 (Nat.le_self_pow (by decide : 2 ≠ 0) a.modulus)).trans hSq
  apply List.ext_getElem
  · simp only [S.pair_count, List.length_ofFn]
  · intro i hi h
    simp only [List.length_ofFn] at h
    let ix : Fin (S.p.U S.L) := ⟨i, h⟩
    have hPos : i < S.positions.length := by rwa [S.position_count]
    simp only [SimulatorContext.pairs, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn]
    have hGet : (position S ix) = S.positions[i] := List.getD_eq_getElem _ _ hPos
    rw [← hGet]
    change S.pair (position S ix) ix.val a = fillCoordinate (targetPosition S) _ _ ix
    by_cases he : ix = targetPosition S
    · have hTarget : (targetPosition S).val + 1 = S.j := by
        have h := S.j_pos
        change S.j - 1 + 1 = S.j
        omega
      rw [he, fillCoordinate_self, SimulatorContext.pair, ite_eq_left hTarget]
      rfl
    · obtain ⟨k, hk⟩ := exists_skipCoordinate he
      have hne : ix.val + 1 ≠ S.j := by
        intro heq
        apply he
        apply Fin.ext
        change ix.val = S.j - 1
        omega
      have hCut : ix.val + 1 < S.j ↔ ix.val < S.j - 1 := by omega
      rw [SimulatorContext.pair, ite_eq_right hne, ← hk, fillCoordinate_skipCoordinate, pairFromDraw]
      simp only [← hk] at hCut
      simp only [hCut, SimulatorContext.plaintext, rangeTape, decodeTriple]
      have h0 := rangeTape_eq S a k 0 _ hSq
      have h1 := rangeTape_eq S a k 1 _ hSq
      have h2 := rangeTape_eq S a k 2 _ hN
      change S.drawRange (skipCoordinate (targetPosition S) k).val 0 _ a = _ at h0
      change S.drawRange (skipCoordinate (targetPosition S) k).val 1 _ a = _ at h1
      change S.drawRange (skipCoordinate (targetPosition S) k).val 2 _ a = _ at h2
      simp only [h0, h1, h2, S.powers_getD _ _ (position_keyIndex_lt S _)]

private theorem simulate_chainStepFromDraws (S : SimulatorContext) (a : S.Input) :
    simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams) a.word (List.ofFn a.tape) =
      chainStepFromDraws S a.modulus (a.field 1) (a.field 2) (a.field 3, a.field 4)
        (exponentTape S (tapeHalves S a.tape).1) (rangeTape S a.modulus (tapeHalves S a.tape).2) := by
  rw [S.simulate_eq_assembled]
  unfold chainStepFromDraws chainStepWithPair stepTargetPlaintext encodeChain
  dsimp only
  rw [← tape_exponents_eq, ← tape_powers_eq]
  rw [← tape_pairs_eq]

/-- The fair full tape supplies independent short exponents and independent
triples of capped range draws. -/
theorem chainStep_tapeLaw (S : SimulatorContext) (word : List Bool)
    (hLen : word.length = 20 * S.p.t)
    (hN : IsModulus S.p.t (ddhField S.p.t word 0))
    (hRes : ∀ i : Fin 5, i ≠ 0 → ddhField S.p.t word i < (ddhField S.p.t word 0) ^ 2) :
    let N := ddhField S.p.t word 0
    (PMF.uniformOfFintype (Tape (chainStepCoinCount S.p S.L))).map
        (fun tape => simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams)
          word (List.ofFn tape)) =
      (PMF.piFin (fun _ : Fin (S.p.M S.L - 1) => uniformRange (2 ^ S.p.ell))).bind fun exps =>
        (PMF.piFin (fun _ : Fin (S.p.U S.L - 1) => rangeTripleLaw (reservedDraw S.p.t) N)).map
          (chainStepFromDraws S N (ddhField S.p.t word 1) (ddhField S.p.t word 2)
            (ddhField S.p.t word 3, ddhField S.p.t word 4) exps) := by
  dsimp only
  let N := ddhField S.p.t word 0
  let output := chainStepFromDraws S N (ddhField S.p.t word 1) (ddhField S.p.t word 2)
    (ddhField S.p.t word 3, ddhField S.p.t word 4)
  have hPoint (tape : Tape (chainStepCoinCount S.p S.L)) :=
    simulate_chainStepFromDraws S ⟨word, hLen, tape, hN, hRes⟩
  have hMap :
      (fun tape : Tape (chainStepCoinCount S.p S.L) => simulateChainStep S.p S.L S.j S.b
        (SE.dictionaryList S.p.toTransitionParams) word (List.ofFn tape)) =
      (fun halves => output (exponentTape S halves.1) (rangeTape S N halves.2)) ∘ tapeHalves S :=
    funext hPoint
  rw [hMap, ← PMF.map_comp]
  have hHalves :
      (PMF.uniformOfFintype (Tape (chainStepCoinCount S.p S.L))).map (tapeHalves S) =
        (PMF.uniformOfFintype (Tape ((S.p.M S.L - 1) * S.p.ell))).bind fun left =>
          (PMF.uniformOfFintype (Tape (3 * (S.p.U S.L - 1) * cappedRangeCoinCount S.p.t))).map (Prod.mk left) :=
    splitTape_law _ _
  unfold exponentTape rangeTape
  rw [hHalves, PMF.map_bind, ← exponentWords_law, PMF.bind_map]
  congr 1
  funext left
  rw [← rangeWords_law, PMF.map_comp]
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- On DDH support, the simulator with a fair tape agrees with independent
capped draws applied to the five decoded input fields. -/
theorem chainStep_tapeLaw_bind (S : SimulatorContext) (P : PrimeSampler)
    (ht : seT S.p.ell = S.p.t) (htP : S.p.t ∈ P.lengths) (X : PMF (List Bool))
    (hX : X.support ⊆ (seddhReal P seT S.p.ell).support ∪ (seddhRandom P seT S.p.ell).support) :
    (X.bind fun word => (PMF.uniformOfFintype (Tape (chainStepCoinCount S.p S.L))).map fun tape =>
        simulateChainStep S.p S.L S.j S.b (SE.dictionaryList S.p.toTransitionParams) word (List.ofFn tape)) =
      X.bind (fun word =>
        let field := ddhField S.p.t word
        chainStepDrawLaw S (reservedDraw S.p.t) (field 0) (field 1) (field 2) (PMF.pure (field 3, field 4))) := by
  apply PMF.bind_congr_on_support
  intro word hw
  have htDomain : seT S.p.ell ∈ P.lengths := ht ▸ htP
  have hLen : word.length = 20 * S.p.t := by
    rw [← ht]
    exact length_of_mem_seddhSupport (hX hw)
  obtain ⟨hN, _, hRes⟩ := ddhFields_bounds htDomain (hX hw)
  rw [ht] at hN hRes
  change _ = chainStepDrawLaw S (reservedDraw S.p.t) (ddhField S.p.t word 0)
    (ddhField S.p.t word 1) (ddhField S.p.t word 2) (PMF.pure (ddhField S.p.t word 3, ddhField S.p.t word 4))
  rw [chainStep_tapeLaw S word hLen hN hRes]
  simp only [chainStepDrawLaw, PMF.map, PMF.pure_bind, Function.comp_def]

end LevelledHE.Lib.SESecurity

end
