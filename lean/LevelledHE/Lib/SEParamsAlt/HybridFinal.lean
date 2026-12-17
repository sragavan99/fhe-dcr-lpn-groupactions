module

public import LevelledHE.Lib.SEParamsAlt.HybridExact
public import LevelledHE.Lib.SESecurity.RangeLaws
public import LevelledHE.Lib.SESecurity.TapeLaw
public import LevelledHE.Proofs.lem_se_samplers
public import LevelledHE.Lib.SEPairsAlt.RangeTape
public import CslibFrontier.Probability.StatisticalDistance.Product

@[expose] public section

namespace LevelledHE.Lib.SEParamsAlt

open SE Cslib Cslib.Probability Lib.SESecurity
open scoped ENNReal

/-- A legal range block costs one capped-draw error. -/
theorem reservedDraw_close {t m : ℕ} (ht : 64 ≤ t) (hm : 2 ≤ m)
    (hw : m ≤ 2 ^ simWordWidth t) :
    CloseTo (reservedDraw t m) (uniformRange m) (ENNReal.ofReal (rangeDrawError t)) := by
  unfold reservedDraw
  rw [Lib.SEPairsAlt.cappedRangeWithCoins_law t m hm hw]
  exact closeTo_capped_drawRange_uniformRange lem_se_samplers ht hm

private theorem rangeTripleLaw_close {t N : ℕ} (ht : 64 ≤ t) (hN : 2 ≤ N)
    (hw : N ^ 2 ≤ 2 ^ simWordWidth t) :
    CloseTo (rangeTripleLaw (reservedDraw t) N) (rangeTripleLaw uniformRange N)
      (3 * ENNReal.ofReal (rangeDrawError t)) := by
  have hNsq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  have hsq := reservedDraw_close ht (hN.trans hNsq) hw
  have hbase := reservedDraw_close ht hN (hNsq.trans hw)
  have h := hsq.bind fun r _ => hsq.bind fun s _ => hbase.map (fun a => (r, s, a))
  rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul, add_assoc]
  exact h

/-- At most three capped draws per nontarget position contribute at most the stated loss. -/
theorem chainStepDrawLaw_close (S : SimulatorContext) {N g h : ℕ} (hN : IsModulus S.p.t N)
    (ht : 64 ≤ S.p.t) (ab : PMF Pair) :
    CloseTo (chainStepDrawLaw S (reservedDraw S.p.t) N g h ab)
      (chainStepDrawLaw S uniformRange N g h ab)
      (ENNReal.ofReal (3 * (S.p.U S.L - 1 : ℕ) * rangeDrawError S.p.t)) := by
  have hN2 : 2 ≤ N := one_lt_of_isModulus hN
  have hw : N ^ 2 ≤ 2 ^ simWordWidth S.p.t := (Lib.SECycle.modulus_squared_lt_word_bound hN).le.trans
    (Nat.pow_le_pow_right (by decide) S.q_le_w)
  have htriple := rangeTripleLaw_close ht hN2 hw
  have hranges := CloseTo.piFin (k := S.p.U S.L - 1) (fun _ => htriple)
  have herr : ((S.p.U S.L - 1 : ℕ) : ℝ≥0∞) * (3 * ENNReal.ofReal (rangeDrawError S.p.t)) =
      ENNReal.ofReal (3 * (S.p.U S.L - 1 : ℕ) * rangeDrawError S.p.t) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    norm_num
    ring
  rw [← herr]
  unfold chainStepDrawLaw
  exact CloseTo.bind_right _ fun rest _ => hranges.bind_left _

/-- Simulate after decoding the five public fields of a DDH word. -/
noncomputable def chainStepEncodedLaw (S : SimulatorContext) (below : ℕ → PMF ℕ)
    (input : PMF (List Bool)) : PMF (List Bool) :=
  input.bind fun word =>
    let field := ddhField S.p.t word
    chainStepDrawLaw S below (field 0) (field 1) (field 2) (PMF.pure (field 3, field 4))

private theorem challengeLaw_residues_lt {N g x : ℕ} [NeZero (N ^ 2)] (z : Bool) {ab : Pair}
    (h : ab ∈ (if z then seddhRandomPair N g else seddhRealPair N g x).support) :
    ab.1 < N ^ 2 ∧ ab.2 < N ^ 2 := by
  cases z
  · simp only [Bool.false_eq_true, ite_false, seddhRealPair, PMF.mem_support_map_iff] at h
    obtain ⟨r, _, rfl⟩ := h
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  · simp only [ite_true, seddhRandomPair, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨r, _, s, _, a, _, rfl⟩ := h
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

private theorem chainStepDrawLaw_bind_challenge (S : SimulatorContext) (below : ℕ → PMF ℕ)
    (N g h : ℕ) (ab : PMF Pair) :
    ab.bind (fun c => chainStepDrawLaw S below N g h (PMF.pure c)) =
      chainStepDrawLaw S below N g h ab := by
  let E := Probability.PMF.piFin (fun _ : Fin (S.p.M S.L - 1) => uniformRange (2 ^ S.p.ell))
  let R := Probability.PMF.piFin (fun _ : Fin (S.p.U S.L - 1) => rangeTripleLaw below N)
  unfold chainStepDrawLaw
  change (ab.bind fun c => E.bind fun rest => R.bind fun ranges => (PMF.pure c).map _) =
    E.bind (fun rest => R.bind fun ranges => ab.map _)
  rw [PMF.bind_comm ab E]
  congr 1
  funext rest
  rw [PMF.bind_comm ab R]
  simp only [PMF.map, Function.comp_def, PMF.pure_bind]

/-- At the canonical length the decoded exact DDH simulator law is the adjacent hybrid. -/
theorem chainStepEncodedLaw_eq_hybrid
    (S : SimulatorContext) (P : PrimeSampler) (lam : ℕ) (hp : S.p = SE.params lam)
    (ht : SE.SetupTests lam) (htP : S.p.t ∈ P.lengths) (z : Bool) :
    chainStepEncodedLaw S uniformRange
        (if z then seddhRandom P seT S.p.ell else seddhReal P seT S.p.ell) =
      levelledHybridLaw P lam S.L S.b (if z then S.j - 1 else S.j) := by
  have hlen : seT S.p.ell = S.p.t := hp ▸ Lib.SECycle.params_seT_of_tests ht
  have htest : paramsTestsPass lam ∧ (SE.params lam).t ∈ P.lengths := ⟨decide_eq_true ht, hp ▸ htP⟩
  let tOf (_ : ℕ) := S.p.t
  have hsample : (if z then seddhRandom P seT S.p.ell else seddhReal P seT S.p.ell) =
      (seddhSetup P tOf S.p.ell).bind fun (N, g, x) =>
        (if z then seddhRandomPair N g else seddhRealPair N g x).map fun (A, B) =>
          encSEDDHInput S.p.t (N, g, publicPower N g x, A, B) := by
    cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true, seddhReal, seddhRandom,
      seddhSetup, hlen, tOf]
  have hword : chainStepEncodedLaw S uniformRange
        (if z then seddhRandom P seT S.p.ell else seddhReal P seT S.p.ell) =
      (seddhSetup P tOf S.p.ell).bind fun (N, g, x) =>
        chainStepDrawLaw S uniformRange N g (publicPower N g x)
          (if z then seddhRandomPair N g else seddhRealPair N g x) := by
    unfold chainStepEncodedLaw
    rw [hsample, PMF.bind_bind]
    apply PMF.bind_congr_on_support
    rintro ⟨N, g, x⟩ hs
    obtain ⟨hm, gamma, hg⟩ := Lib.SECycle.seddhSetup_support (show tOf S.p.ell ∈ P.lengths from htP) hs
    have hN := pos_of_isModulus hm
    let _ : NeZero (N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    conv_rhs => rw [← chainStepDrawLaw_bind_challenge]
    apply PMF.bind_congr_on_support
    rintro ⟨A, B⟩ hAB
    have ⟨hA, hB⟩ := challengeLaw_residues_lt z hAB
    have hsquare := Lib.SECycle.modulus_squared_lt_word_bound hm
    have hNw := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hsquare
    have hg' : g < N ^ 2 := by rw [hg]; exact ZMod.val_lt _
    have hRead (i : Fin 5) := ddhField_eq S.p.t N g (publicPower N g x) A B i hNw
      (hg'.trans hsquare) ((ZMod.val_lt _).trans hsquare)
      (hA.trans hsquare) (hB.trans hsquare)
    simp only [hRead]
    rfl
  rw [hword, seddhSetup, levelledHybridLaw, ite_eq_left htest]
  rw [PMF.bind_bind]
  change (exactSetupLaw P S.p.t).bind _ = _
  conv_rhs => rw [← hp]
  apply PMF.bind_congr_on_support
  rintro ⟨N, gamma⟩ hs
  have hN := pos_of_isModulus (Lib.SECycle.exactSetupLaw_support htP hs).1
  rw [PMF.bind_map]
  exact exact_chainStepDrawLaw S z N gamma hN

/-- The exact and capped continuations are close on the common DDH support. -/
theorem chainStepEncodedLaw_close (S : SimulatorContext) (P : PrimeSampler) (lam : ℕ)
    (hp : S.p = SE.params lam) (ht : SE.SetupTests lam) (htP : S.p.t ∈ P.lengths) (z : Bool) :
    let input := if z then seddhRandom P seT S.p.ell else seddhReal P seT S.p.ell
    CloseTo (chainStepEncodedLaw S (reservedDraw S.p.t) input)
      (chainStepEncodedLaw S uniformRange input)
      (ENNReal.ofReal (3 * (S.p.U S.L - 1 : ℕ) * rangeDrawError S.p.t)) := by
  have hlen : seT S.p.ell = S.p.t := hp ▸ Lib.SECycle.params_seT_of_tests ht
  have htP' : seT S.p.ell ∈ P.lengths := hlen.symm ▸ htP
  have ht64 : 64 ≤ S.p.t := hp.symm ▸ ht.t_ge
  dsimp only [chainStepEncodedLaw]
  apply CloseTo.bind_right
  intro word hw
  have hsupport : word ∈ (seddhReal P seT S.p.ell).support ∪
      (seddhRandom P seT S.p.ell).support := by
    cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw
    · exact Or.inl hw
    · exact Or.inr hw
  have hm : IsModulus S.p.t (ddhField S.p.t word 0) := by
    simpa only [hlen] using (ddhFields_bounds (tOf := seT) htP' hsupport).1
  exact chainStepDrawLaw_close S hm ht64 _

end LevelledHE.Lib.SEParamsAlt

end
