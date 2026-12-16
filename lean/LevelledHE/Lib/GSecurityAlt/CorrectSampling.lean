module

public import LevelledHE.Defs.G.LevelledCorrectness
public import LevelledHE.Lib.GSecurity.Sampling
public import LevelledHE.Lib.GSecurity.View
import LevelledHE.Lib.GLevelled.KeySupport
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open Cslib Cslib.Probability LevelledHE.G
open LevelledHE.Lib.GSecurity (closeTo_bind_encoded closeTo_eval_pi_encoded cappedLevel_closeTo_exact
  cappedPair_closeTo_exact)
open scoped ENNReal

/-- The private group actors of the sampled levels and their public evaluation data. -/
abbrev KeySample (L J : ℕ) (X : Type) :=
  (Fin (L + 1) → ℕ) × LevelledKeyData L J X

/-- A sampled key and all fresh input ciphertexts in their original input order. -/
abbrev InputSample (L J inputs : ℕ) (X : Type) :=
  KeySample L J X × (Fin inputs → P2.PointPair X)

abbrev EvalInputs := P2.QuantumKeys × List (List Bool)

noncomputable def sampleCorrectInputs {X : Type} (p : Params) (L : ℕ) {inputs : ℕ}
    (M : LevelledActions X) (bits : Fin inputs → Bool) :
    ProbComp (InputSample L p.dictionaryList.length inputs X) := do
  let key ← sampleLevelledKey p.grid L M
  let ciphertexts ← OracleComp.pi fun i => M.pair (key.2.levels 0) (bits i)
  pure (key, ciphertexts)

private def encodeKeySample {b L J : ℕ} (D : GroupAction b) (key : KeySample L J D.Point) :
    KeySample L J (List Bool) :=
  (key.1, ⟨fun i => Lib.GSecurity.encodePointPair D (key.2.levels i),
    fun i j => Lib.GSecurity.encodePointPair D (key.2.pairs i j)⟩)

private def encodeInputSample {b L J inputs : ℕ} (D : GroupAction b)
    (sample : InputSample L J inputs D.Point) : InputSample L J inputs (List Bool) :=
  (encodeKeySample D sample.1, fun i => Lib.GSecurity.encodePointPair D (sample.2 i))

/-- Erase intermediate secrets and retain the raw words used by Eval and Dec. -/
def correctInputWords {b L J inputs : ℕ} {X : Type} (pp : List Bool) (encode : X → List Bool)
    (sample : InputSample L J inputs X) : EvalInputs :=
  (levelledKeyWords b pp encode sample.1.2 (sample.1.1 (Fin.last L)),
    List.ofFn fun i => encode (sample.2 i).1 ++ encode (sample.2 i).2)

private theorem correctInputWords_encode {b L J inputs : ℕ} (D : GroupAction b)
    (sample : InputSample L J inputs D.Point) :
    correctInputWords (b := b) D.pp id (encodeInputSample D sample) =
      correctInputWords (b := b) D.pp D.pointWord sample := rfl

private theorem cappedPair_closeTo_four {b : ℕ} (F : ActionFamily) (D : GroupAction b)
    (hAct : ActBound F.act D) (xy : P2.PointPair D.Point) (bit : Bool) :
    let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (M.pair (Lib.GSecurity.encodePointPair D xy) bit))
      ((ProbComp.eval ((LevelledActions.exact D).pair xy bit)).map
        (Lib.GSecurity.encodePointPair D)) (4 * ENNReal.ofReal (actionError b)) := by
  exact (cappedPair_closeTo_exact F D hAct xy bit).mono
    (mul_le_mul_left (by norm_num : (3 : ℝ≥0∞) ≤ 4) _)

private theorem cappedKey_closeTo_exact (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hAct : ActBound F.act D) :
    let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    let ε := ENNReal.ofReal (actionError p.b)
    CloseTo (ProbComp.eval (sampleLevelledKey p.grid L M))
      ((ProbComp.eval (sampleLevelledKey p.grid L (LevelledActions.exact D))).map (encodeKeySample D))
      ((L + 1 : ℕ) * (4 * ε) + (L : ℝ≥0∞) * ((p.dictionaryList.length : ℝ≥0∞) * (4 * ε))) := by
  dsimp only
  simp only [sampleLevelledKey, OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pure]
  have hlevel := closeTo_eval_pi_encoded (k := L + 1)
    (X := fun _ => ℕ × P2.PointPair (List Bool)) (Y := fun _ => ℕ × P2.PointPair D.Point)
    (encode := fun _ x => (x.1, Lib.GSecurity.encodePointPair D x.2))
    (fun _ : Fin (L + 1) => cappedLevel_closeTo_exact F D hAct)
  apply closeTo_bind_encoded hlevel
  intro levels _
  let J := p.dictionaryList.length
  let ε := ENNReal.ofReal (actionError p.b)
  have hrow (i : Fin L) :=
    closeTo_eval_pi_encoded (k := J) (X := fun _ => P2.PointPair (List Bool))
      (Y := fun _ => P2.PointPair D.Point) (ε := 4 * ε)
      (encode := fun _ => Lib.GSecurity.encodePointPair D)
      (fun j : Fin J => cappedPair_closeTo_four F D hAct (levels i.succ).2
        (monomialBit (levels i.castSucc).1 (p.dictionaryList.get j)))
  have hrows := closeTo_eval_pi_encoded (k := L)
    (X := fun _ => Fin J → P2.PointPair (List Bool)) (Y := fun _ => Fin J → P2.PointPair D.Point)
    (ε := (J : ℝ≥0∞) * (4 * ε))
    (encode := fun _ pairs j => Lib.GSecurity.encodePointPair D (pairs j)) hrow
  rw [← add_zero (a := (L : ℝ≥0∞) * ((J : ℝ≥0∞) * (4 * ε)))]
  apply closeTo_bind_encoded hrows
  intro pairs _
  rw [PMF.pure_map]
  exact CloseTo.refl _

private theorem cappedInputs_closeTo_exact (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hAct : ActBound F.act D) {inputs : ℕ} (bits : Fin inputs → Bool)
    (hJ : p.dictionaryList.length = p.J) :
    let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    CloseTo (ProbComp.eval (sampleCorrectInputs p L M bits))
      ((ProbComp.eval (sampleCorrectInputs p L (LevelledActions.exact D) bits)).map (encodeInputSample D))
      (ENNReal.ofReal (levelledSamplingCalls p L inputs * actionError p.b)) := by
  dsimp only
  let ε := ENNReal.ofReal (actionError p.b)
  let J := p.dictionaryList.length
  have htotal : ((L + 1 : ℕ) : ℝ≥0∞) * (4 * ε) +
      (L : ℝ≥0∞) * ((J : ℝ≥0∞) * (4 * ε)) + (inputs : ℝ≥0∞) * (4 * ε) ≤
      ENNReal.ofReal (levelledSamplingCalls p L inputs * actionError p.b) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    change _ ≤ (levelledSamplingCalls p L inputs : ℝ≥0∞) * ε
    calc
      _ = ((4 * ((L + 1) + L * J + inputs) : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
      _ ≤ _ := by
        have hcount : 4 * ((L + 1) + L * J + inputs) ≤ levelledSamplingCalls p L inputs := by
          unfold levelledSamplingCalls
          rw [← hJ]
          change _ ≤ 4 * ((L + 1) * (J + 1) + inputs)
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        exact mul_le_mul_left (by exact_mod_cast hcount :
          ((4 * ((L + 1) + L * J + inputs) : ℕ) : ℝ≥0∞) ≤ levelledSamplingCalls p L inputs) ε
  apply CloseTo.mono _ htotal
  simp only [sampleCorrectInputs, ProbComp.eval_bind, ProbComp.eval_pure]
  apply closeTo_bind_encoded (cappedKey_closeTo_exact F p L D hAct)
  intro key _
  have hpairs := closeTo_eval_pi_encoded (k := inputs) (X := fun _ => P2.PointPair (List Bool))
    (Y := fun _ => P2.PointPair D.Point) (ε := 4 * ε)
    (encode := fun _ => Lib.GSecurity.encodePointPair D)
    (fun i => cappedPair_closeTo_four F D hAct (key.2.levels 0) (bits i))
  rw [← add_zero (a := (inputs : ℝ≥0∞) * (4 * ε))]
  apply closeTo_bind_encoded hpairs
  intro pairs _
  rw [PMF.pure_map]
  exact CloseTo.refl _

/-- The ordinary experiment's preparatory samplers at a fixed description. -/
noncomputable def actualCorrectInputs (F : ActionFamily) (p : Params) (L : ℕ)
    (pp : List Bool) (bits : List Bool) : PMF EvalInputs :=
  (ProbComp.eval (levelledKeyGenWithDescription F p L pp)).bind fun keys =>
    (ProbComp.eval (bits.mapM (levelledEnc F p keys.publicKey))).map fun ciphertexts =>
      (keys, ciphertexts)

private theorem cappedKey_level_width (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (key : KeySample L p.dictionaryList.length (List Bool))
    (hkey : key ∈ (ProbComp.eval (sampleLevelledKey p.grid L
      (cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)))).support) :
    (key.2.levels 0).1.length = D.pointBits ∧ (key.2.levels 0).2.length = D.pointBits := by
  exact (Lib.GLevelled.cappedKey_support_width F D p.grid key hkey).1 0

private theorem actualCorrectInputs_eq_capped (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) {inputs : ℕ} (bits : Fin inputs → Bool) :
    let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
    actualCorrectInputs F p L D.pp (List.ofFn bits) =
      (ProbComp.eval (sampleCorrectInputs p L M bits)).map (correctInputWords (b := p.b) D.pp id) := by
  dsimp only
  simp only [actualCorrectInputs, levelledKeyGenWithDescription, F.inspectSpec p.b D.pp D hD,
    sampleCorrectInputs, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]
  apply Probability.PMF.bind_congr_on_support
  intro key hkey
  have hwidth := cappedKey_level_width F p L D key hkey
  let M := cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  let pair (i : Fin inputs) := M.pair (key.2.levels 0) (bits i)
  let word (xy : P2.PointPair (List Bool)) := xy.1 ++ xy.2
  have henc (bit : Bool) : levelledEnc F p
      (levelledKeyWords p.b D.pp id key.2 (key.1 (Fin.last L))).publicKey bit =
        word <$> M.pair (key.2.levels 0) bit := by
    simp only [levelledKeyWords, levelledEnc,
      Lib.GSecurity.readLevelledPublicKey_of_lengths D _ _ hwidth.1 hwidth.2,
      map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have hinput : (ProbComp.eval ((List.ofFn bits).mapM
      (levelledEnc F p (levelledKeyWords p.b D.pp id key.2 (key.1 (Fin.last L))).publicKey))) =
      (ProbComp.eval (OracleComp.pi pair)).map (fun cts => List.ofFn fun i => word (cts i)) := by
    have hlist : List.ofFn bits = (List.finRange inputs).map bits := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      rfl
    have hpointwise : (levelledEnc F p
        (levelledKeyWords p.b D.pp id key.2 (key.1 (Fin.last L))).publicKey ∘ bits) =
          fun i => word <$> pair i := funext fun i => henc (bits i)
    rw [hlist, List.mapM_map, hpointwise, ← ProbComp.eval_pi_map_ofFn, ProbComp.eval_pi_map,
      PMF.map_comp]
    rfl
  rw [hinput, PMF.map_comp]
  change _ = (ProbComp.eval (OracleComp.pi pair)).bind (fun cts => PMF.pure _)
  rfl

/-- At a successful description the cost of coupling every classical call in KeyGen and all
fresh encryptions is the sampling term of the correctness bound. -/
theorem actualCorrectInputs_closeTo_exact (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    {inputs : ℕ} (bits : Fin inputs → Bool) (hJ : p.dictionaryList.length = p.J) :
    CloseTo (actualCorrectInputs F p L D.pp (List.ofFn bits))
      ((ProbComp.eval (sampleCorrectInputs p L (LevelledActions.exact D) bits)).map
        (correctInputWords (b := p.b) D.pp D.pointWord))
      (ENNReal.ofReal (levelledSamplingCalls p L inputs * actionError p.b)) := by
  rw [actualCorrectInputs_eq_capped F p L D hD bits]
  have h := (cappedInputs_closeTo_exact F p L D hAct bits hJ).map
    (correctInputWords (b := p.b) D.pp id)
  simpa only [PMF.map_comp, Function.comp_def, correctInputWords_encode] using h

end LevelledHE.Lib.GSecurityAlt

end
