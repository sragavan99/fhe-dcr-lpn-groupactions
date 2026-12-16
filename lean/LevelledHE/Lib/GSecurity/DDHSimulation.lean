module

public import LevelledHE.Lib.GInfraAlt.Hybrid
public import LevelledHE.Lib.GSecurity.Coupling

@[expose] public section

namespace LevelledHE.Lib.GSecurity

open Cslib Cslib.Crypto Cslib.Probability LevelledHE.G
open LevelledHE.Lib.GInfraAlt
open LevelledHE.P2 (QuantumTest)
open scoped ENNReal

/-- Every canonical DDH tuple has the common width of the family at its bit length. -/
theorem encodeDDHTuple_length (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hD : F.ValidDescription D) (tuple : DDHTuple D) :
    (encodeDDHTuple D tuple).length = ddhInputWidth F b := by
  have hpp := F.descriptionWidth b D.pp ((F.descriptionSupport b D.pp).2 ⟨D, hD⟩)
  have hp := F.pointWidth b D.pp D hD
  simp only [encodeDDHTuple, P2.encodeGADH, List.length_append, pointWord_length,
    hpp, hp, ddhInputWidth]
  omega

theorem encodeDDHTuple_take_description (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hD : F.ValidDescription D) (tuple : DDHTuple D) :
    (encodeDDHTuple D tuple).take (F.descriptionBits b) = D.pp := by
  have hpp := F.descriptionWidth b D.pp ((F.descriptionSupport b D.pp).2 ⟨D, hD⟩)
  simp only [encodeDDHTuple, P2.encodeGADH, List.append_assoc, List.take_left' hpp]

private theorem ddhPointSlices (F : ActionFamily) {b : ℕ} (D : GroupAction b)
    (hD : F.ValidDescription D) (t : DDHTuple D) :
    let start := F.descriptionBits b
    let width := F.pointBits b
    let point := fun i => ((encodeDDHTuple D t).drop (start + i * width)).take width
    (point 0, point 1, point 2, point 3) =
      (D.pointWord t.1.1, D.pointWord t.1.2, D.pointWord t.2.1, D.pointWord t.2.2) := by
  let n := F.descriptionBits b
  let w := F.pointBits b
  have hpp : D.pp.length = n :=
    F.descriptionWidth b D.pp ((F.descriptionSupport b D.pp).2 ⟨D, hD⟩)
  have h (x : D.Point) : (D.pointWord x).length = w :=
    (pointWord_length D x).trans (F.pointWidth b D.pp D hD)
  have h0 : n + 0 * w = n := by omega
  have h1 : n + 1 * w = n + w := by omega
  have h2 : n + 2 * w = n + w + w := by omega
  have h3 : n + 3 * w = n + w + w + w := by omega
  change (((encodeDDHTuple D t).drop (n + 0 * w)).take w,
    ((encodeDDHTuple D t).drop (n + 1 * w)).take w,
    ((encodeDDHTuple D t).drop (n + 2 * w)).take w,
    ((encodeDDHTuple D t).drop (n + 3 * w)).take w) = _
  rw [h0, h1, h2, h3]
  simp only [encodeDDHTuple, P2.encodeGADH, List.append_assoc]
  simp only [← List.drop_drop, List.drop_left' hpp, List.drop_left' (h _),
    List.take_left' (h _), List.take_of_length_le (h t.2.2).le]

/-- The simulation parser recovers the public fields of a canonically encoded tuple. -/
theorem levelledDDHSimulation_encodeDDHTuple (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (tuple : DDHTuple D)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool) :
    levelledDDHSimulation F p L step bit (encodeDDHTuple D tuple) =
      ProbComp.eval (sampleLevelledHybrid p L
        (cappedLevelledActions F p.b D.pp D.order D.pointBits (D.pointWord D.basePoint))
        D.pp id step.index bit
        (some ⟨step, encodePointPair D tuple.1, encodePointPair D tuple.2⟩)) := by
  simp only [levelledDDHSimulation, encodeDDHTuple_take_description F D hD tuple,
    F.inspectSpec p.b D.pp D hD]
  have hs := ddhPointSlices F D hD tuple
  dsimp only at hs
  have h0 := congrArg Prod.fst hs
  have h1 := congrArg (fun x => x.2.1) hs
  have h2 := congrArg (fun x => x.2.2.1) hs
  have h3 := congrArg (fun x => x.2.2.2) hs
  dsimp only at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  rfl

private theorem closeTo_ddhSimulation_at (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    (hJ : p.dictionaryList.length = p.J) (law : PMF (DDHTuple D)) :
    CloseTo ((law.map (encodeDDHTuple D)).bind (levelledDDHSimulation F p L step bit))
      (law.bind fun t => ProbComp.eval (sampleLevelledHybrid p L (LevelledActions.exact D)
        D.pp D.pointWord step.index bit (some ⟨step, t.1, t.2⟩)))
      (ENNReal.ofReal (levelledSamplingError p L)) := by
  rw [PMF.bind_map]
  apply CloseTo.bind_right
  intro tuple _
  rw [Function.comp_apply, levelledDDHSimulation_encodeDDHTuple F p L D hD]
  exact cappedHybrid_closeTo_exact F p L D hAct step.index bit
    (some ⟨step, tuple.1, tuple.2⟩) hJ

theorem closeTo_ddhRealSimulation (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    (hJ : p.dictionaryList.length = p.J) :
    CloseTo ((ddhRealAt D).bind (levelledDDHSimulation F p L step bit))
      (levelledHybridLaw p L D step.index bit) (ENNReal.ofReal (levelledSamplingError p L)) := by
  rw [← ddhTupleReal_map_encode D, ← ddhTupleReal_bind_sampleHybrid p L D step bit]
  exact closeTo_ddhSimulation_at F p L D hD hAct step bit hJ (ddhTupleReal D)

theorem closeTo_ddhRandomSimulation (F : ActionFamily) (p : Params) (L : ℕ)
    (D : GroupAction p.b) (hD : F.ValidDescription D) (hAct : ActBound F.act D)
    (step : LevelledHybridStep L p.dictionaryList.length) (bit : Bool)
    (hJ : p.dictionaryList.length = p.J) :
    CloseTo ((ddhRandomAt D).bind (levelledDDHSimulation F p L step bit))
      (levelledHybridLaw p L D (step.index + 1) bit) (ENNReal.ofReal (levelledSamplingError p L)) := by
  rw [← ddhTupleRandom_map_encode D, ← ddhTupleRandom_bind_sampleHybrid p L D step bit]
  exact closeTo_ddhSimulation_at F p L D hD hAct step bit hJ (ddhTupleRandom D)

end LevelledHE.Lib.GSecurity

end
