module

public import LevelledHE.Defs.G.LevelledHybrids

@[expose] public section

namespace LevelledHE.Lib.GInfraAlt

open LevelledHE.G Cslib.Probability

/-- The two pairs of points supplied by a DDH challenge, prior to word encoding. -/
abbrev DDHTuple {b : ℕ} (D : GroupAction b) :=
  P2.PointPair D.Point × P2.PointPair D.Point

/-- The real DDH tuple at a fixed semantic description. -/
noncomputable def ddhTupleReal {b : ℕ} (D : GroupAction b) : PMF (DDHTuple D) :=
  (PMF.uniformOfFintype D.Point).bind fun x =>
    (PMF.uniformOfFintype D.Group).bind fun a =>
      (PMF.uniformOfFintype D.Group).map fun r =>
        ((x, D.act a x), (D.act r x, D.act (a + r) x))

/-- The random DDH tuple at a fixed semantic description. -/
noncomputable def ddhTupleRandom {b : ℕ} (D : GroupAction b) : PMF (DDHTuple D) :=
  (PMF.uniformOfFintype D.Point).bind fun x =>
    (PMF.uniformOfFintype D.Group).bind fun a =>
      (PMF.uniformOfFintype D.Group).bind fun r =>
        (PMF.uniformOfFintype D.Group).map fun u =>
          ((x, D.act a x), (D.act r x, D.act u x))

/-- The fixed-width word sent to a distinguishing circuit. -/
def encodeDDHTuple {b : ℕ} (D : GroupAction b) (t : DDHTuple D) : List Bool :=
  encodeDDH D t.1.1 t.1.2 t.2.1 t.2.2

theorem ddhTupleReal_map_encode {b : ℕ} (D : GroupAction b) :
    (ddhTupleReal D).map (encodeDDHTuple D) = ddhRealAt D := by
  simp only [ddhTupleReal, PMF.map_bind, PMF.map_comp]
  rfl

theorem ddhTupleRandom_map_encode {b : ℕ} (D : GroupAction b) :
    (ddhTupleRandom D).map (encodeDDHTuple D) = ddhRandomAt D := by
  simp only [ddhTupleRandom, PMF.map_bind, PMF.map_comp]
  rfl

end LevelledHE.Lib.GInfraAlt
end
