module

public import LevelledHE.Statements.lem_g_closed_lane
public import LevelledHE.Lib.GClosed.Lanes

@[expose] public section

namespace LevelledHE

open G LevelledHE.Lib.GClosed Filter
open scoped NNReal

theorem closedLane_of_ready (F : ActionFamily) (p : Params)
    (hP : EvalParametersReady p) (hF : F.BoundsHoldAt p.b)
    (D : GroupAction p.b) (key : ClosedKey p) (hkey : key.GoodFor F D) :
  let succeeds := fun proc bit bound => LaneSucceeds D proc key.secret bit bound
  let gate := fun (capacity : ℕ) (input : EvalLaneInput p.grid) =>
    (⟨_, evalGateLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (key.rawEvalKey D.pointBits).pairs input⟩ : P2.Procedure p.b D.pointBits (Lane p.grid))
  (∀ bit (pair : P2.PointPair D.Point) capacity,
    HasHiddenShift D pair ((key.secret : D.Group) + (P2.bitNat bit : D.Group)) →
    succeeds ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity
      (encodePointPair D pair)⟩ bit (74 / 100)) ∧
  (∀ (left right : List (Lane p.grid)) (bit bit' : Bool) capacity,
    (∃ k : ℕ, left.length = 2 ^ k) → (∃ k : ℕ, right.length = 2 ^ k) →
    closedGoodBundle key.secret bit left → closedGoodBundle key.secret bit' right →
    (EvalLaneInput.nand left right).selectionBits ≤ capacity →
    succeeds (gate capacity (.nand left right)) (!(bit && bit')) (73 / 100)) ∧
  (∀ (bundle : List (Lane p.grid)) (bit : Bool) capacity,
    (∃ k : ℕ, bundle.length = 2 ^ k) → closedGoodBundle key.secret bit bundle →
    (EvalLaneInput.identity bundle).selectionBits ≤ capacity →
    succeeds (gate capacity (.identity bundle)) bit (73 / 100)) := by
  dsimp only
  let a : D.Group := key.secret
  have ha : a.val = key.secret := by
    rw [show a.val = key.secret % D.order from ZMod.val_natCast _ _,
      Nat.mod_eq_of_lt hkey.2.2.1]
  have hD := hkey.2.1
  obtain ⟨pairs, hraw, hshift⟩ := closedKey_rawPairs hkey
  have hshifts (j : Fin p.dictionaryList.length) : HasHiddenShift D (pairs j)
      (a + (P2.bitNat (monomialBit a.val (p.dictionaryList.get j)) : D.Group)) := by
    rw [ha]
    exact hshift j
  constructor
  · intro bit pair capacity hs
    have h := initialLane_correct F p D hP hF hD a bit pair capacity hs
    have hval : LaneSucceeds D
        ⟨_, evalInitialLaneProgramIn p.grid D.order D.pointBits p.J p.v capacity (encodePointPair D pair)⟩
        key.secret bit (74 / 100) := ha ▸ h
    exact hval
  · constructor
    · intro left right bit bit' capacity hleft hright hgleft hgright hfit
      rw [hraw, ← ha]
      exact nandLane_correct F p D hP hF hD a a pairs hshifts left right bit bit' capacity
        hleft hright (ha.symm ▸ hgleft) (ha.symm ▸ hgright) hfit
    · intro bundle bit capacity hpow hgood hfit
      rw [hraw, ← ha]
      exact identityLane_correct F p D hP hF hD a a pairs hshifts bundle bit capacity
        hpow (ha.symm ▸ hgood) hfit

theorem lem_g_closed_lane : Statements.lem_g_closed_lane := by
  intro F
  obtain ⟨_, _, _, _, _, _, bound⟩ := lem_g_params
  filter_upwards [eventually_evalParametersReady, bound F] with lam hP hF
  exact closedLane_of_ready F (G.params lam) hP hF

end LevelledHE
end
