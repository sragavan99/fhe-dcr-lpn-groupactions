module

public import LevelledHE.Lib.Security.PaillierStep
public import LevelledHE.Lib.SecureAlt.PaillierStepDraw
public import LevelledHE.Lib.Samplers.Prime

/-! Extract the modulus at a single place from KeyGen's modulus table. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepTable.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

/-- Draw the boundary and inner tables, allowing one distinguished draw. -/
def drawModulusTable {α : Type} (L Γ : ℕ) (s : ModulusPlace)
    (ordinary selected : DrawComp α) : DrawComp (List α × List (List α)) := do
  let boundary ← (List.range (L + 1)).mapM fun i =>
    if ModulusPlace.boundary i = s then selected else ordinary
  let inner ← (List.range L).mapM fun i =>
    (List.range Γ).mapM fun h => if ModulusPlace.inner i h = s then selected else ordinary
  pure (boundary, inner)

theorem drawModulusTable_same {α : Type} (L Γ : ℕ) (s : ModulusPlace) (p : DrawComp α) :
    drawModulusTable L Γ s p p = (do
      let boundary ← (List.range (L + 1)).mapM fun _ => p
      let inner ← (List.range L).mapM fun _ => (List.range Γ).mapM fun _ => p
      pure (boundary, inner)) := by
  simp only [drawModulusTable, ite_self]

/-- Extract the draw at one physical modulus location, including its aliases. -/
theorem evalWith_drawModulusTable_factor {α σ : Type}
    (o : SamplerRequest → PMF (Option ℕ)) (L Γ : ℕ) (s : ModulusPlace)
    (p q : DrawComp α) (μ : PMF σ) (f : σ → DrawComp α)
    (hp : OracleComp.evalWith o q = μ.bind fun z => OracleComp.evalWith o (f z)) :
    OracleComp.evalWith o (drawModulusTable L Γ s p q) =
      μ.bind fun z => OracleComp.evalWith o (drawModulusTable L Γ s p (f z)) := by
  cases s with
  | boundary i =>
    simp only [drawModulusTable, ModulusPlace.boundary.injEq, reduceCtorEq, ite_false,
      OracleComp.evalWith_bind]
    rw [evalWith_mapM_replace o _ List.nodup_range i (fun _ => p) q μ f hp,
      PMF.bind_bind]
  | inner i h =>
    simp only [drawModulusTable, reduceCtorEq, ite_false, ModulusPlace.inner.injEq]
    apply evalWith_bind_factor
    intro boundary
    simp only [OracleComp.evalWith_bind]
    rw [evalWith_mapM_factor o _ List.nodup_range i _ μ
      (fun z k => (List.range Γ).mapM fun l => if k = i ∧ l = h then f z else p),
      PMF.bind_bind]
    · simp only [true_and]
      exact evalWith_mapM_replace o _ List.nodup_range h (fun _ => p) q μ f hp
    · intro k _ hk z
      simp only [hk, false_and, ite_false]

theorem exactEval_drawModulusTable_dcr (L Γ t v : ℕ) (s : ModulusPlace)
    (ht : 64 ≤ t)
    (hc : (2 ^ (t - 1) : ℝ) / (2 * t) < ((Samplers.intervalPrimes t).card : ℝ)) :
    DrawComp.exactEval (drawModulusTable L Γ s (drawModulus t v) (drawModulus t v)) =
      (dcrModulusLaw t).bind fun D =>
        DrawComp.exactEval (drawModulusTable L Γ s (drawModulus t v) (pure (some D.val))) := by
  unfold DrawComp.exactEval exactRun
  apply evalWith_drawModulusTable_factor
  change DrawComp.exactEval (drawModulus t v) = _
  rw [Samplers.exact_drawModulus t v ht hc]
  rfl

/-- Supply the public modulus at the omitted place and read all other moduli from the table. -/
def readModulusTable (boundary : List (ℕ × ℕ)) (inner : List (List (ℕ × ℕ)))
    (selected : ModulusPlace) (N : ℕ) (place : ModulusPlace) : ℕ :=
  if place = selected then N
  else match place with
    | .boundary i => modOf (boundary.getD i (0, 0))
    | .inner i h => modOf ((inner.getD i []).getD h (0, 0))

end LevelledHE.Lib.Security

end
