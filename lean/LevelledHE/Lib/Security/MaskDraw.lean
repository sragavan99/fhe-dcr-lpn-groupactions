module

public import LevelledHE.Lib.Security.Slots
public import LevelledHE.Lib.SecureAlt.ExactSamplers
import LevelledHE.Lib.SecureAlt.PaillierStepDraw

/-! Exact mask draws and their extraction from a list of independent draws. -/

/-! Adapted from the first version’s `Lib/Secure/MaskDraw.lean`. -/

@[expose] public section

open LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

namespace LevelledHE.Lib.Security

open Cslib Cslib.Probability
open scoped Matrix

/-- The public matrix and vector at one prime. -/
abbrev MaskOutput := List (List ℕ) × List ℕ

/-- The shift represented by the source exponent's bits, in row order. -/
def maskShift (t : ℕ) (x : ℕ → Bool) : List ℕ :=
  List.ofFn fun i : Fin (4 * t) => if x i then 1 else 0

/-- Least representatives for the public matrix and vector. -/
def maskOutputOfField (r k d : ℕ)
    (z : Matrix (Fin k) (Fin d) (ZMod r) × (Fin k → ZMod r)) : MaskOutput :=
  (List.ofFn fun i => List.ofFn fun j => (z.1 i j).val,
    List.ofFn fun i => (z.2 i).val)

/-- The independent matrix and response for a single mask challenge. -/
noncomputable def maskOutputLaw (r k d : ℕ) [NeZero r] (τ : ℝ) (w : ℕ)
    (kept : Bool) (shift : List ℕ) : PMF MaskOutput :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A =>
    if kept then (cappedMask r τ d w).map fun f =>
      maskOutputOfField r k d (A, A *ᵥ f + vecOfList r k shift)
    else (PMF.uniformOfFintype (Fin k → ZMod r)).map fun u =>
      maskOutputOfField r k d (A, u)

private theorem vecOfList_maskShift (r t : ℕ) [NeZero r] (x : ℕ → Bool) :
    vecOfList r (4 * t) (maskShift t x) = fun i : Fin (4 * t) => if x i then (1 : ZMod r) else 0 := by
  funext i
  simp only [vecOfList, maskShift, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left i.isLt, Option.getD_some]
  cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one]

/-- The projected exact draw is the real or uniform mask challenge according to the cut. -/
theorem exactEval_drawHybridMask_public (h : Statements.lem_samplers)
    (S : LevelledSetup) (n r : ℕ) [NeZero r] (hTests : S.Tests n)
    (hr : r ∈ rList (S.tp n)) (x : ℕ → Bool) (kept : Bool) :
    let P := S.prm n
    DrawComp.exactEval ((fun m => (m.1, m.2.2) : _ → MaskOutput) <$>
      drawHybridMask P r x kept) =
      maskOutputLaw r (4 * P.t) (P.d r) (P.tau r) (P.w r) kept (maskShift P.t x) := by
  dsimp only
  let P := S.prm n
  have hr' := (mem_parameter_Rlist_iff S n r).mp hr
  have hprime := prime_of_mem_transition_rList S n r hr
  have hA := SecureAlt.exactEval_drawFieldMatrix_eq_uniform h P.t r (4 * P.t) (P.d r) hprime
  have hu := SecureAlt.exactEval_drawFieldVector_eq_uniform h P.t r (4 * P.t) hprime
  have hf := SecureAlt.exactEval_capMask_drawNoise h S.alpha S.theta S.delta' n r
    hTests.t_ge hr' (hTests.tau_lt r hr')
  simp only [drawHybridMask, DrawComp.exactEval, exactRun, OracleComp.evalWith_bind,
    OracleComp.evalWith_map] at hA hu hf ⊢
  rw [hA, PMF.map_bind, PMF.bind_map, maskOutputLaw]
  apply congrArg (PMF.bind _)
  funext A
  simp only [Function.comp_apply]
  cases kept
  · simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
      OracleComp.evalWith_pure, PMF.map_bind, PMF.pure_map, maskOutputOfField]
    change (OracleComp.evalWith (fun q : SamplerRequest => q.sampler.exact)
      ((List.range (4 * P.t)).mapM fun _ => drawField P.t r)).map _ = _
    rw [hu, PMF.map_comp]
    rfl
  · simp only [↓reduceIte, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      PMF.map_bind, PMF.pure_map]
    let encode := fun f : List ℕ =>
      (List.ofFn fun i => List.ofFn fun j => (A i j).val,
        maskedExponent P.t r (List.ofFn fun i => List.ofFn fun j => (A i j).val) f x)
    let noise := OracleComp.evalWith (fun q : SamplerRequest => q.sampler.exact)
      ((List.range (P.d r)).mapM fun _ => drawNoise P.t r (tauExp P r))
    have hf' : noise.map (capMask (P.w r)) =
        (cappedMask r (P.tau r) (P.d r) (P.w r)).map (fun f => List.ofFn fun i => (f i).val) := hf
    change noise.map (encode ∘ capMask (P.w r)) = _
    rw [← PMF.map_comp, hf', PMF.map_comp]
    simp only [Function.comp_def, vecOfList_maskShift, maskOutputOfField, encode,
      SecureAlt.maskedExponent_ofFn_val, Pi.add_apply]
    rfl

/-- Exact evaluation preserves binding. -/
theorem exactEval_bind {α β : Type} (p : DrawComp α) (f : α → DrawComp β) :
    DrawComp.exactEval (p >>= f) = (DrawComp.exactEval p).bind fun x => DrawComp.exactEval (f x) :=
  OracleComp.evalWith_bind _ _ _

/-- Exact evaluation preserves a pure result. -/
theorem exactEval_pure {α : Type} (x : α) :
    DrawComp.exactEval (pure x : DrawComp α) = PMF.pure x :=
  OracleComp.evalWith_pure (fun q : SamplerRequest => q.sampler.exact) x

/-- Exact evaluation preserves mapping. -/
theorem exactEval_map {α β : Type} (p : DrawComp α) (f : α → β) :
    DrawComp.exactEval (f <$> p) = (DrawComp.exactEval p).map f :=
  OracleComp.evalWith_map _ _ _

/-- A pointwise change to a selected draw modifies just that entry of the list law. -/
theorem exactEval_range_mapM_modify {β : Type} (m j : ℕ) (f g : ℕ → DrawComp β)
    (patch : β → β)
    (hselected : DrawComp.exactEval (f j) = (DrawComp.exactEval (g j)).map patch)
    (hrest : ∀ i < m, i ≠ j → f i = g i) :
    DrawComp.exactEval ((List.range m).mapM f) =
      (DrawComp.exactEval ((List.range m).mapM g)).map (fun ys => ys.modify j patch) := by
  induction m generalizing j f g with
  | zero => simp [exactEval_pure]
  | succ m ih =>
    simp only [List.range_succ_eq_map, List.mapM_cons, List.mapM_map,
      exactEval_bind, exactEval_pure]
    cases j with
    | zero =>
      have ht : (List.range m).mapM (f ∘ Nat.succ) =
          (List.range m).mapM (g ∘ Nat.succ) :=
        SecureAlt.listMapM_congr _ fun i hi => hrest _ (Nat.succ_lt_succ (List.mem_range.mp hi))
          (Nat.succ_ne_zero i)
      rw [ht]
      rw [hselected, PMF.bind_map, PMF.map_bind]
      apply congrArg (PMF.bind (DrawComp.exactEval (g 0)))
      funext a
      rw [PMF.map_bind]
      simp only [PMF.pure_map, List.modify_zero_cons, Function.comp_apply]
    | succ j =>
      have hhead := hrest 0 (Nat.zero_lt_succ m) (Nat.zero_ne_add_one j)
      rw [hhead, PMF.map_bind]
      apply congrArg (PMF.bind (DrawComp.exactEval (g 0)))
      funext a
      rw [ih j (f ∘ Nat.succ) (g ∘ Nat.succ) hselected
        (fun i hi hne => hrest _ (Nat.succ_lt_succ hi) (fun e => hne (Nat.succ.inj e))),
        PMF.bind_map, PMF.map_bind]
      simp only [PMF.pure_map, List.modify_succ_cons]
      rfl

/-- Extract an independent draw at the selected position and patch the remaining output. -/
theorem exactEval_range_mapM_factor_modify {β γ : Type} (m j : ℕ)
    (f g : ℕ → DrawComp β) (μ : PMF γ) (patch : γ → β → β)
    (hselected : DrawComp.exactEval (f j) = μ.bind (fun z =>
      (DrawComp.exactEval (g j)).map (patch z)))
    (hrest : ∀ i < m, i ≠ j → f i = g i) :
    DrawComp.exactEval ((List.range m).mapM f) =
      μ.bind fun z => (DrawComp.exactEval ((List.range m).mapM g)).map
        (fun ys => ys.modify j (patch z)) := by
  let g' (z : γ) (i : ℕ) := if i = j then patch z <$> g i else g i
  have hselected' : DrawComp.exactEval (f j) = μ.bind
      (fun z => DrawComp.exactEval (g' z j)) := by
    simpa only [g', ↓reduceIte, exactEval_map] using hselected
  have hrest' (i : ℕ) (hi : i ∈ List.range m) (hne : i ≠ j) (z : γ) :
      f i = g' z i := by
    simpa only [g', ite_eq_right hne] using hrest i (List.mem_range.mp hi) hne
  have h := SecureAlt.evalWith_mapM_factor (fun q : SamplerRequest => q.sampler.exact)
    (List.range m) List.nodup_range j f μ g' hselected' hrest'
  change DrawComp.exactEval ((List.range m).mapM f) =
    μ.bind (fun z => DrawComp.exactEval ((List.range m).mapM (g' z))) at h
  rw [h]
  apply congrArg (PMF.bind μ)
  funext z
  apply exactEval_range_mapM_modify
  · simp only [g', ↓reduceIte, exactEval_map]
  · intro i _ hne
    simp only [g', ite_eq_right hne]

/-- Enumerating a list can be written as a traversal of its index range. -/
theorem zipIdx_eq_range_map_getD {α : Type} (xs : List α) (a : α) :
    xs.zipIdx = (List.range xs.length).map fun i => (xs.getD i a, i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have hi : i < xs.length := by simpa only [List.length_zipIdx] using h₁
    simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ hi]

end LevelledHE.Lib.Security

end
