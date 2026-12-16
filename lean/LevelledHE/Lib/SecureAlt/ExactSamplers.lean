module

public import LevelledHE.Statements.lem_samplers
public import LevelledHE.Defs.Hybrids
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Pointwise

/-! Laws of the exact draws in the scheme's hybrid representation. -/

@[expose] public section

namespace LevelledHE.Lib.SecureAlt

open Cslib Cslib.Probability
open scoped ENNReal Matrix BigOperators

private theorem exactEval_query_getD (q : SamplerRequest) (a : ℕ) :
    DrawComp.exactEval (OracleComp.query (spec := fun _ : SamplerRequest => Option ℕ) q >>= fun o =>
      pure (o.getD a)) = q.sampler.exact.map (fun o => o.getD a) := by
  unfold DrawComp.exactEval exactRun
  rw [OracleComp.evalWith_bind, OracleComp.evalWith_query]
  rfl

private theorem exact_unit_option (h : Statements.lem_samplers) (t N : ℕ) [NeZero (N ^ 2)]
    (hN : IsModulus t N) :
    (SamplerRequest.unit t N).sampler.exact =
      (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu, _⟩ := h
  obtain ⟨hn, hm⟩ := hu t N hN
  let μ := PMF.uniformOfFintype (ZMod (N ^ 2))ˣ
  refine PMF.ext fun o => ?_
  cases o with
  | none =>
    rw [hn]
    symm
    exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ (fun _ _ => Option.some_ne_none _)
  | some c =>
    rw [hm]
    change (if c < N ^ 2 ∧ Nat.Coprime c N then ((N ^ 2).totient : ℝ≥0∞)⁻¹ else 0) =
      μ.map (fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) (some c)
    by_cases hc : c < N ^ 2 ∧ Nat.Coprime c N
    · let u : (ZMod (N ^ 2))ˣ := ZMod.unitOfCoprime c (hc.2.pow_right 2)
      have hu' : (u : ZMod (N ^ 2)).val = c := by
        rw [show (u : ZMod (N ^ 2)) = (c : ZMod (N ^ 2)) from ZMod.coe_unitOfCoprime _ _,
          ZMod.val_natCast_of_lt hc.1]
      rw [ite_eq_left hc,
        Cslib.Probability.PMF.map_apply_eq_of_unique μ
          (f := fun u : (ZMod (N ^ 2))ˣ => some (u : ZMod (N ^ 2)).val) (a₀ := u) (congrArg some hu')]
      · dsimp only [μ]
        rw [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]
      · intro v _ hv
        exact Units.ext (ZMod.val_injective _ ((Option.some.inj hv).trans hu'.symm))
    · rw [ite_eq_right hc]
      symm
      apply Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne
      intro u _ he
      have hv : (u : ZMod (N ^ 2)).val = c := Option.some.inj he
      apply hc
      rw [← hv]
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) _ _).mp
        (ZMod.val_coe_unit_coprime u)

theorem exactEval_drawUnit_eq_uniform (h : Statements.lem_samplers) (t N : ℕ)
    [NeZero (N ^ 2)] (hN : IsModulus t N) :
    DrawComp.exactEval (drawUnit t N) =
      (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun u : (ZMod (N ^ 2))ˣ => (u : ZMod (N ^ 2)).val) := by
  rw [drawUnit, exactEval_query_getD, exact_unit_option h t N hN, PMF.map_comp]
  rfl

private theorem exact_field_option (h : Statements.lem_samplers) (t r : ℕ)
    [NeZero r] (hr : r.Prime) :
    (SamplerRequest.field t r).sampler.exact =
      (PMF.uniformOfFintype (ZMod r)).map (fun a => some a.val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf⟩ := h
  obtain ⟨hn, hm⟩ := hf t r hr
  let μ := PMF.uniformOfFintype (ZMod r)
  refine PMF.ext fun o => ?_
  cases o with
  | none =>
    rw [hn]
    symm
    exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ (fun _ _ => Option.some_ne_none _)
  | some a =>
    rw [hm]
    change (if a < r then (r : ℝ≥0∞)⁻¹ else 0) = μ.map (fun a => some a.val) (some a)
    by_cases ha : a < r
    · rw [ite_eq_left ha,
        Cslib.Probability.PMF.map_apply_eq_of_unique μ (f := fun a => some a.val)
          (a₀ := (a : ZMod r)) (congrArg some (ZMod.val_natCast_of_lt ha))]
      · dsimp only [μ]
        rw [PMF.uniformOfFintype_apply, ZMod.card]
      · intro b _ hb
        exact ZMod.val_injective r ((Option.some.inj hb).trans (ZMod.val_natCast_of_lt ha).symm)
    · rw [ite_eq_right ha]
      symm
      apply Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne
      intro b _ hb
      exact ha ((Option.some.inj hb) ▸ ZMod.val_lt b)

theorem exactEval_drawField_eq_uniform (h : Statements.lem_samplers) (t r : ℕ)
    [NeZero r] (hr : r.Prime) :
    DrawComp.exactEval (drawField t r) = (PMF.uniformOfFintype (ZMod r)).map ZMod.val := by
  rw [drawField, exactEval_query_getD, exact_field_option h t r hr, PMF.map_comp]
  rfl

private theorem exactEval_mapM_const {α β γ : Type} [Finite γ] (P : DrawComp β) (μ : PMF γ)
    (encode : γ → β) (h : DrawComp.exactEval P = μ.map encode) (xs : List α) :
    DrawComp.exactEval (xs.mapM fun _ => P) =
      (PMF.pi fun _ : Fin xs.length => μ).map (fun draw => List.ofFn fun i => encode (draw i)) := by
  induction xs with
  | nil =>
    have hv : ∀ (v : Fin 0 → γ), (List.ofFn fun i => encode (v i)) = [] := by
      intro v
      exact List.ofFn_zero
    simp only [List.mapM_nil, DrawComp.exactEval, exactRun, OracleComp.evalWith_pure,
      List.length_nil, hv]
    exact (PMF.map_const _ _).symm
  | cons x xs ih =>
    simp only [DrawComp.exactEval, exactRun] at h ih ⊢
    simp only [List.mapM_cons, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
      List.length_cons]
    rw [h, ih, PMF.bind_map, Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    apply congrArg (PMF.bind μ)
    funext a
    simp only [Function.comp_apply, PMF.bind_map, PMF.map_comp]
    rw [PMF.map]
    apply congrArg (PMF.bind (PMF.pi fun _ : Fin xs.length => μ))
    funext v
    simp [Function.comp_def, List.ofFn_succ]

private theorem exactEval_range_mapM_const {β γ : Type} [Finite γ] (P : DrawComp β)
    (μ : PMF γ) (encode : γ → β) (h : DrawComp.exactEval P = μ.map encode) (n : ℕ) :
    DrawComp.exactEval ((List.range n).mapM fun _ => P) =
      (PMF.pi fun _ : Fin n => μ).map (fun draw => List.ofFn fun i => encode (draw i)) := by
  have h' := exactEval_mapM_const P μ encode h (List.range n)
  rwa [List.length_range] at h'

theorem exactEval_drawFieldVector_eq_uniform (h : Statements.lem_samplers)
    (t r d : ℕ) [NeZero r] (hr : r.Prime) :
    DrawComp.exactEval ((List.range d).mapM fun _ => drawField t r) =
      (PMF.uniformOfFintype (Fin d → ZMod r)).map
        (fun f => List.ofFn fun i => (f i).val) := by
  simpa only [Cslib.Probability.PMF.pi_uniformOfFintype] using
    exactEval_range_mapM_const (drawField t r) (PMF.uniformOfFintype (ZMod r)) ZMod.val
      (exactEval_drawField_eq_uniform h t r hr) d

theorem exactEval_drawFieldMatrix_eq_uniform (h : Statements.lem_samplers)
    (t r k d : ℕ) [NeZero r] (hr : r.Prime) :
    DrawComp.exactEval ((List.range k).mapM fun _ =>
      (List.range d).mapM fun _ => drawField t r) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).map
        (fun A => List.ofFn fun i => List.ofFn fun j => (A i j).val) := by
  have hrow := exactEval_drawFieldVector_eq_uniform h t r d hr
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      (Matrix.of : (Fin k → Fin d → ZMod r) ≃ Matrix (Fin k) (Fin d) (ZMod r)),
    PMF.map_comp]
  simp only [Function.comp_def, Matrix.of_apply]
  simpa only [Cslib.Probability.PMF.pi_uniformOfFintype] using
    (exactEval_range_mapM_const ((List.range d).mapM fun _ => drawField t r)
      (PMF.uniformOfFintype (Fin d → ZMod r)) (fun row => List.ofFn fun j => (row j).val)
      hrow k)

theorem exactEval_drawEncrypt_eq_uniform (h : Statements.lem_samplers) (t N : ℕ)
    [NeZero (N ^ 2)] (hN : IsModulus t N) (m : ℤ) :
    DrawComp.exactEval (drawEncrypt t N m) =
      (PMF.uniformOfFintype (ZMod (N ^ 2))ˣ).map
        (fun u : (ZMod (N ^ 2))ˣ => (encrypt N m (u : ZMod (N ^ 2))).val) := by
  unfold drawEncrypt
  change DrawComp.exactEval (drawUnit t N >>= fun a =>
    pure (encrypt N m (a : ZMod (N ^ 2))).val) = _
  have heval : DrawComp.exactEval (drawUnit t N >>= fun a =>
      pure (encrypt N m (a : ZMod (N ^ 2))).val) =
      (DrawComp.exactEval (drawUnit t N)).map (fun a : ℕ => (encrypt N m (a : ZMod (N ^ 2))).val) := by
    unfold DrawComp.exactEval exactRun
    rw [OracleComp.evalWith_bind]
    rfl
  rw [heval, exactEval_drawUnit_eq_uniform h t N hN, PMF.map_comp]
  simp only [Function.comp_def, ZMod.natCast_zmod_val]

private theorem length_filter_val_ne_zero (r d : ℕ) (f : Fin d → ZMod r) :
    ((List.ofFn fun i => (f i).val).filter fun a => a ≠ 0).length = hammingNorm f := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  let indices := (List.finRange d).filter fun i => decide ((f i).val ≠ 0)
  change indices.length = _
  have hn : indices.Nodup := (List.nodup_finRange d).filter _
  rw [← List.toFinset_card_of_nodup hn, hammingNorm]
  congr 1
  ext i
  simp [indices, ZMod.val_eq_zero]

theorem capMask_ofFn_val (r d w : ℕ) (f : Fin d → ZMod r) :
    capMask w (List.ofFn fun i => (f i).val) =
      List.ofFn fun i => ((if hammingNorm f ≤ w then f else 0) i).val := by
  rw [capMask, length_filter_val_ne_zero r d f, List.length_ofFn]
  by_cases h : hammingNorm f ≤ w
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h, List.ofFn_const]

theorem exactEval_capMask_drawNoise_eq (t r k d w : ℕ) [NeZero r] (τ : ℝ)
    (h : DrawComp.exactEval (drawNoise t r k) = (replacementNoise r τ).map ZMod.val) :
    DrawComp.exactEval (capMask w <$> ((List.range d).mapM fun _ => drawNoise t r k)) =
      (cappedMask r τ d w).map (fun f => List.ofFn fun i => (f i).val) := by
  have heval : DrawComp.exactEval (capMask w <$> ((List.range d).mapM fun _ => drawNoise t r k)) =
      (DrawComp.exactEval ((List.range d).mapM fun _ => drawNoise t r k)).map (capMask w) :=
    OracleComp.evalWith_map _ _ _
  rw [heval, exactEval_range_mapM_const _ _ _ h, cappedMask, replacementNoiseVec,
    PMF.map_comp, PMF.map_comp]
  exact congrArg (fun e => (PMF.pi fun _ : Fin d => replacementNoise r τ).map e)
    (funext (capMask_ofFn_val r d w))

theorem exactEval_capMask_drawNoise (h : Statements.lem_samplers)
    (α θ δ' : ℚ) (lam r : ℕ) [NeZero r]
    (ht : 64 ≤ (params α θ δ' lam).t) (hr : r ∈ (params α θ δ' lam).Rlist)
    (hτ : (params α θ δ' lam).tau r < 1 / 8) :
    let P := params α θ δ' lam
    DrawComp.exactEval (capMask (P.w r) <$>
      ((List.range (P.d r)).mapM fun _ => drawNoise P.t r (tauExp P r))) =
      (cappedMask r (P.tau r) (P.d r) (P.w r)).map (fun f => List.ofFn fun i => (f i).val) := by
  obtain ⟨_, _, _, _, hd, _⟩ := h
  exact exactEval_capMask_drawNoise_eq _ _ _ _ _ _ ((hd α θ δ' lam ht).1 r hr hτ).2.2.2

private theorem getD_ofFn_fin {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn f).getD i a = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

theorem vecOfList_ofFn_val (r d : ℕ) [NeZero r] (f : Fin d → ZMod r) :
    vecOfList r d (List.ofFn fun i => (f i).val) = f := by
  funext i
  rw [vecOfList, getD_ofFn_fin, ZMod.natCast_zmod_val]

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem zipWith_ofFn_eq {α β γ : Type} {n : ℕ}
    (op : α → β → γ) (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zipWith op (List.ofFn g) = List.ofFn fun i => op (f i) (g i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

theorem maskedExponent_ofFn_val (t r d : ℕ) [NeZero r]
    (A : Matrix (Fin (4 * t)) (Fin d) (ZMod r)) (f : Fin d → ZMod r) (x : ℕ → Bool) :
    maskedExponent t r (List.ofFn fun i => List.ofFn fun j => (A i j).val)
      (List.ofFn fun j => (f j).val) x =
    List.ofFn fun i => ((A *ᵥ f) i + (if x i then 1 else 0 : ZMod r)).val := by
  rw [maskedExponent, map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [getD_ofFn_fin, zipWith_ofFn_eq, List.sum_ofFn, ← ZMod.val_natCast,
    Matrix.mulVec_apply_eq_sum]
  congr 1
  by_cases hx : x i <;> simp [hx, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]

end LevelledHE.Lib.SecureAlt

end
