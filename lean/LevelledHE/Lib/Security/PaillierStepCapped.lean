module

public import LevelledHE.Lib.Security.PaillierStepExact
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Params
import LevelledHE.Lib.Params.Scale
import LevelledHE.Lib.Lanes.DrawCount

/-! The exact simulator and its capped implementation have a common request budget. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepCapped.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Cslib.Probability LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt
open scoped ENNReal

private theorem support_index_after_collect {α β : Type}
    {possible : SamplerRequest → Set (Option ℕ)} {k : ℕ}
    {draw : ℕ → DrawComp α} {raw : List α} {collect : α → Option β} {out : List β}
    (hraw : raw ∈ OracleComp.supportWith possible ((List.range k).mapM draw))
    (hCollect : raw.mapM collect = some out) (j : ℕ) (hj : j < k) (d : β) :
    ∃ a ∈ OracleComp.supportWith possible (draw j), collect a = some (out.getD j d) := by
  have hRow := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hraw
  have hSome := List.mapM_eq_some_iff_forall₂.mp hCollect
  have hlen : raw.length = k := by simpa only [List.length_range] using hRow.length_eq.symm
  have hlen' : out.length = k := hSome.length_eq.symm.trans hlen
  have hr : j < raw.length := hlen ▸ hj
  have ho : j < out.length := hlen' ▸ hj
  have hj' : j < (List.range k).length := by simpa only [List.length_range] using hj
  have ha := Sanity.Chain.forall₂_getElem hRow j hj' hr
  have he := Sanity.Chain.forall₂_getElem hSome j hr ho
  rw [List.getD_eq_getElem _ _ ho]
  exact ⟨raw[j], by simpa only [List.getElem_range] using ha, he⟩

/-- The positions in the table of one KeyGen run. -/
def ModulusPlace.Valid (L Γ : ℕ) (place : ModulusPlace) : Prop :=
  match place with
  | .boundary i => i ≤ L
  | .inner i h => i < L ∧ h < Γ

theorem transitionModulusPlace_valid (P : SchemeParams) {L i : ℕ} (hi : i < L) (h : ℕ) :
    (transitionModulusPlace P i h).Valid L P.Gamma := by
  unfold transitionModulusPlace
  split
  · exact ⟨hi, by assumption⟩
  · exact Nat.succ_le_of_lt hi

/-- Retrieve the actual factor pair stored in a successful table. -/
def rawFactorsAt (table : List (ℕ × ℕ) × List (List (ℕ × ℕ))) : ModulusPlace → ℕ × ℕ
  | .boundary i => table.1.getD i (0, 0)
  | .inner i h => (table.2.getD i []).getD h (0, 0)

theorem rawTableModulus_eq_modOf (table : List (ℕ × ℕ) × List (List (ℕ × ℕ)))
    (place : ModulusPlace) :
    rawTableModulus table.1 table.2 place = modOf (rawFactorsAt table place) := by
  cases place <;> rfl

private theorem support_drawModulusTable_factors
    {possible : SamplerRequest → Set (Option ℕ)} {L Γ : ℕ} {selected : ModulusPlace}
    {p q : DrawComp (Option (ℕ × ℕ))} {raw : List (Option (ℕ × ℕ)) × List (List (Option (ℕ × ℕ)))}
    {table : List (ℕ × ℕ) × List (List (ℕ × ℕ))}
    (hraw : raw ∈ OracleComp.supportWith possible (drawModulusTable L Γ selected p q))
    (hCollect : collectModulusTable raw = some table) {place : ModulusPlace}
    (hp : place.Valid L Γ) :
    some (rawFactorsAt table place) ∈ OracleComp.supportWith possible
      (if place = selected then q else p) := by
  obtain ⟨hb, hi⟩ := (collectModulusTable_eq_some raw table).mp hCollect
  simp only [drawModulusTable, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hraw
  obtain ⟨boundary, hboundary, inner, hinner, rfl⟩ := hraw
  cases place with
  | boundary i =>
    have hi' : i < L + 1 := Nat.lt_succ_of_le hp
    obtain ⟨a, ha, he⟩ := support_index_after_collect hboundary hb i hi' (0, 0)
    change a = some (table.1.getD i (0, 0)) at he
    rw [he] at ha
    exact ha
  | inner i h =>
    obtain ⟨hiL, hh⟩ := hp
    obtain ⟨row, hrow, hs⟩ := support_index_after_collect hinner hi i hiL []
    obtain ⟨a, ha, he⟩ := support_index_after_collect hrow hs h hh (0, 0)
    change a = some ((table.2.getD i []).getD h (0, 0)) at he
    rw [he] at ha
    exact ha

theorem support_drawTemplateTable_factors {P : SchemeParams} {v L : ℕ} {s : PaillierSlot}
    {raw : List (Option (ℕ × ℕ)) × List (List (Option (ℕ × ℕ)))}
    {table : List (ℕ × ℕ) × List (List (ℕ × ℕ))}
    (hraw : raw ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawTemplateTable P v L s))
    (hCollect : collectModulusTable raw = some table) {place : ModulusPlace}
    (hp : place.Valid L P.Gamma) (hne : place ≠ paillierModulusPlace P s) :
    some (rawFactorsAt table place) ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawModulus P.t v) :=
  by simpa only [ite_eq_right hne] using support_drawModulusTable_factors hraw hCollect hp

theorem support_drawTemplateTable_factors_selected {P : SchemeParams} {v L : ℕ} {s : PaillierSlot}
    {raw : List (Option (ℕ × ℕ)) × List (List (Option (ℕ × ℕ)))}
    {table : List (ℕ × ℕ) × List (List (ℕ × ℕ))}
    (hraw : raw ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawTemplateTable P v L s))
    (hCollect : collectModulusTable raw = some table)
    (hp : (paillierModulusPlace P s).Valid L P.Gamma) :
    rawFactorsAt table (paillierModulusPlace P s) = (0, 0) := by
  simpa only [eq_self, ite_true, OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq] using
    support_drawModulusTable_factors hraw hCollect hp

private theorem drawsAtMost_paillierCipherRule (P : SchemeParams) (s loc : PaillierSlot) (N m : ℕ)
    {ε : ℝ≥0∞} (hu : (SamplerRequest.unit P.t N).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (paillierCipherRule P s (fun _ m => pure m) loc N m) 1 := by
  unfold paillierCipherRule
  split
  · exact .pure m 1
  · unfold ordinaryCipherRule drawHybridEncrypt
    split
    · exact drawsAtMost_drawEncrypt (m : ℤ) hu
    · exact .queryBind _ _ 0 hu fun o _ => .pure (o.getD 1) 0

/-- Both the real and the uniform versions of a mask fit the original mask budget. -/
theorem drawsAtMost_drawHybridMask (P : SchemeParams) (r : ℕ) (x : ℕ → Bool) (kept : Bool)
    {ε : ℝ≥0∞} (ht : 4 * P.t ≤ P.d r)
    (hf : (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawHybridMask P r x kept) ((4 * P.t + 2) * P.d r) := by
  have hrow : DrawsAtMost SamplerRequest.sampler ε
      ((List.range (P.d r)).mapM fun _ => drawField P.t r) (P.d r) := by
    simpa only [List.length_range, Nat.mul_one] using
      drawsAtMost_mapM_const (List.range (P.d r)) (fun _ => drawField P.t r) 1
        (fun _ _ => drawsAtMost_drawField hf)
  have hmatrix : DrawsAtMost SamplerRequest.sampler ε
      ((List.range (4 * P.t)).mapM fun _ => (List.range (P.d r)).mapM fun _ => drawField P.t r)
      (4 * P.t * P.d r) := by
    simpa only [List.length_range] using
      drawsAtMost_mapM_const (List.range (4 * P.t))
        (fun _ => (List.range (P.d r)).mapM fun _ => drawField P.t r) (P.d r) (fun _ _ => hrow)
  have hvec : DrawsAtMost SamplerRequest.sampler ε
      ((List.range (4 * P.t)).mapM fun _ => drawField P.t r) (4 * P.t) := by
    simpa only [List.length_range, Nat.mul_one] using
      drawsAtMost_mapM_const (List.range (4 * P.t)) (fun _ => drawField P.t r) 1
        (fun _ _ => drawsAtMost_drawField hf)
  have hnoise : DrawsAtMost SamplerRequest.sampler ε
      ((List.range (P.d r)).mapM fun _ => drawNoise P.t r (tauExp P r)) (2 * P.d r) := by
    simpa only [List.length_range, Nat.mul_comm] using
      drawsAtMost_mapM_const (List.range (P.d r)) (fun _ => drawNoise P.t r (tauExp P r)) 2
        (fun _ _ => drawsAtMost_drawNoise hf)
  unfold drawHybridMask
  rw [Nat.add_mul]
  apply Lanes.drawsAtMost_bind hmatrix
  intro A
  cases kept with
  | true =>
    simp only [ite_true]
    simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind hnoise
      (fun f => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (A, capMask (P.w r) f, maskedExponent P.t r A (capMask (P.w r) f) x) 0)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply Lanes.drawsAtMost_mono ?_ (show 4 * P.t + 0 ≤ 2 * P.d r by omega)
    exact Lanes.drawsAtMost_bind hvec (fun u => .pure (A, List.replicate (P.d r) 0, u) 0)

theorem drawsAtMost_drawHybridMasked (P : SchemeParams) (i h cut : ℕ) (x : ℕ → Bool)
    {ε : ℝ≥0∞} (ht : ∀ r ∈ rList P.toTransitionParams, 4 * P.t ≤ P.d r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawHybridMasked P i h cut x) (maskedDrawBudget P) := by
  unfold drawHybridMasked maskedDrawBudget
  let xs := rList P.toTransitionParams
  let cost := fun r : ℕ => (4 * P.t + 2) * P.d r
  have hrows := Lanes.drawsAtMost_mapM xs.zipIdx
    (fun r => drawHybridMask P r.1 x (decide (maskSlot P i h r.2 < cut))) (fun r => cost r.1)
    (fun r hr => drawsAtMost_drawHybridMask P r.1 x _ (ht _ (List.fst_mem_of_mem_zipIdx hr))
      (hf _ (List.fst_mem_of_mem_zipIdx hr)))
  have hsum : (xs.zipIdx.map fun r => cost r.1).sum = (xs.map cost).sum := by
    rw [show (fun r : ℕ × ℕ => cost r.1) = cost ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  rw [hsum] at hrows
  simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind hrows
    (fun rows => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
      (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2)) 0)

private theorem drawsAtMost_drawPaillierBody (P : SchemeParams) (L : ℕ) (b : Bool)
    (s : PaillierSlot) (pub priv : ModulusPlace → ℕ) {ε : ℝ≥0∞}
    (ht : ∀ r ∈ rList P.toTransitionParams, 4 * P.t ≤ P.d r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε)
    (hu : ∀ place, place.Valid L P.Gamma → (SamplerRequest.unit P.t (pub place)).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε
      (drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s (fun _ m => pure m)))
      (chainBodyDrawBudget P L) := by
  let cipher := paillierCipherRule P s (fun _ m => pure m)
  let Nm := fun i h => pub (transitionModulusPlace P i h)
  let J := (monomialSets P.toTransitionParams).length
  have hb i (hi : i < L) :
      DrawsAtMost SamplerRequest.sampler ε
        (drawBodyKeyBits P i (Nm i 0) (decExpOne (priv (.boundary i))).testBit cipher) (4 * P.t) := by
    unfold drawBodyKeyBits
    simpa only [List.length_range, Nat.mul_one] using
      drawsAtMost_mapM_const (List.range (4 * P.t))
        (fun j => cipher (.keyBit i j) (Nm i 0)
          (halfTurn (Nm i 0) ((decExpOne (priv (.boundary i))).testBit j))) 1
        (fun j _ => drawsAtMost_paillierCipherRule P s (.keyBit i j) _ _
          (hu _ (transitionModulusPlace_valid P hi 0)))
  have hmons i (hi : i < L) h f :
      DrawsAtMost SamplerRequest.sampler ε (drawBodyMonomials P i h (Nm i (h + 1)) f cipher) J := by
    unfold drawBodyMonomials
    simpa only [J, List.length_zipIdx, Nat.mul_one] using
      drawsAtMost_mapM_const (monomialSets P.toTransitionParams).zipIdx
        (fun j => cipher (.monomial i h j.2) (Nm i (h + 1))
          (monomialValue P.toTransitionParams f j.1)) 1
        (fun j _ => drawsAtMost_paillierCipherRule P s (.monomial i h j.2) _ _
          (hu _ (transitionModulusPlace_valid P hi (h + 1))))
  have htrans i (hi : i < L) h :
      DrawsAtMost SamplerRequest.sampler ε
        (drawBodyTransition P i h (s.index P) (Nm i h) (Nm i (h + 1))
          (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit cipher) (maskedDrawBudget P + J) := by
    unfold drawBodyTransition
    apply Lanes.drawsAtMost_bind (drawsAtMost_drawHybridMasked P i h _ _ ht hf)
    intro m
    simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind (hmons i hi h m.2.1)
      (fun mons => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (⟨Nm i h, Nm i (h + 1), m.1, m.2.2, mons⟩ : TransitionData) 0)
  have hlayer i (hi : i < L) :
      DrawsAtMost SamplerRequest.sampler ε (drawBodyLayer P i (s.index P) pub priv cipher)
        (4 * P.t + P.Gamma * (maskedDrawBudget P + J)) := by
    have htr : DrawsAtMost SamplerRequest.sampler ε
        ((List.range P.Gamma).mapM fun h =>
          drawBodyTransition P i h (s.index P) (Nm i h) (Nm i (h + 1))
            (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit cipher)
        (P.Gamma * (maskedDrawBudget P + J)) := by
      simpa only [List.length_range] using drawsAtMost_mapM_const (List.range P.Gamma) _
        (maskedDrawBudget P + J) (fun h _ => htrans i hi h)
    unfold drawBodyLayer
    apply Lanes.drawsAtMost_bind (hb i hi)
    intro k
    simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind htr
      (fun trans => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) (k, trans) 0)
  have hlayers : DrawsAtMost SamplerRequest.sampler ε
      ((List.range L).mapM fun i => drawBodyLayer P i (s.index P) pub priv cipher)
      (L * (4 * P.t + P.Gamma * (maskedDrawBudget P + J))) := by
    simpa only [List.length_range] using
      drawsAtMost_mapM_const (List.range L) _ _ (fun i hi => hlayer i (List.mem_range.mp hi))
  unfold drawPaillierBody chainBodyDrawBudget
  dsimp only
  apply Lanes.drawsAtMost_bind (drawsAtMost_paillierCipherRule P s .challenge _ _
    (hu (.boundary 0) (Nat.zero_le L)))
  intro c
  simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind hlayers fun layers =>
    DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
      ({ pk := .modulus (pub (.boundary 0))
         evk := .key
           { boundary := (List.range (L + 1)).map fun i => pub (.boundary i)
             inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
             keyBits := layers.map Prod.fst
             transitions := layers.map Prod.snd }
         challenge := writeBits (4 * P.t) c } : View) 0

private theorem drawsAtMost_drawTemplateTable (P : SchemeParams) (v L : ℕ) (s : PaillierSlot)
    {ε : ℝ≥0∞} (hp : ∀ a, (SamplerRequest.prime P.t v a).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawTemplateTable P v L s)
      ((L + 1) * 2 + L * (P.Gamma * 2)) := by
  let loc := paillierModulusPlace P s
  let p := drawModulus P.t v
  let q : DrawComp (Option (ℕ × ℕ)) := pure (some (0, 0))
  have hat place : DrawsAtMost SamplerRequest.sampler ε (if place = loc then q else p) 2 := by
    split
    · exact .pure (some (0, 0)) 2
    · exact drawsAtMost_drawModulus hp
  have hb : DrawsAtMost SamplerRequest.sampler ε
      ((List.range (L + 1)).mapM fun i => if ModulusPlace.boundary i = loc then q else p) ((L + 1) * 2) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range (L + 1)) _ 2
      (fun i _ => hat (.boundary i))
  have hrow i : DrawsAtMost SamplerRequest.sampler ε
      ((List.range P.Gamma).mapM fun h => if ModulusPlace.inner i h = loc then q else p) (P.Gamma * 2) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range P.Gamma) _ 2
      (fun h _ => hat (.inner i h))
  have hi : DrawsAtMost SamplerRequest.sampler ε
      ((List.range L).mapM fun i =>
        (List.range P.Gamma).mapM fun h => if ModulusPlace.inner i h = loc then q else p)
      (L * (P.Gamma * 2)) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range L) _ _
      (fun i _ => hrow i)
  unfold drawTemplateTable drawModulusTable
  apply Lanes.drawsAtMost_bind hb
  intro raw
  simpa only [Nat.add_zero] using Lanes.drawsAtMost_bind hi
    (fun inner => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) (raw, inner) 0)

theorem drawsAtMost_drawPaillierTemplate (P : SchemeParams) (v L : ℕ) (b : Bool)
    (s : PaillierSlot) (N : ℕ) (hN : IsModulus P.t N) (ht : 1 ≤ P.t)
    {ε : ℝ≥0∞} (hp : ∀ a, (SamplerRequest.prime P.t v a).sampler.exhaustion ≤ ε)
    (hu : ∀ M, IsModulus P.t M → (SamplerRequest.unit P.t M).sampler.exhaustion ≤ ε)
    (hwidth : ∀ r ∈ rList P.toTransitionParams, 4 * P.t ≤ P.d r)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawPaillierTemplate P v L b s N) (chainDrawBudget P L) := by
  unfold drawPaillierTemplate chainDrawBudget
  apply drawsAtMost_bind_on (drawsAtMost_drawTemplateTable P v L s hp)
  intro raw hraw
  cases hc : collectModulusTable raw with
  | none => exact .pure (exhaustedPaillierView P.t) _
  | some table =>
    apply drawsAtMost_drawPaillierBody P L b s _ _ hwidth hf
    intro place hplace
    apply hu
    by_cases he : place = paillierModulusPlace P s
    · simpa only [readModulusTable, ite_eq_left he] using hN
    · simp only [readModulusTable, ite_eq_right he]
      change IsModulus P.t (rawTableModulus table.1 table.2 place)
      rw [rawTableModulus_eq_modOf]
      exact isModulus_of_mem_drawModulus ht (support_drawTemplateTable_factors hraw hc hplace he)

/-- On passing setup tests and a valid input modulus, capping the simulator costs at most the
ordinary chain draw bound. This includes an exhausted prime table. -/
theorem closeTo_paillierTemplate_capped_exact (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (hθ : 1 ≤ S.theta) (n L : ℕ) (b : Bool) (s : PaillierSlot)
    (N : ℕ) (hTests : S.Tests n) (hN : IsModulus (S.prm n).t N) :
    let p := drawPaillierTemplate (S.prm n) (logLam n) L b s N
    CloseTo p.run.eval p.exactEval ((chainDrawBudget (S.prm n) L : ℝ≥0∞) * chainRequestError n) := by
  let P := S.prm n
  let t := P.t
  have ht : 64 ≤ t := hTests.t_ge
  have hv : logLam n ≤ t := Lib.Params.logLam_le_t hθ S.alpha S.delta' n
  have hp avoid : (SamplerRequest.prime t (logLam n) avoid).sampler.exhaustion ≤
      (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.1 t (logLam n) ht).2.2.1 avoid).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    nlinarith only [sq_nonneg (logLam n : ℝ)]
  have hu M (hM : IsModulus t M) :
      (SamplerRequest.unit t M).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    refine ((hSamplers.2.1 t M ht hM).2.1).trans ?_
    rw [neg_mul]
    apply exp_le_chainRequestError n
    have h : (logLam n : ℝ) ≤ t := by exact_mod_cast hv
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (logLam n)) h 2
    nlinarith only [hs, sq_nonneg (t : ℝ)]
  have hwidth r (hr : r ∈ rList (S.tp n)) : 4 * t ≤ P.d r := by
    have h := hTests.four_t_le r ((mem_parameter_Rlist_iff S n r).mp hr)
    change 4 * t ≤ 2 * P.n r + 1 at h
    simp only [SchemeParams.d]
    omega
  have hf r (hr : r ∈ rList (S.tp n)) :
      (SamplerRequest.field t r).sampler.exhaustion ≤ (chainRequestError n : ℝ≥0∞) := by
    rw [coe_chainRequestError]
    have hr' := (mem_parameter_Rlist_iff S n r).mp hr
    have hl := Sanity.Params.Rlist_lt_two_pow_t S.alpha S.theta S.delta' n ht r hr'
    refine ((hSamplers.2.2.1 t r ht (prime_of_mem_transition_rList S n r hr) hl).2.1.le).trans ?_
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hv 2))
  exact (hSamplers.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _
    (drawsAtMost_drawPaillierTemplate P (logLam n) L b s N hN (by omega) hp hu hwidth hf)).2

end LevelledHE.Lib.Security

end
