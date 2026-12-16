module

public import LevelledHE.Defs.Chain
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Params
import LevelledHE.Sanity.Samplers
import LevelledHE.Lib.Lanes.DrawCount

/-!
# Capped draws of the chain view

After the modulus table has been drawn, every unit request is at a valid modulus
on every supported successful branch. A failed table makes no further requests.
-/

@[expose] public section

namespace LevelledHE.Lib.Secure

open Cslib
open scoped ENNReal

/-- Capped draw counts compose when the continuation bound holds on supported outputs. -/
theorem drawsAtMost_bind_on {ι β α γ : Type} {sampler : ι → CappedSampler β} {ε : ℝ≥0∞}
    {p : OracleComp (fun _ : ι => Option β) α} {f : α → OracleComp (fun _ : ι => Option β) γ}
    {m n : ℕ} (hp : DrawsAtMost sampler ε p m)
    (hf : ∀ a ∈ OracleComp.supportWith (fun q => (ProbComp.eval (sampler q).run).support) p,
      DrawsAtMost sampler ε (f a) n) :
    DrawsAtMost sampler ε (p >>= f) (m + n) := by
  induction hp with
  | pure a m =>
    rw [pure_bind]
    exact Lib.Lanes.drawsAtMost_mono (hf a (by simp)) (Nat.le_add_left n m)
  | queryBind q cont m hq _ ih =>
    rw [bind_assoc, Nat.succ_add]
    refine .queryBind q (fun o => cont o >>= f) (m + n) hq fun o ho => ih o ho ?_
    intro a ha
    apply hf
    rw [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query]
    exact ⟨o, ho, ha⟩

/-- Traverse a list with a common upper bound on the number of draws per entry. -/
theorem drawsAtMost_mapM_const {α β : Type} {ε : ℝ≥0∞} (xs : List α)
    (f : α → DrawComp β) (n : ℕ)
    (h : ∀ x ∈ xs, DrawsAtMost SamplerRequest.sampler ε (f x) n) :
    DrawsAtMost SamplerRequest.sampler ε (xs.mapM f) (xs.length * n) := by
  simpa using Lib.Lanes.drawsAtMost_mapM xs f (fun _ => n) h

/-- A modulus uses at most two requests, including the initial request that may exhaust. -/
theorem drawsAtMost_drawModulus {t v : ℕ} {ε : ℝ≥0∞}
    (hp : ∀ avoid, (SamplerRequest.prime t v avoid).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawModulus t v) 2 := by
  unfold drawModulus drawPrime
  refine .queryBind _ _ 1 (hp none) ?_
  rintro (_ | p) _
  · exact .pure none 1
  · refine .queryBind _ _ 0 (hp (some p)) ?_
    rintro (_ | q) _
    · exact .pure none 0
    · exact .pure (some (p, q)) 0

private theorem drawsAtMost_drawUnit {t N : ℕ} {ε : ℝ≥0∞}
    (h : (SamplerRequest.unit t N).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawUnit t N) 1 :=
  .queryBind _ _ 0 h fun o _ => .pure (o.getD 1) 0

/-- Encrypting a prescribed message uses one unit request. -/
theorem drawsAtMost_drawEncrypt {t N : ℕ} {ε : ℝ≥0∞} (μ : ℤ)
    (h : (SamplerRequest.unit t N).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawEncrypt t N μ) 1 := by
  unfold drawEncrypt
  simpa only [Nat.add_zero] using
    Lib.Lanes.drawsAtMost_bind (drawsAtMost_drawUnit h)
      (fun ρ => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (encrypt N μ (ρ : ZMod (N ^ 2))).val 0)

/-- Drawing a field element uses one request. -/
theorem drawsAtMost_drawField {t r : ℕ} {ε : ℝ≥0∞}
    (h : (SamplerRequest.field t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawField t r) 1 :=
  .queryBind _ _ 0 h fun o _ => .pure (o.getD 0) 0

/-- Replacement noise uses one bits request and at most one field request. -/
theorem drawsAtMost_drawNoise {t r k : ℕ} {ε : ℝ≥0∞}
    (h : (SamplerRequest.field t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawNoise t r k) 2 := by
  unfold drawNoise drawBits
  rw [bind_assoc]
  refine .queryBind _ _ 1 ((Sanity.Samplers.bits_exhaustion k).trans_le zero_le) ?_
  intro o _
  rw [pure_bind]
  split
  · exact drawsAtMost_drawField h
  · exact .pure 0 1

/-- The dimensions used in the capped traversal of one transition key. -/
noncomputable def maskedDrawBudget (P : SchemeParams) : ℕ :=
  ((rList P.toTransitionParams).map fun r => (4 * P.t + 2) * P.d r).sum

/-- The masked part uses at most one field draw per matrix entry and two draws per noise entry. -/
theorem drawsAtMost_drawMasked (P : SchemeParams) (x : ℕ → Bool) {ε : ℝ≥0∞}
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawMasked P x) (maskedDrawBudget P) := by
  let π := P.toTransitionParams
  let sampleRow := fun r => do
    let A ← (List.range (4 * π.t)).mapM fun _ => (List.range (π.d r)).mapM fun _ =>
      drawField π.t r
    let f ← (List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)
    let f := capMask (π.w r) f
    pure (A, f, maskedExponent π.t r A f x)
  have hrow r (hr : r ∈ rList π) :
      DrawsAtMost SamplerRequest.sampler ε (sampleRow r) ((4 * P.t + 2) * P.d r) := by
    have hrow : DrawsAtMost SamplerRequest.sampler ε
        ((List.range (π.d r)).mapM fun _ => drawField π.t r) (π.d r) := by
      simpa only [List.length_range, mul_one] using
        drawsAtMost_mapM_const (List.range (π.d r)) (fun _ => drawField π.t r) 1
          (fun _ _ => drawsAtMost_drawField (hf r hr))
    have hmat : DrawsAtMost SamplerRequest.sampler ε
        ((List.range (4 * π.t)).mapM fun _ => (List.range (π.d r)).mapM fun _ =>
          drawField π.t r) (4 * π.t * π.d r) := by
      simpa only [List.length_range] using drawsAtMost_mapM_const (List.range (4 * π.t))
        (fun _ => (List.range (π.d r)).mapM fun _ => drawField π.t r) (π.d r) (fun _ _ => hrow)
    have hnoise : DrawsAtMost SamplerRequest.sampler ε
        ((List.range (π.d r)).mapM fun _ => drawNoise π.t r (tauExp P r)) (π.d r * 2) := by
      simpa only [List.length_range] using
        drawsAtMost_mapM_const (List.range (π.d r)) (fun _ => drawNoise π.t r (tauExp P r)) 2
          (fun _ _ => drawsAtMost_drawNoise (hf r hr))
    unfold sampleRow
    change DrawsAtMost _ _ _ ((4 * π.t + 2) * π.d r)
    rw [Nat.add_mul, Nat.mul_comm 2 (π.d r)]
    refine Lib.Lanes.drawsAtMost_bind hmat fun A => ?_
    simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind hnoise
      (fun f => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (A, capMask (π.w r) f, maskedExponent π.t r A (capMask (π.w r) f) x) 0)
  unfold drawMasked maskedDrawBudget
  simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind
    (Lib.Lanes.drawsAtMost_mapM (rList π) sampleRow (fun r => (4 * P.t + 2) * P.d r) hrow)
    (fun rows => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
      (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2)) 0)

private theorem good_prime_capped {t v : ℕ} {avoid : Option ℕ} {p : ℕ} (ht : 1 ≤ t)
    (h : some p ∈ (ProbComp.eval (SamplerRequest.prime t v avoid).sampler.run).support) :
    p.Prime ∧ some p ≠ avoid ∧ 2 ^ (t - 1) ≤ p ∧ p < 2 ^ t := by
  have hg := Sanity.Samplers.good_of_mem_support_prime h
  rw [ProbComp.support_eval] at h
  unfold CappedSampler.run at h
  let _ := (SamplerRequest.prime t v avoid).sampler.decGood
  have ha : p ∈ (ProbComp.eval (primeAttempt t)).support :=
    ProbComp.support_eval _ ▸ (OracleComp.mem_supportWith_retry h).2
  rw [PMF.mem_support_iff, Sanity.Samplers.eval_primeAttempt t ht p] at ha
  split at ha
  · next hRange => exact ⟨hg.1, hg.2, hRange.1, hRange.2⟩
  · exact (ha rfl).elim

/-- A successful capped modulus draw produces distinct primes in the prescribed interval. -/
theorem isModulus_of_mem_drawModulus {t v : ℕ} {pq : ℕ × ℕ} (ht : 1 ≤ t)
    (h : some pq ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawModulus t v)) :
    IsModulus t (modOf pq) := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at h
  obtain ⟨op, hop, h⟩ := h
  cases op with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨oq, hoq, h⟩ := h
    cases oq with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa only [OracleComp.supportWith_pure,
        Set.mem_singleton_iff, Option.some.injEq] using h
      subst pq
      have hp := good_prime_capped ht hop
      have hq := good_prime_capped ht hoq
      exact ⟨p, q, hp.1, hq.1, fun he => hq.2.1 (congrArg some he.symm),
        hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, rfl⟩

/-- Every entry of a successful row of modulus draws has the promised distributional support. -/
theorem isModulus_of_mem_modulusRow {k t v : ℕ} {raw : List (Option (ℕ × ℕ))}
    {row : List (ℕ × ℕ)} (ht : 1 ≤ t)
    (h : raw ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support)
      ((List.range k).mapM fun _ => drawModulus t v))
    (hs : raw.mapM id = some row) :
    row.length = k ∧ ∀ j < k, IsModulus t (modOf (row.getD j (0, 0))) := by
  have hSup := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ h
  have hSome := List.mapM_eq_some_iff_forall₂.mp hs
  have hlen : raw.length = k := by simpa only [List.length_range] using hSup.length_eq.symm
  have hlen' : row.length = k := hSome.length_eq.symm.trans hlen
  refine ⟨hlen', fun j hj => ?_⟩
  have hr : j < raw.length := hlen ▸ hj
  have hrow : j < row.length := hlen' ▸ hj
  have hj' : j < (List.range k).length := by simpa only [List.length_range] using hj
  have ha := Sanity.Chain.forall₂_getElem hSup j hj' hr
  have heq := Sanity.Chain.forall₂_getElem hSome j hr hrow
  rw [List.getD_eq_getElem _ _ hrow]
  change raw[j] = some row[j] at heq
  rw [heq] at ha
  exact isModulus_of_mem_drawModulus ht ha

/-- Every used entry of a successful nested modulus table is a valid modulus. -/
theorem isModulus_of_mem_modulusRows {L Γ t v : ℕ}
    {raw : List (List (Option (ℕ × ℕ)))} {rows : List (List (ℕ × ℕ))} (ht : 1 ≤ t)
    (h : raw ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support)
      ((List.range L).mapM fun _ => (List.range Γ).mapM fun _ => drawModulus t v))
    (hs : raw.mapM (·.mapM id) = some rows) :
    ∀ i < L, ∀ j < Γ, IsModulus t (modOf ((rows.getD i []).getD j (0, 0))) := by
  have hSup := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ h
  have hSome := List.mapM_eq_some_iff_forall₂.mp hs
  have hlen : raw.length = L := by simpa only [List.length_range] using hSup.length_eq.symm
  have hlen' : rows.length = L := hSome.length_eq.symm.trans hlen
  intro i hi j hj
  have hr : i < raw.length := hlen ▸ hi
  have hrow : i < rows.length := hlen' ▸ hi
  have hi' : i < (List.range L).length := by simpa only [List.length_range] using hi
  have ha := Sanity.Chain.forall₂_getElem hSup i hi' hr
  have heq := Sanity.Chain.forall₂_getElem hSome i hr hrow
  rw [List.getD_eq_getElem _ _ hrow]
  exact (isModulus_of_mem_modulusRow ht ha heq).2 j hj

/-- Number of capped requests in the successful branch after drawing the modulus tables. -/
noncomputable def chainBodyDrawBudget (P : SchemeParams) (L : ℕ) : ℕ :=
  1 + L * (4 * P.t + P.Gamma * (maskedDrawBudget P + (monomialSets P.toTransitionParams).length))

/-- Upper bound on the number of capped requests in the chain view. -/
noncomputable def chainDrawBudget (P : SchemeParams) (L : ℕ) : ℕ :=
  (L + 1) * 2 + L * (P.Gamma * 2) + chainBodyDrawBudget P L

private theorem drawsAtMost_chainBody (P : SchemeParams) (L : ℕ) (b : Bool)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) {ε : ℝ≥0∞}
    (h0 : IsModulus P.t (M 0))
    (hN : ∀ i < L, ∀ j ≤ P.Gamma, IsModulus P.t (Nm i j))
    (hu : ∀ N, IsModulus P.t N → (SamplerRequest.unit P.t N).sampler.exhaustion ≤ ε)
    (hf : ∀ r ∈ rList P.toTransitionParams, (SamplerRequest.field P.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (do
      let challenge ← drawCleanBit P.t (M 0) b
      let layers ← (List.range L).mapM fun i => do
        let keyBits ← drawKeyBits P.t (Nm i 0) fun j => (decExpOne (M i)).testBit j
        let keys ← (List.range P.Gamma).mapM fun j => do
          let m ← drawMasked P fun k => (decExp (Nm i j) P.toTransitionParams.Q).testBit k
          let mons ← drawMonomials P.toTransitionParams (Nm i (j + 1)) m.2.1
          pure (⟨Nm i j, Nm i (j + 1), m.1, m.2.2, mons⟩ : TransitionData)
        pure (keyBits, keys)
      pure (⟨.modulus (M 0), .key
        ⟨(List.range (L + 1)).map M,
          (List.range L).map (fun i => (List.range P.Gamma).map (Nm i)),
          layers.map Prod.fst, layers.map Prod.snd⟩,
        writeBits (4 * P.t) challenge⟩ : View)) (chainBodyDrawBudget P L) := by
  let π := P.toTransitionParams
  let transition i j := do
    let m ← drawMasked P fun k => (decExp (Nm i j) π.Q).testBit k
    let mons ← drawMonomials π (Nm i (j + 1)) m.2.1
    pure (⟨Nm i j, Nm i (j + 1), m.1, m.2.2, mons⟩ : TransitionData)
  let layer i := do
    let keyBits ← drawKeyBits P.t (Nm i 0) fun j => (decExpOne (M i)).testBit j
    let keys ← (List.range P.Gamma).mapM (transition i)
    pure (keyBits, keys)
  have htrans i (hi : i < L) j (hj : j < P.Gamma) :
      DrawsAtMost SamplerRequest.sampler ε (transition i j)
        (maskedDrawBudget P + (monomialSets π).length) := by
    unfold transition
    refine Lib.Lanes.drawsAtMost_bind (drawsAtMost_drawMasked _ _ hf) fun m => ?_
    have hmons : DrawsAtMost SamplerRequest.sampler ε
        (drawMonomials π (Nm i (j + 1)) m.2.1) (monomialSets π).length := by
      unfold drawMonomials
      simpa only [mul_one] using drawsAtMost_mapM_const (monomialSets π)
        (fun I => drawEncrypt π.t (Nm i (j + 1)) (monomialValue π m.2.1 I)) 1
        (fun I _ => drawsAtMost_drawEncrypt _ (hu _ (hN i hi (j + 1) hj)))
    simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind hmons
      (fun mons => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (⟨Nm i j, Nm i (j + 1), m.1, m.2.2, mons⟩ : TransitionData) 0)
  have hl i (hi : i ∈ List.range L) :
      DrawsAtMost SamplerRequest.sampler ε (layer i)
        (4 * P.t + P.Gamma * (maskedDrawBudget P + (monomialSets π).length)) := by
    have hkeys : DrawsAtMost SamplerRequest.sampler ε
        (drawKeyBits P.t (Nm i 0) fun j => (decExpOne (M i)).testBit j) (4 * P.t) := by
      unfold drawKeyBits drawCleanBit
      simpa only [List.length_range, mul_one] using drawsAtMost_mapM_const (List.range (4 * P.t))
        (fun j => drawEncrypt P.t (Nm i 0) (if (decExpOne (M i)).testBit j then
          ((Nm i 0 / 2 : ℕ) : ℤ) else 0)) 1
        (fun _ _ => drawsAtMost_drawEncrypt _ (hu _ (hN i (List.mem_range.mp hi) 0 (Nat.zero_le _))))
    have htransitions : DrawsAtMost SamplerRequest.sampler ε
        ((List.range P.Gamma).mapM (transition i))
        (P.Gamma * (maskedDrawBudget P + (monomialSets π).length)) := by
      simpa only [List.length_range] using drawsAtMost_mapM_const (List.range P.Gamma)
        (transition i) (maskedDrawBudget P + (monomialSets π).length)
        (fun j hj => htrans i (List.mem_range.mp hi) j (List.mem_range.mp hj))
    unfold layer
    refine Lib.Lanes.drawsAtMost_bind hkeys fun keys => ?_
    simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind htransitions
      (fun ts => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) (keys, ts) 0)
  have hlayers : DrawsAtMost SamplerRequest.sampler ε ((List.range L).mapM layer)
      (L * (4 * P.t + P.Gamma * (maskedDrawBudget P + (monomialSets π).length))) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range L) layer _ hl
  have hchallenge : DrawsAtMost SamplerRequest.sampler ε (drawCleanBit P.t (M 0) b) 1 :=
    drawsAtMost_drawEncrypt _ (hu _ h0)
  unfold chainBodyDrawBudget
  refine Lib.Lanes.drawsAtMost_bind hchallenge fun challenge => ?_
  simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind hlayers
    (fun layers => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
      ({ pk := .modulus (M 0)
         evk := .key
           { boundary := (List.range (L + 1)).map M
             inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
             keyBits := layers.map Prod.fst
             transitions := layers.map Prod.snd }
         challenge := writeBits (4 * P.t) challenge } : View) 0)

/-- The chain view, including the dummy branch, has the stated bound on capped draws. -/
theorem drawsAtMost_chainView (S : LevelledSetup) (n L : ℕ) (b : Bool)
    (ht : 1 ≤ (S.prm n).t) {ε : ℝ≥0∞}
    (hp : ∀ avoid, (SamplerRequest.prime (S.prm n).t (logLam n) avoid).sampler.exhaustion ≤ ε)
    (hu : ∀ N, IsModulus (S.prm n).t N →
      (SamplerRequest.unit (S.prm n).t N).sampler.exhaustion ≤ ε)
    (hf : ∀ r ∈ rList (S.tp n), (SamplerRequest.field (S.prm n).t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (S.chainView n L b) (chainDrawBudget (S.prm n) L) := by
  classical
  let P := S.prm n
  let sampleRow k := (List.range k).mapM fun _ => drawModulus P.t (logLam n)
  have hrow k : DrawsAtMost SamplerRequest.sampler ε (sampleRow k) (k * 2) := by
    simpa only [sampleRow, List.length_range] using drawsAtMost_mapM_const (List.range k)
      (fun _ => drawModulus P.t (logLam n)) 2 (fun _ _ => drawsAtMost_drawModulus hp)
  have hinn : DrawsAtMost SamplerRequest.sampler ε
      ((List.range L).mapM fun _ => sampleRow P.Gamma) (L * (P.Gamma * 2)) := by
    simpa only [List.length_range] using drawsAtMost_mapM_const (List.range L)
      (fun _ => sampleRow P.Gamma) (P.Gamma * 2) (fun _ _ => hrow _)
  unfold LevelledSetup.chainView
  split_ifs
  · dsimp only
    unfold chainDrawBudget
    rw [Nat.add_assoc]
    refine drawsAtMost_bind_on (hrow (L + 1)) fun bnd hb => ?_
    refine drawsAtMost_bind_on hinn fun inn hi => ?_
    split
    · next bs is ebs eis =>
      let M k := modOf (bs.getD k (0, 0))
      let Nm i j := if j < P.Gamma then modOf ((is.getD i []).getD j (0, 0)) else M (i + 1)
      have hM k (hk : k < L + 1) : IsModulus P.t (M k) :=
        (isModulus_of_mem_modulusRow ht hb ebs).2 k hk
      have hN i (hiL : i < L) j (_hj : j ≤ P.Gamma) : IsModulus P.t (Nm i j) := by
        unfold Nm
        split_ifs with hj
        · exact isModulus_of_mem_modulusRows ht hi eis i hiL j hj
        · exact hM (i + 1) (Nat.succ_lt_succ hiL)
      exact drawsAtMost_chainBody P L b M Nm (hM 0 (Nat.zero_lt_succ _)) hN hu hf
    · exact .pure _ _
  · exact .pure _ _

end LevelledHE.Lib.Secure

end
