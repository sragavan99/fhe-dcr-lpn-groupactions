module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Sanity.Params

/-! Counts of capped field requests along the deterministic traversal of a lane circuit. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib
open scoped ENNReal

/-- Increasing the permitted request count preserves a valid counting bound. -/
theorem drawsAtMost_mono {ι β α : Type} {sampler : ι → CappedSampler β} {ε : ℝ≥0∞}
    {p : OracleComp (fun _ : ι => Option β) α} {m n : ℕ}
    (h : DrawsAtMost sampler ε p m) (hmn : m ≤ n) : DrawsAtMost sampler ε p n := by
  induction h generalizing n with
  | pure a _ => exact .pure a n
  | queryBind q cont m hq _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .queryBind q cont n hq fun o ho => ih o ho (Nat.le_of_succ_le_succ hmn)

/-- Sequential composition adds the request counts of the two programs. -/
theorem drawsAtMost_bind {ι β α γ : Type} {sampler : ι → CappedSampler β} {ε : ℝ≥0∞}
    {p : OracleComp (fun _ : ι => Option β) α} {f : α → OracleComp (fun _ : ι => Option β) γ}
    {m n : ℕ} (hp : DrawsAtMost sampler ε p m)
    (hf : ∀ a, DrawsAtMost sampler ε (f a) n) : DrawsAtMost sampler ε (p >>= f) (m + n) := by
  induction hp with
  | pure a m =>
    rw [pure_bind]
    exact drawsAtMost_mono (hf a) (Nat.le_add_left n m)
  | queryBind q cont m hq _ ih =>
    rw [bind_assoc, Nat.succ_add]
    exact .queryBind q (fun o => cont o >>= f) (m + n) hq ih

/-- A list traversal uses at most the sum of the request counts of its calls. -/
theorem drawsAtMost_mapM {α β : Type} {ε : ℝ≥0∞} (xs : List α)
    (f : α → DrawComp β) (cost : α → ℕ)
    (h : ∀ x ∈ xs, DrawsAtMost SamplerRequest.sampler ε (f x) (cost x)) :
    DrawsAtMost SamplerRequest.sampler ε (xs.mapM f) (xs.map cost).sum := by
  induction xs with
  | nil => exact .pure [] 0
  | cons x xs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    apply drawsAtMost_bind (h x (by simp))
    intro y
    simpa only [Nat.add_zero] using drawsAtMost_bind (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun ys => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) (y :: ys) 0)

private theorem mem_R_of_mem_decCoinKeys {π : TransitionParams} {k : ℕ × ℕ × (ℕ × ℕ × ℕ)}
    (hk : k ∈ decCoinKeys π) : k.2.1 ∈ π.R := by
  simp only [decCoinKeys, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨P, _, r, hr, v, _, rfl⟩ := hk
  exact (Finset.mem_sort (· ≤ ·)).mp hr

private theorem length_varTriplesOf (π : TransitionParams) (r : ℕ) :
    (varTriplesOf π r).length = π.d r * (r - 1) := by
  simp only [varTriplesOf, List.length_flatMap, List.length_map, List.length_range', List.map_const',
    List.sum_replicate, Nat.nsmul_eq_mul, List.length_range]

/-- A decryption polynomial makes one field request per CRT prime and indicator variable. -/
theorem length_decCoinKeys (π : TransitionParams) :
    (decCoinKeys π).length = π.K * numVars π := by
  have hr : ((rList π).map fun r => (varTriplesOf π r).length).sum = numVars π := by
    rw [rList, Sanity.Params.numVars_eq]
    have hperm := (Finset.sort_perm_toList π.R (· ≤ ·)).map fun r => (varTriplesOf π r).length
    rw [hperm.sum_eq, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun r _ => length_varTriplesOf π r
  simp only [decCoinKeys, List.length_flatMap, List.length_map, hr, List.map_const',
    List.sum_replicate, Nat.nsmul_eq_mul, pList, TransitionParams.K, Finset.length_sort]

private theorem drawDecCoins_drawsAtMost {π : TransitionParams} {ε : ℝ≥0∞}
    (h : ∀ r ∈ π.R, (SamplerRequest.field π.t r).sampler.exhaustion ≤ ε) :
    DrawsAtMost SamplerRequest.sampler ε (drawDecCoins π) (decCoinKeys π).length := by
  rw [drawDecCoins]
  have hm := drawsAtMost_mapM (decCoinKeys π) (fun k => drawField π.t k.2.1) (fun _ => 1)
    (fun k hk => DrawsAtMost.queryBind (sampler := SamplerRequest.sampler) (SamplerRequest.field π.t k.2.1) (fun o => pure (o.getD 0)) 0
      (h _ (mem_R_of_mem_decCoinKeys hk)) fun o _ => .pure (o.getD 0) 0)
  simpa only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, mul_one, Nat.add_zero]
    using drawsAtMost_bind hm (fun vals => DrawsAtMost.pure (decCoinsOf π vals) 0)

private theorem drawSlotCoins_drawsAtMost {π : TransitionParams} {ε : ℝ≥0∞}
    (h : DrawsAtMost SamplerRequest.sampler ε (drawDecCoins π) (decCoinKeys π).length)
    (g : LevelGate) :
    DrawsAtMost SamplerRequest.sampler ε (drawSlotCoins π g) (2 * (decCoinKeys π).length) := by
  cases g with
  | nand i j =>
    rw [drawSlotCoins, two_mul]
    apply drawsAtMost_bind h
    intro c₀
    simpa only [Nat.add_zero] using drawsAtMost_bind h
      (fun c₁ => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε) ![c₀, c₁] 0)
  | id i =>
    rw [drawSlotCoins, two_mul]
    apply drawsAtMost_mono (drawsAtMost_bind h
      (fun c₀ => DrawsAtMost.pure ![c₀, zeroDecCoins π] 0))
    omega
  | const b => exact .pure (fun _ => zeroDecCoins π) _

private theorem sum_map_length_mul {α : Type} (xs : List (List α)) (n : ℕ) :
    (xs.map fun l => l.length * n).sum = (xs.map List.length).sum * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- A run makes at most twice the decryption-polynomial request count per gate. -/
theorem laneRun_drawsAtMost {π : TransitionParams} {ε : ℝ≥0∞}
    (h : ∀ r ∈ π.R, (SamplerRequest.field π.t r).sampler.exhaustion ≤ ε)
    (Γ : ℕ) (keys : ℕ → TransitionPublic π) (C : LeveledCircuit) (inputs : List ℕ) :
    DrawsAtMost SamplerRequest.sampler ε (laneRun π Γ keys C inputs)
      (C.size * (2 * (decCoinKeys π).length)) := by
  let n := 2 * (decCoinKeys π).length
  have hslots (layer : List LevelGate) :
      DrawsAtMost SamplerRequest.sampler ε (layer.mapM (drawSlotCoins π)) (layer.length * n) := by
    simpa only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul] using
      drawsAtMost_mapM layer (drawSlotCoins π) (fun _ => n)
        (fun g _ => drawSlotCoins_drawsAtMost (drawDecCoins_drawsAtMost h) g)
  have hraw := drawsAtMost_mapM C.layers (fun layer => layer.mapM (drawSlotCoins π))
    (fun layer => layer.length * n) (fun layer _ => hslots layer)
  rw [sum_map_length_mul] at hraw
  have hc : DrawsAtMost SamplerRequest.sampler ε (drawRunCoins π C) (C.size * n) := by
    rw [drawRunCoins]
    simpa only [Nat.add_zero, LeveledCircuit.size] using drawsAtMost_bind hraw
      (fun raw => DrawsAtMost.pure (sampler := SamplerRequest.sampler) (ε := ε)
        (fun h k => (raw.getD h []).getD k fun _ => zeroDecCoins π) 0)
  rw [laneRun]
  simpa only [Nat.add_zero] using drawsAtMost_bind hc
    (fun coins => DrawsAtMost.pure ((runSlots keys C inputs coins Γ).getD 0 0) 0)

end LevelledHE.Lib.Lanes

end
