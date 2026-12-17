module

public import LevelledHE.Lib.SECycle.TablePrefix

@[expose] public section

namespace LevelledHE.Lib.SECycle

/-- The degree from `rem:se-cycle-loop` with direct-v1's appendix circuit constants. -/
def directDegree (p : SE.SchemeParams) (primes : List ℕ) : ℕ :=
  let f := Nat.clog 2 (64 * p.t ^ 2)
  let n := 2 ^ f
  let Γ := 2 ^ 14 * f ^ 3
  let H := 2 ^ 24 * n ^ 8 * Γ
  let A := Nat.clog 2 (2 ^ 18 * H * p.Kstar * primes.length)
  4 * (primes.map fun r => (r - 1) / 2 + r * G.ceilSqrt (p.ell * A)).sum

private theorem ceilSqrt_le_iff (x u : ℕ) : G.ceilSqrt x ≤ u ↔ x ≤ u * u := by
  change (if x.sqrt * x.sqrt < x then x.sqrt + 1 else x.sqrt) ≤ u ↔ x ≤ u * u
  split
  · rename_i h
    constructor
    · intro hs
      exact (Nat.lt_succ_sqrt x).le.trans (Nat.mul_le_mul hs hs)
    · intro hu
      by_contra! hs
      have hs' : u ≤ x.sqrt := by omega
      exact (not_lt_of_ge hu) ((Nat.mul_le_mul hs' hs').trans_lt h)
  · rename_i h
    have he : x = x.sqrt * x.sqrt := le_antisymm (not_lt.mp h) (Nat.sqrt_le x)
    exact ⟨fun hu => he.trans_le (Nat.mul_le_mul hu hu), fun hu => by
      by_contra! hl
      exact (not_lt_of_ge (he ▸ hu)) (Nat.mul_self_lt_mul_self hl)⟩

private theorem ceilSqrt_mono {s t : ℕ} (h : s ≤ t) : G.ceilSqrt s ≤ G.ceilSqrt t :=
  (ceilSqrt_le_iff _ _).mpr (h.trans ((ceilSqrt_le_iff _ _).mp le_rfl))

private theorem paramH_le_directH {t : ℕ} (ht : 1 ≤ t) :
    let f := Nat.clog 2 (64 * t ^ 2)
    let n := (2 : ℕ) ^ f
    paramH t ≤ 2 ^ 24 * n ^ 8 * (2 ^ 14 * f ^ 3) := by
  let f := Nat.clog 2 (64 * t ^ 2)
  let n := (2 : ℕ) ^ f
  change paramH t ≤ _ * n ^ 8 * (_ * f ^ 3)
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) _
  have hf : 1 ≤ f := by
    have h64 : 64 ≤ 64 * t ^ 2 := by omega
    exact (by decide : 1 ≤ Nat.clog 2 64).trans (Nat.clog_mono_right 2 h64)
  have hn : 64 * t ^ 2 ≤ n := Nat.le_pow_clog (by decide) _
  have htN : t ≤ n := by omega
  have hΛ : paramΛ t ≤ n := by
    unfold paramΛ
    omega
  have hclog : Nat.clog 2 (64 * (t + 1)) ≤ f + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ)), pow_succ]
    change 64 * (t + 1) ≤ n * 2
    omega
  have hΓ : paramΓ t ≤ 2 ^ 14 * f ^ 3 := by
    have hf2 : (f + 1) ^ 3 ≤ (2 * f) ^ 3 := Nat.pow_le_pow_left (by omega) _
    have hpow := (Nat.pow_le_pow_left hclog 3).trans hf2
    rw [mul_pow] at hpow
    have hf3 : 1 ≤ f ^ 3 := Nat.pow_pos (by omega)
    unfold paramΓ
    omega
  have hn8 : n ^ 4 ≤ n ^ 8 := Nat.pow_le_pow_right (by positivity) (by decide)
  calc
    paramH t = 1201 * t * paramΛ t ^ 3 * paramΓ t := rfl
    _ ≤ 1201 * n * n ^ 3 * paramΓ t := by gcongr
    _ = 1201 * n ^ 4 * paramΓ t := by ring
    _ ≤ 2 ^ 24 * n ^ 8 * (2 ^ 14 * f ^ 3) := by gcongr; norm_num

private theorem sum_map_le_sum_map {α : Type} (xs : List α) {f g : α → ℕ} (h : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem paramsAtV_A (v : ℕ) :
    let p := SE.paramsAtV v
    p.A = Nat.clog 2 (2 ^ 18 * p.H * p.Kstar * p.Rlist.length) := by
  simp only [SE.paramsAtV]

private theorem paramsAtV_W (v r : ℕ) :
    let p := SE.paramsAtV v
    p.W r = (r - 1) / 2 + r * G.ceilSqrt (p.ell * p.A) := by
  simp only [SE.paramsAtV]

private theorem paramsAtV_d (v : ℕ) :
    let p := SE.paramsAtV v
    p.d = 4 * (p.Rlist.map p.W).sum := by
  simp only [SE.paramsAtV]

set_option maxHeartbeats 700000 in
/-- The direct-v1 constants dominate the short-exponent constants for all canonical
parameters. The comparison only uses the prefix assumption on the prime list. -/
theorem seDegree_le_directDegree (lam : ℕ) (primes : List ℕ)
    (hpre : (SE.params lam).Rlist.IsPrefix primes) : (SE.params lam).d ≤ directDegree (SE.params lam) primes := by
  let p := SE.params lam
  let f := Nat.clog 2 (64 * p.t ^ 2)
  let n := (2 : ℕ) ^ f
  let Γ := 2 ^ 14 * f ^ 3
  let H := 2 ^ 24 * n ^ 8 * Γ
  let A := Nat.clog 2 (2 ^ 18 * H * p.Kstar * primes.length)
  let W := fun r : ℕ => (r - 1) / 2 + r * G.ceilSqrt (p.ell * A)
  have ht : 1 ≤ p.t := Nat.pow_pos (params_v_pos lam)
  have hH : p.H ≤ H := paramH_le_directH ht
  have hA : p.A ≤ A := by
    rw [show p.A = Nat.clog 2 (2 ^ 18 * p.H * p.Kstar * p.Rlist.length) from paramsAtV_A p.v]
    apply Nat.clog_mono_right
    have hlen := hpre.length_le
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH)) hlen
  have hW (r : ℕ) : p.W r ≤ W r := by
    rw [show p.W r = (r - 1) / 2 + r * G.ceilSqrt (p.ell * p.A) from paramsAtV_W p.v r]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ceilSqrt_mono (Nat.mul_le_mul_left _ hA))) _
  change p.d ≤ directDegree p primes
  rw [show p.d = 4 * (p.Rlist.map p.W).sum from paramsAtV_d p.v]
  change 4 * (p.Rlist.map p.W).sum ≤ 4 * (primes.map W).sum
  apply Nat.mul_le_mul_left
  refine (sum_map_le_sum_map p.Rlist (fun r _ => hW r)).trans ?_
  obtain ⟨tail, rfl⟩ := hpre
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

end LevelledHE.Lib.SECycle

end
