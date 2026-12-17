module

public import LevelledHE.Statements.rem_se_closure_simplifies
public import LevelledHE.Proofs.lem_se_dec_circuit
public import LevelledHE.Proofs.lem_se_derived_bits
public import LevelledHE.Proofs.lem_se_samplers
public import LevelledHE.Lib.Lanes.DrawCount
public import LevelledHE.Lib.Samplers.Retry

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Probability
open scoped ENNReal

/-- Part I's evalWith traversal argument for the SE capped sampler. -/
private theorem eval_se_draws_mapM {α β : Type} (xs : List α) (f : α → SE.DrawComp β) :
    ProbComp.eval (SE.DrawComp.run (xs.mapM f)) =
      xs.mapM (fun i => ProbComp.eval (SE.DrawComp.run (f i))) := by
  simp only [SE.DrawComp.run, Lib.Samplers.eval_cappedRun]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, OracleComp.evalWith_bind, OracleComp.evalWith_pure, ih,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

/-- A single SE range request uses the Part I field request's bounded retry law. -/
private theorem se_range_drawsAtMost (t r : ℕ) (ht : 64 ≤ t) :
    DrawsAtMost SE.SamplerRequest.sampler (((2 : ℝ≥0∞) ^ (t ^ 2))⁻¹)
      (SE.drawRange t r) 1 := by
  by_cases hr : r ≤ 1
  · simp only [SE.drawRange, ite_eq_left hr]
    exact .pure 0 1
  · simp only [SE.drawRange, ite_eq_right hr, SE.DrawComp.ofPartI, drawField,
      SE.SamplerRequest.ofPartI]
    exact DrawsAtMost.queryBind (sampler := SE.SamplerRequest.sampler) (.range t r) (fun o => pure (o.getD 0)) 0
      (lem_se_samplers.2.2.1 t r ht (by omega)).1.le (fun o _ => .pure (o.getD 0) 0)

/-- The argument of Part I's `drawsAtMost_mapM` also applies to SE requests. -/
private theorem se_drawsAtMost_mapM {α β : Type} {ε : ℝ≥0∞} (xs : List α)
    (f : α → SE.DrawComp β) (cost : α → ℕ)
    (h : ∀ x ∈ xs, DrawsAtMost SE.SamplerRequest.sampler ε (f x) (cost x)) :
    DrawsAtMost SE.SamplerRequest.sampler ε (xs.mapM f) (xs.map cost).sum := by
  induction xs with
  | nil => exact .pure [] 0
  | cons x xs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    apply Lib.Lanes.drawsAtMost_bind (h x List.mem_cons_self)
    intro y
    simpa only [Nat.add_zero] using
      Lib.Lanes.drawsAtMost_bind (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
        (fun ys => DrawsAtMost.pure (sampler := SE.SamplerRequest.sampler) (ε := ε) (y :: ys) 0)

private theorem se_decCoinKeys_length (π : SE.TransitionParams) :
    (SE.decCoinKeys π).length = π.P.card * π.R.card * π.ell := by
  simp only [SE.decCoinKeys, List.length_flatMap, List.length_map, List.map_const',
    List.length_range, List.sum_replicate, Nat.nsmul_eq_mul, Finset.length_sort,
    mul_assoc]

/-- Adapt Part I's `laneRun_drawsAtMost` to one range request per exponent bit. -/
private theorem se_laneRun_drawsAtMost (π : SE.TransitionParams) (ht : 64 ≤ π.t)
    (Γ : ℕ) (keys : ℕ → SE.TransitionPublic π) (C : LeveledCircuit) (inputs : List SE.Pair) :
    DrawsAtMost SE.SamplerRequest.sampler (((2 : ℝ≥0∞) ^ (π.t ^ 2))⁻¹)
      (SE.laneRun π Γ keys C inputs) (C.size * (2 * (SE.decCoinKeys π).length)) := by
  let ε : ℝ≥0∞ := (((2 : ℝ≥0∞) ^ (π.t ^ 2))⁻¹)
  let n := (SE.decCoinKeys π).length
  have hkeys := se_drawsAtMost_mapM (SE.decCoinKeys π)
    (fun k => SE.drawRange π.t k.2.1) (fun _ => 1)
    (fun k _ => se_range_drawsAtMost π.t k.2.1 ht)
  have hdec : DrawsAtMost SE.SamplerRequest.sampler ε (SE.drawDecCoins π) n := by
    unfold SE.drawDecCoins
    simpa only [n, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, mul_one, Nat.add_zero]
      using Lib.Lanes.drawsAtMost_bind hkeys (fun vals => DrawsAtMost.pure (SE.decCoinsOf π vals) 0)
  have hslot (gate : LevelGate) :
      DrawsAtMost SE.SamplerRequest.sampler ε (SE.drawSlotCoins π gate) (2 * n) := by
    cases gate with
    | nand i j =>
      rw [SE.drawSlotCoins, two_mul]
      apply Lib.Lanes.drawsAtMost_bind hdec
      intro c₀
      simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind hdec
        (fun c₁ => DrawsAtMost.pure (sampler := SE.SamplerRequest.sampler) (ε := ε) ![c₀, c₁] 0)
    | id i =>
      rw [SE.drawSlotCoins]
      exact Lib.Lanes.drawsAtMost_mono (Lib.Lanes.drawsAtMost_bind hdec
        (fun c₀ => DrawsAtMost.pure ![c₀, SE.zeroDecCoins π] 0)) (by omega)
    | const b =>
      exact .pure (fun _ => SE.zeroDecCoins π) (2 * n)
  have hlayer (layer : List LevelGate) :
      DrawsAtMost SE.SamplerRequest.sampler ε (layer.mapM (SE.drawSlotCoins π))
        (layer.length * (2 * n)) := by
    simpa only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul] using
      se_drawsAtMost_mapM layer (SE.drawSlotCoins π) (fun _ => 2 * n) (fun gate _ => hslot gate)
  have hbudget (layers : List (List LevelGate)) :
      (layers.map fun layer => layer.length * (2 * n)).sum =
        (layers.map List.length).sum * (2 * n) := by
    induction layers with
    | nil => simp
    | cons layer layers ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  have htape := se_drawsAtMost_mapM C.layers (fun layer => layer.mapM (SE.drawSlotCoins π))
    (fun layer => layer.length * (2 * n)) (fun layer _ => hlayer layer)
  rw [hbudget] at htape
  have hcoins :
      DrawsAtMost SE.SamplerRequest.sampler ε (SE.drawRunCoins π C) (C.size * (2 * n)) := by
    rw [SE.drawRunCoins]
    simpa only [Nat.add_zero, LeveledCircuit.size] using Lib.Lanes.drawsAtMost_bind htape
      (fun tape => DrawsAtMost.pure (sampler := SE.SamplerRequest.sampler) (ε := ε)
        (fun h k => (tape.getD h []).getD k fun _ => SE.zeroDecCoins π) 0)
  rw [SE.laneRun]
  simpa only [Nat.add_zero] using Lib.Lanes.drawsAtMost_bind hcoins
    (fun coins => DrawsAtMost.pure ((SE.runSlots keys C inputs coins Γ).getD 0 (1, 1)) 0)

theorem rem_se_closure_simplifies : Statements.rem_se_closure_simplifies := by
  intro lam htests p key hkey pub inputs
  have hvalid := hkey.2.2.2.2.2.2
  refine ⟨fun i => (lem_se_derived_bits lam htests key.transition hvalid i).1, ?_, ?_⟩
  · intro ty operands count
    exact eval_se_draws_mapM (List.range count) (fun _ => SE.closedLane p pub inputs ty operands)
  · intro ty selected hlength hselected
    let C := SE.laneCircuit p.t p.ell pub.N ty selected
    have hflat_range : ∀ c ∈ selected.flatten, SE.PairInRange pub.N c := by
      intro c hc
      obtain ⟨B, hB, hc⟩ := List.mem_flatten.mp hc
      exact (hselected B hB).2 c hc
    have hflat_length : selected.flatten.length = selected.length * 33 := by
      have h (xs : List (List SE.Pair)) (hx : ∀ B ∈ xs, B.length = 33) :
          xs.flatten.length = xs.length * 33 := by
        induction xs with
        | nil => rfl
        | cons B Bs ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          rw [hx B List.mem_cons_self, ih (fun b hb => hx b (List.mem_cons_of_mem B hb))]
          omega
      exact h selected (fun B hB => (hselected B hB).1)
    have hsize : C.size ≤ p.H := by
      cases ty with
      | nand =>
        change selected.length = 2 at hlength
        rw [hlength] at hflat_length
        exact (lem_se_dec_circuit.2.nand_spec lam htests pub.N hvalid.modulus
          selected.flatten hflat_length hflat_range).2.2.1
      | ident =>
        change selected.length = 1 at hlength
        rw [hlength] at hflat_length
        exact (lem_se_dec_circuit.2.ident_spec lam htests pub.N hvalid.modulus
          selected.flatten hflat_length hflat_range).2.2.1
    apply Lib.Lanes.drawsAtMost_mono
      (se_laneRun_drawsAtMost p.toTransitionParams htests.t_ge p.Gamma (fun _ => pub) C inputs)
    rw [se_decCoinKeys_length]
    have hP : p.toTransitionParams.P.card ≤ p.Plist.length := List.toFinset_card_le p.Plist
    have hR : p.toTransitionParams.R.card ≤ p.Rlist.length := List.toFinset_card_le p.Rlist
    calc
      _ ≤ p.H * (2 * (p.Plist.length * p.Rlist.length * p.ell)) :=
        Nat.mul_le_mul hsize (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul hP hR)))
      _ = _ := by
        have h (H K R ell : ℕ) : H * (2 * (K * R * ell)) = 2 * H * K * R * ell := by
          ac_rfl
        exact h p.H p.Plist.length p.Rlist.length p.ell

end LevelledHE

end
