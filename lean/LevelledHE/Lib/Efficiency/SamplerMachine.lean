module

public import LevelledHE.Defs.Samplers
public import CslibFrontier.Computability.Probabilistic.Retry
import LevelledHE.Sanity.Samplers
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-! Strict fair-coin machines for the capped samplers. -/

@[expose] public section

namespace LevelledHE.Lib.Efficiency

open Cslib Cslib.Probability Turing.MultiTapeTM

open scoped ENNReal

theorem clog_two_eq_size_sub_one (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide), Nat.size_le]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

theorem binary_clog_two : ComputableInPolyTime (Nat.clog 2) encNat encUnary :=
  (ComputableInPolyTime.binary_size.comp
    (by polytime : ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat)).of_enc_eq
      (fun n => congrArg encUnary (clog_two_eq_size_sub_one n))

theorem isPPTOn_fairNumber {α : Type} {ein : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ein encUnary) :
    IsPPTOn ein encNat (fun a => fairNumber (k a)) := by
  refine hk.sampleBinaryNat.congr fun a => ?_
  ext x
  rw [Sanity.Samplers.eval_fairNumber, ProbComp.eval_sampleBinaryNat]
  by_cases hx : x < 2 ^ k a
  · let i : Fin (2 ^ k a) := ⟨x, hx⟩
    rw [ite_eq_left hx, PMF.map_apply_eq_of_unique _ (show i.val = x from rfl)
      (fun j _ hj => Fin.ext hj), PMF.uniformOfFintype_apply]
    simp
  · rw [ite_eq_right hx]
    by_contra hz
    obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hx i.isLt

private theorem retry_map_pair {α β : Type} (a : α) (p : ProbComp β)
    (g : α → β → Prop) [DecidablePred (g a)]
    [DecidablePred (fun q : α × β => g q.1 q.2)] (n : ℕ) :
    (Option.map Prod.snd) <$>
      OracleComp.retry (fun q : α × β => g q.1 q.2) ((a, ·) <$> p) n =
      OracleComp.retry (g a) p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [OracleComp.retry_succ, OracleComp.retry_succ, bind_map_left]
    rw [map_bind]
    congr 1
    funext b
    by_cases hb : g a b <;> simp [hb, ih]

/-- Bounded retry where the acceptance test depends on the original typed input. -/
theorem isPPTOn_cappedSampler {α β : Type}
    {ein : α ↪ List Bool} {eout : β ↪ List Bool} (s : α → CappedSampler β)
    (hattempt : IsPPTOn ein eout (fun a => (s a).attempt))
    (hgood : ComputableInPolyTime (fun p : α × β => (s p.1).decGood p.2 |>.decide)
      (encProd ein eout) encBool)
    (hcap : ComputableInPolyTime (fun a => (s a).cap) ein encUnary) :
    IsPPTOn ein (encSilentOption eout) (fun a => (s a).run) := by
  classical
  have hp : IsPPTOn ein (encProd ein eout) (fun a => (a, ·) <$> (s a).attempt) :=
    hattempt.map_with ComputableInPolyTime.id'
  have hretry := hp.retry hgood hcap
  have hout : ComputableInPolyTime (Option.map Prod.snd : Option (α × β) → Option β)
      (encSilentOption (encProd ein eout)) (encSilentOption eout) := by polytime
  refine (hretry.map hout).congr fun a => ?_
  unfold CappedSampler.run
  congr 1
  rw [show (s a).decGood = Classical.decPred (s a).good from Subsingleton.elim _ _]
  simpa only [decide_eq_true_eq] using retry_map_pair a (s a).attempt
    (fun a b => (s a).good b) (s a).cap

private theorem decide_eq_of_decidable (p : Prop) (d d' : Decidable p) :
    @decide p d = @decide p d' :=
  congrArg (@decide p) (Subsingleton.elim d d')

/-- The capped field sampler with a unary prime width and a binary field modulus. -/
theorem isPPTOn_drawField :
    IsPPTOn (encProd encUnary encNat) encNat
      (fun p : ℕ × ℕ => (drawField p.1 p.2).run) := by
  classical
  let s (p : ℕ × ℕ) := (SamplerRequest.field p.1 p.2).sampler
  have hattempt : IsPPTOn (encProd encUnary encNat) encNat (fun p => (s p).attempt) := by
    exact isPPTOn_fairNumber (binary_clog_two.comp (ComputableInPolyTime.snd encUnary encNat))
  have hgood :
      ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (q.2 < q.1.2))
        (encProd (encProd encUnary encNat) encNat) encBool := by polytime
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ 2)
      (encProd encUnary encNat) encUnary := by polytime
  have h := isPPTOn_cappedSampler s hattempt
    (hgood.of_enc_eq fun p => congrArg encBool (decide_eq_of_decidable (p.2 < p.1.2) _ _)) hcap
  have hfallback : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
      (encSilentOption encNat) encNat := by polytime
  refine (h.map hfallback).congr fun p => ?_
  simp [drawField, DrawComp.run, cappedRun, s, map_eq_bind_pure_comp]

private theorem decide_and_eq (p q : Prop) (dp : Decidable p) (dq : Decidable q)
    (d : Decidable (p ∧ q)) : (@decide p dp && @decide q dq) = @decide (p ∧ q) d := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, @decide_eq_true_iff p dp, @decide_eq_true_iff q dq,
    @decide_eq_true_iff _ d]

/-- The capped unit sampler uses binary gcd and never retries beyond its unary cap. -/
theorem isPPTOn_drawUnit :
    IsPPTOn (encProd encUnary encNat) encNat
      (fun p : ℕ × ℕ => (drawUnit p.1 p.2).run) := by
  classical
  let s (p : ℕ × ℕ) := (SamplerRequest.unit p.1 p.2).sampler
  have hattempt : IsPPTOn (encProd encUnary encNat) encNat (fun p => (s p).attempt) :=
    isPPTOn_fairNumber (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1)
      (encProd encUnary encNat) encUnary)
  let ei := encProd (encProd encUnary encNat) encNat
  have hgcd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => Nat.gcd p.2 p.1.2) ei encNat :=
    ComputableInPolyTime.binary_gcd' (by polytime [ei]) (by polytime [ei])
  have hcop : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (Nat.gcd p.2 p.1.2 = 1))
      ei encBool :=
    ComputableInPolyTime.decide_eq' hgcd (.const 1)
  have hlt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (p.2 < p.1.2 ^ 2)) ei encBool :=
    by polytime [ei]
  have hgood := ComputableInPolyTime.bool_and' hlt hcop
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ => 128 * p.1 ^ 2)
      (encProd encUnary encNat) encUnary := by polytime
  have h := isPPTOn_cappedSampler s hattempt
    (hgood.of_enc_eq fun p => congrArg encBool
      (decide_and_eq (p.2 < p.1.2 ^ 2) (Nat.gcd p.2 p.1.2 = 1) _ _ _).symm) hcap
  have constFallback : ComputableInPolyTime (fun o : Option ℕ => o.getD 1)
      (encSilentOption encNat) encNat := by polytime
  refine (h.map constFallback).congr fun p => ?_
  simp [drawUnit, DrawComp.run, cappedRun, s, map_eq_bind_pure_comp]

/-- The capped prime sampler tests primality in polynomial time via the AKS Word-RAM bridge. -/
theorem isPPTOn_drawPrime :
    IsPPTOn (encProd encUnary (encProd encUnary (encSilentOption encNat))) (encSilentOption encNat)
      (fun p : ℕ × ℕ × Option ℕ => (drawPrime p.1 p.2.1 p.2.2).run) := by
  classical
  let s (p : ℕ × ℕ × Option ℕ) := (SamplerRequest.prime p.1 p.2.1 p.2.2).sampler
  let ei := encProd encUnary (encProd encUnary (encSilentOption encNat))
  have hwidth : ComputableInPolyTime (fun p : ℕ × ℕ × Option ℕ => p.1 - 1) ei encUnary :=
    by polytime [ei]
  have hoffset := ComputableInPolyTime.binary_two_pow.comp hwidth
  have hadd : ComputableInPolyTime (fun p : (ℕ × ℕ × Option ℕ) × ℕ => 2 ^ (p.1.1 - 1) + p.2)
      (encProd ei encNat) encNat :=
    ComputableInPolyTime.binary_add' (hoffset.comp (.fst ei encNat)) (.snd ei encNat)
  have hattempt : IsPPTOn ei encNat (fun p => (s p).attempt) :=
    (isPPTOn_fairNumber hwidth).map_with hadd
  have hp : ComputableInPolyTime (fun n : ℕ => decide (n.Prime)) encNat encBool := by
    exact (Complexity.computableInPolyTime_decide_of_mem_P Complexity.primes_mem_P).of_enc_eq
      fun n => congrArg encBool (decide_eq_of_decidable n.Prime _ _)
  have hp' := hp.comp (ComputableInPolyTime.snd ei encNat)
  have hneq : ComputableInPolyTime
      (fun p : (ℕ × ℕ × Option ℕ) × ℕ => decide (some p.2 ≠ p.1.2.2))
      (encProd ei encNat) encBool := by polytime [ei]
  have hgood := ComputableInPolyTime.bool_and' hp' hneq
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ × Option ℕ => 32 * p.1 * p.2.1 ^ 2)
      ei encUnary := by polytime [ei]
  have h := isPPTOn_cappedSampler s hattempt
    (hgood.of_enc_eq fun p => congrArg encBool
      (decide_and_eq p.2.Prime (some p.2 ≠ p.1.2.2) _ _ _).symm) hcap
  refine h.congr fun p => ?_
  simp [drawPrime, DrawComp.run, cappedRun, s]

theorem isPPTOn_drawBits : IsPPTOn encUnary encNat (fun k => (drawBits k).run) := by
  refine (isPPTOn_fairNumber ComputableInPolyTime.id').congr fun k => ?_
  simp [DrawComp.run, cappedRun, drawBits, SamplerRequest.sampler, CappedSampler.run,
    OracleComp.retry]

theorem drawRun_pure {α : Type} (a : α) : (pure a : DrawComp α).run = pure a := by
  simp [DrawComp.run, cappedRun]

theorem drawRun_bind {α β : Type} (p : DrawComp α) (q : α → DrawComp β) :
    (p >>= q).run = (p.run >>= fun a => (q a).run) := by
  simp [DrawComp.run, cappedRun]

theorem drawRun_map {α β : Type} (f : α → β) (p : DrawComp α) :
    (f <$> p).run = f <$> p.run := by
  simp [DrawComp.run, cappedRun]

theorem drawRun_mapM {α β : Type} (l : List α) (f : α → DrawComp β) :
    (l.mapM f).run = l.mapM (fun a => (f a).run) := by
  induction l with
  | nil => simp only [List.mapM_nil, drawRun_pure]
  | cons a l ih => simp only [List.mapM_cons, drawRun_bind, drawRun_pure, ih]

/-- Draw a fresh capped field value for each modulus in a framed input list. -/
theorem isPPTOn_drawFieldList :
    IsPPTOn (encProd encUnary (encList encNat)) (encList encNat)
      (fun p : ℕ × List ℕ => (p.2.mapM (drawField p.1)).run) := by
  let ei := encProd encUnary (encList encNat)
  have ht : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.1)
      (encProd ei encNat) encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encNat)).comp
      (ComputableInPolyTime.fst ei encNat)
  have hstep : IsPPTOn (encProd ei encNat) encNat
      (fun p : (ℕ × List ℕ) × ℕ => (drawField p.1.1 p.2).run) :=
    isPPTOn_drawField.preprocess (ht.prod (ComputableInPolyTime.snd ei encNat))
  exact ((IsPPTOn.mapMWith hstep (ComputableInPolyTime.snd encUnary (encList encNat))).congr
    fun p => by rw [drawRun_mapM])

end LevelledHE.Lib.Efficiency

end
