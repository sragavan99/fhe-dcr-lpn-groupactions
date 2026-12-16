module

public import LevelledHE.Lib.AmpSize.ClosedTime
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! Collect coordinate counts with a binary countdown and a retained context. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability LevelledHE.Lib.AmpSize
open Turing.MultiTapeTM Turing.MultiTapePTM.Internal.Oracle
open Cslib.Encoding (length_encProd encList_append)

/-- Run the independent coordinate experiments in increasing index order. -/
def collectCounts {σ : Type} (draw : ℕ × σ → ProbComp ℕ) (a : ℕ × σ) : ProbComp (List ℕ) :=
  List.ofFn <$> OracleComp.pi (fun i : Fin a.1 => draw (i.val, a.2))

theorem eval_collectCounts {σ : Type} (draw : ℕ × σ → ProbComp ℕ) (d : ℕ) (s : σ) :
    (collectCounts draw (d, s)).eval =
      (ProbComp.eval (OracleComp.pi fun i : Fin d => draw (i.val, s))).map List.ofFn := by
  rw [collectCounts, ProbComp.eval_map]

/-- The largest draw clock at any requested coordinate. -/
def coordinateDrawClock {σ : Type} (t : ℕ × σ → ℕ) (a : ℕ × σ) : ℕ :=
  (Finset.range a.1).sup fun i => t (i, a.2)

theorem le_coordinateDrawClock {σ : Type} (t : ℕ × σ → ℕ) (d i : ℕ) (s : σ) (hi : i < d) :
    t (i, s) ≤ coordinateDrawClock t (d, s) :=
  Finset.le_sup (f := fun j => t (j, s)) (Finset.mem_range.mpr hi)

private abbrev CoordinateState (σ : Type) := ℕ × ℕ × List ℕ × σ

private abbrev encCoordinateState {σ : Type} (e : σ ↪ List Bool) :
    CoordinateState σ ↪ List Bool :=
  encProd encNat (encProd encNat (encProd (encList encNat) e))

private def initialCoordinateState {σ : Type} (a : ℕ × σ) : CoordinateState σ :=
  (a.1, 0, [], a.2)

private def nextCoordinateState {σ : Type} (x : CoordinateState σ) (b : ℕ) :
    CoordinateState σ :=
  (x.1 - 1, x.2.1 + 1, x.2.2.1 ++ [b], x.2.2.2)

private def coordinateRound {σ : Type} (draw : ℕ × σ → ProbComp ℕ) (x : CoordinateState σ) :
    ProbComp (CoordinateState σ) :=
  if x.1 = 0 then pure x else nextCoordinateState x <$> draw (x.2.1, x.2.2.2)

private theorem iterate_coordinateRound {σ : Type} (draw : ℕ × σ → ProbComp ℕ) :
    ∀ (k : ℕ) (x : CoordinateState σ), k ≤ x.1 →
      OracleComp.iterate k (coordinateRound draw) x =
        (fun outcomes : Fin k → ℕ =>
          (x.1 - k, x.2.1 + k, x.2.2.1 ++ List.ofFn outcomes, x.2.2.2)) <$>
          OracleComp.pi (fun i : Fin k => draw (x.2.1 + i.val, x.2.2.2)) := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    have hpos : x.1 ≠ 0 := by omega
    rw [OracleComp.iterate_succ_bind, OracleComp.pi_succ, coordinateRound, ite_eq_right hpos,
      bind_map_left, map_bind]
    simp only [Fin.val_zero, Nat.add_zero]
    apply congrArg (draw (x.2.1, x.2.2.2) >>= ·)
    funext first
    rw [ih (nextCoordinateState x first) (by dsimp [nextCoordinateState]; omega)]
    simp only [nextCoordinateState, Functor.map_map, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Nat.sub_sub, Nat.add_assoc, Nat.add_comm 1,
      List.append_assoc, List.singleton_append]

private theorem finish_collectCounts {σ : Type} (draw : ℕ × σ → ProbComp ℕ) (a : ℕ × σ) :
    (fun x : CoordinateState σ => x.2.2.1) <$>
        OracleComp.iterate a.1 (coordinateRound draw) (initialCoordinateState a) =
      collectCounts draw a := by
  rw [iterate_coordinateRound draw a.1 (initialCoordinateState a) le_rfl]
  simp only [initialCoordinateState, Nat.zero_add, Functor.map_map, List.nil_append, collectCounts]

private def coordinateTest {σ : Type} (x : CoordinateState σ) : List Bool :=
  if x.1 = 0 then [] else [true]

private def activeDrawClock {σ : Type} (t : ℕ × σ → ℕ) (x : CoordinateState σ) : ℕ :=
  if x.1 = 0 then 0 else t (x.2.1, x.2.2.2)

private theorem exists_tidy_coordinateRound {σ : Type} {e : σ ↪ List Bool}
    {draw : ℕ × σ → ProbComp ℕ} {t : ℕ × σ → ℕ} {b : σ → ℕ}
    (hdraw : ComputesTidilyInTimeOn (Operation := Empty) (encProd encNat e) encNat t
      (fun p => ProbOracleComp.sample (draw p)))
    (hb : ∀ (p : ℕ × σ) (v : ℕ), v ∈ (draw p).eval.support → v ≤ b p.2) :
    ∃ ct cs,
      ComputesTidilyInTimeOn (Operation := Empty) (encCoordinateState e) encBits
        (fun x => ct * ((encCoordinateState e x).length + 1))
        (fun x => pure (coordinateTest x)) ∧
      ComputesTidilyInTimeOn (Operation := Empty) (encCoordinateState e) (encCoordinateState e)
        (fun x => cs * (activeDrawClock t x + (encCoordinateState e x).length +
          (encNat (b x.2.2.2)).length + 1))
        (fun x => ProbOracleComp.sample (coordinateRound draw x)) := by
  let st := encCoordinateState e
  let widths := encProd encNat (encProd (encList encNat) e)
  let size (x : CoordinateState σ) := (st x).length
  have htest : ComputableInDegree coordinateTest st encBits 1 1 := by
    have hword := ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits)
      (fun b : Bool => if b then [] else [true])
    exact ((hword.comp (ComputableInDegree.natIsZero.comp (ComputableInDegree.fst encNat widths))).mono
      (by decide) (by decide)).of_enc_eq (fun x => by simp [coordinateTest])
  obtain ⟨ct, ht⟩ := exists_tidy_pure_of_inO (Op := Empty) (ComputableInO.of_linear htest)
  obtain ⟨cn, hn⟩ := exists_tidy_pure_of_inO (Op := Empty)
    (ComputableInO.of_eq (encIn := st) (encMid := st) (f := id) fun _ => rfl)
  have hsrc := ComputableInDegree.snd encNat widths
  have hprepare : ComputableInO (fun x : CoordinateState σ => (x.2.1, x.2.2.2))
      st (encProd encNat e) size size :=
    ComputableInO.of_linear (hsrc.fst'.prod hsrc.snd'.snd')
  have hkeep : ComputableInO (fun x : CoordinateState σ => delimit (st x)) st encBits size size :=
    ComputableInO.of_linear (.of_delimit fun _ => rfl)
  have hstate := ComputableInDegree.fst st encNat
  have hvalue := ComputableInDegree.snd st encNat
  have hrem := ComputableInDegree.natPred_le hstate.fst' (by decide : max 1 1 ≤ 1) (by decide : 1 ≤ 1)
  have hidx := ComputableInDegree.natAdd_le hstate.snd'.fst' (.const 1)
    (by decide : max (max 1 1) (max 1 0) ≤ 1) (by decide : max 1 0 ≤ 1)
  have hsingle := (ComputableInDegree.cons encNat).comp (hvalue.prod (.const []))
  have hsnoc := hstate.snd'.snd'.fst'.append hsingle
    (encOut := encList encNat) (g := fun p => p.1.2.2.1 ++ [p.2]) (fun _ => encList_append _ _ _)
  have hpost : ComputableInO (fun p : CoordinateState σ × ℕ => nextCoordinateState p.1 p.2)
      (encProd st encNat) st (fun p => (encProd st encNat p).length)
      (fun p => (encProd st encNat p).length) := by
    apply ComputableInO.of_linear
    exact hrem.prod (hidx.prod (hsnoc.prod hstate.snd'.snd'.snd'))
  obtain ⟨cw, hw⟩ := exists_computesTidily_map_with_retained
    (post := fun p : CoordinateState σ × ℕ => nextCoordinateState p.1 p.2)
    (finish := fun x => 2 * size x + 1 + (encNat (b x.2.2.2)).length)
    hdraw hprepare hkeep hpost (fun x _ oracle s z hz => by
      have hsupport := mem_eval_support_of_runWith_sample (draw (x.2.1, x.2.2.2)) oracle s z hz
      have hlen := length_encNat_mono (hb (x.2.1, x.2.2.2) z.1 hsupport)
      change (encNat z.1).length ≤ (encNat (b x.2.2.2)).length at hlen
      simp only [length_encProd, size]
      omega)
  have htest' : ComputesTidilyInTimeOn (Operation := Empty) st encBits (fun x => ct * (size x + 1))
      (fun x => pure (if decide (x.1 ≠ 0) then [true] else [])) := by
    simpa only [coordinateTest, decide_eq_true_eq, ne_eq, ite_not] using ht
  have hbranch := EfficiencyAlt.tidy_cond_of_test htest' hw hn
  have hrhs : (fun (x : CoordinateState σ) => if decide (x.1 ≠ 0) then
      nextCoordinateState x <$> (ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (draw (x.2.1, x.2.2.2))) else pure (id x)) =
      fun x => ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (coordinateRound draw x) := by
    funext x
    by_cases hx : x.1 = 0 <;> simp [coordinateRound, hx]
  rw [hrhs] at hbranch
  refine ⟨ct, ct + 3 * cw + cn + 10, ht, hbranch.mono fun x => ?_⟩
  let w := (encNat (b x.2.2.2)).length
  let total := activeDrawClock t x + size x + w + 1
  have hc : size x + 1 ≤ total := by dsimp only [total]; omega
  have h1 : 1 ≤ total := by dsimp only [total]; omega
  calc
    _ ≤ ct * total + (3 * cw + cn) * total + 10 * total := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc) ?_)
        (by simpa using Nat.mul_le_mul_left 10 h1)
      by_cases hx : x.1 = 0
      · simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        exact (Nat.mul_le_mul_left cn hc).trans
          (Nat.mul_le_mul_right total (Nat.le_add_left _ _))
      · simp only [hx, ne_eq, not_false_eq_true, decide_true, ite_true]
        have hcost : size x + t (x.2.1, x.2.2.2) + (2 * size x + 1 + w) + 1 ≤ 3 * total := by
          dsimp only [total, activeDrawClock]
          rw [ite_eq_right hx]
          omega
        exact (Nat.mul_le_mul_left cw hcost).trans (by rw [Nat.add_mul]; nlinarith)
    _ = _ := by change _ = (ct + 3 * cw + cn + 10) * total; ring

private def coordinateStateLengthBound {σ : Type} (e : σ ↪ List Bool) (b : σ → ℕ)
    (a : CoordinateState σ) : ℕ :=
  4 * (a.1 + a.2.1) +
    2 * ((encList encNat a.2.2.1).length + a.1 * (2 * (encNat (b a.2.2.2)).length + 1)) +
    (e a.2.2.2).length + 3

private def coordinateStateRoundBudget {σ : Type} (e : σ ↪ List Bool) (b : σ → ℕ)
    (t : ℕ × σ → ℕ) (a : CoordinateState σ) : ℕ :=
  coordinateDrawClock (fun p => t (a.2.1 + p.1, p.2)) (a.1, a.2.2.2) +
    coordinateStateLengthBound e b a + (encNat (b a.2.2.2)).length + 1

private theorem exists_tidy_coordinateStateLoop {σ : Type} {e : σ ↪ List Bool}
    {draw : ℕ × σ → ProbComp ℕ} {t : ℕ × σ → ℕ} {b : σ → ℕ}
    (hdraw : ComputesTidilyInTimeOn (Operation := Empty) (encProd encNat e) encNat t
      (fun p => ProbOracleComp.sample (draw p)))
    (hb : ∀ (p : ℕ × σ) (v : ℕ), v ∈ (draw p).eval.support → v ≤ b p.2) :
    ∃ C, ComputesTidilyInTimeOn (Operation := Empty) (encCoordinateState e) (encList encNat)
      (fun a => C * ((a.1 + 1) * coordinateStateRoundBudget e b t a))
      (fun a => ProbOracleComp.sample
        ((fun x : CoordinateState σ => x.2.2.1) <$> OracleComp.iterate a.1 (coordinateRound draw) a)) := by
  let st := encCoordinateState e
  let countBits (a : CoordinateState σ) := (encNat (b a.2.2.2)).length
  let L := coordinateStateLengthBound e b
  let maxDraw (a : CoordinateState σ) := (Finset.range a.1).sup (fun i => t (a.2.1 + i, a.2.2.2))
  let sumTime := coordinateStateRoundBudget e b t
  let inv (a : CoordinateState σ) (i : ℕ) (x : CoordinateState σ) : Prop :=
    x.1 + i = a.1 ∧ x.2.1 = a.2.1 + i ∧ x.2.2.2 = a.2.2.2 ∧
      (encList encNat x.2.2.1).length ≤ (encList encNat a.2.2.1).length + i * (2 * countBits a + 1)
  let step (x : CoordinateState σ) : FunctionOracleComp Empty (CoordinateState σ) :=
    ProbOracleComp.sample (coordinateRound draw x)
  obtain ⟨ct, cs, htest, hstep⟩ := exists_tidy_coordinateRound hdraw hb
  let roundTime (a : CoordinateState σ) := (2 * ct + cs) * sumTime a
  have hnext (x : CoordinateState σ) (hx : x.1 ≠ 0) (y : CoordinateState σ)
      (hy : y ∈ OracleComp.support (step x)) :
      ∃ v, v ≤ b x.2.2.2 ∧ y = nextCoordinateState x v := by
    simp only [step, ProbOracleComp.sample_eq_liftLeft, OracleComp.support_liftLeft,
      coordinateRound, ite_eq_right hx] at hy
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    exact ⟨v, hb (x.2.1, x.2.2.2) v (by rwa [ProbComp.support_eval]), rfl⟩
  have hbase (a : CoordinateState σ) : inv a 0 a := by simp [inv]
  have hpreserve (a : CoordinateState σ) (i : ℕ) (x : CoordinateState σ)
      (hi : i < a.1) (hx : inv a i x) (y : CoordinateState σ)
      (hy : y ∈ OracleComp.support (step x)) : inv a (i + 1) y := by
    obtain ⟨hrem, hidx, hctx, hlength⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hnext x (by omega) y hy
    have hvsize : (encNat v).length ≤ countBits a :=
      length_encNat_mono (hctx ▸ hv)
    refine ⟨by dsimp only [nextCoordinateState]; omega, by simp [nextCoordinateState, hidx, Nat.add_assoc],
      hctx, ?_⟩
    simp only [nextCoordinateState, encList_append, List.length_append, Cslib.Encoding.length_encList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton,
      Nat.add_zero] at hlength ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbound (a : CoordinateState σ) (i : ℕ) (x : CoordinateState σ)
      (hi : i ≤ a.1) (hx : inv a i x) : (st x).length ≤ L a := by
    obtain ⟨hrem, hidx, hctx, hlength⟩ := hx
    have hsize (j : ℕ) : (encNat j).length ≤ j := by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_self j
    have hrem' := (hsize x.1).trans (show x.1 ≤ a.1 + a.2.1 by omega)
    have hidx' := (hsize x.2.1).trans (show x.2.1 ≤ a.1 + a.2.1 by omega)
    have hlength' := hlength.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
    simp only [countBits] at hlength'
    simp only [st, encCoordinateState, length_encProd, L, coordinateStateLengthBound, hctx]
    omega
  have htime (a : CoordinateState σ) (i : ℕ) (x : CoordinateState σ)
      (hi : i ≤ a.1) (hx : inv a i x) :
      2 * (ct * ((st x).length + 1)) +
        cs * (activeDrawClock t x + (st x).length + countBits x + 1) ≤ roundTime a := by
    have hlen := hbound a i x hi hx
    obtain ⟨hrem, hidx, hctx, _⟩ := hx
    have hmax : activeDrawClock t x ≤ maxDraw a := by
      by_cases hz : x.1 = 0
      · simp [activeDrawClock, hz]
      · have hlt : i < a.1 := by omega
        unfold activeDrawClock maxDraw
        rw [ite_eq_right hz, hidx, hctx]
        exact Finset.le_sup (f := fun j => t (a.2.1 + j, a.2.2.2)) (Finset.mem_range.mpr hlt)
    have hbits : countBits x = countBits a := congrArg (fun z => (encNat (b z)).length) hctx
    calc
      _ ≤ 2 * (ct * sumTime a) + cs * sumTime a := by
        have hs : maxDraw a + L a + countBits a + 1 = sumTime a := rfl
        rw [← hs]
        gcongr <;> omega
      _ = _ := by dsimp only [roundTime]; ring
  have hloop := ComputesTidilyInTimeOn.iterate_to_zero (remaining := Prod.fst) hstep
    (fun a he => by have := congrArg List.length he; simp [encCoordinateState] at this)
    htest (fun x hpos y hy => by
      obtain ⟨v, -, rfl⟩ := hnext x (Nat.ne_of_gt hpos) y hy
      dsimp only [nextCoordinateState]
      omega) inv hbase hpreserve htime hbound
  have hcounts : ComputableInO (fun x : CoordinateState σ => x.2.2.1) st (encList encNat)
      (fun x => (st x).length) (fun x => (st x).length) :=
    (ComputableInO.snd encNat (encProd encNat (encProd (encList encNat) e))).snd'.fst'
  obtain ⟨co, hout⟩ := exists_tidy_map_inO (u := L) hloop hcounts (fun a _ oracle s z hz => by
    have hz' := ProbOracleComp.mem_support_of_mem oracle hz
    have hzInv := OracleComp.iterate_invariant (inv a) (hbase a)
      (fun i x hi hx => hpreserve a i x hi hx) z.1 hz'
    exact hbound a _ _ le_rfl hzInv)
  have hfunction (a : CoordinateState σ) :
      ((fun x : CoordinateState σ => x.2.2.1) <$> OracleComp.iterate a.1 step a) =
        ProbOracleComp.sample ((fun x : CoordinateState σ => x.2.2.1) <$>
          OracleComp.iterate a.1 (coordinateRound draw) a) := by
    rw [ProbOracleComp.sample_map, sample_iterate]
  change ComputesTidilyInTimeOn (Operation := Empty) st (encList encNat) _
    (fun a => (fun x : CoordinateState σ => x.2.2.1) <$> OracleComp.iterate a.1 step a) at hout
  simp only [hfunction] at hout
  refine ⟨co * (2 * ct + cs + 69), hout.mono fun a => ?_⟩
  let total := (a.1 + 1) * sumTime a
  have hsum : L a + 1 ≤ sumTime a := by
    simp only [sumTime, coordinateStateRoundBudget, L]
    omega
  have hsmall : L a + 1 ≤ total := hsum.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hround : roundTime a + 10 * L a + 33 ≤ (2 * ct + cs + 43) * sumTime a := by
    calc
      _ ≤ roundTime a + 10 * sumTime a + 33 * sumTime a := by
        gcongr <;> omega
      _ = _ := by dsimp only [roundTime]; ring
  have hmain :
      (a.1 + 1) * (roundTime a + 10 * L a + 33) + 8 * L a + 17 + (L a + 1) ≤
        (2 * ct + cs + 69) * total := by
    calc
      _ ≤ (a.1 + 1) * ((2 * ct + cs + 43) * sumTime a) + 8 * total + 17 * total + total := by
        gcongr <;> omega
      _ = _ := by dsimp only [total]; ring
  calc
    _ ≤ co * ((2 * ct + cs + 69) * total) := by
      apply Nat.mul_le_mul_left
      simpa only [Nat.add_assoc] using hmain
    _ = _ := by simp only [total, sumTime, Nat.mul_assoc]

/-- Collect the coordinate counts within an explicit clock. The retained context is charged
linearly per coordinate, and the draw cost is the maximum over the requested indices. -/
theorem exists_tidy_collectCounts {σ : Type} {e : σ ↪ List Bool}
    {draw : ℕ × σ → ProbComp ℕ} {t : ℕ × σ → ℕ} {b : σ → ℕ}
    (hdraw : ComputesTidilyInTimeOn (Operation := Empty) (encProd encNat e) encNat t
      (fun p => ProbOracleComp.sample (draw p)))
    (hb : ∀ (p : ℕ × σ) (v : ℕ), v ∈ (draw p).eval.support → v ≤ b p.2) :
    ∃ C degree : ℕ, ComputesTidilyInTimeOn (Operation := Empty) (encProd encUnary e) (encList encNat)
      (fun p => C * ((p.1 + 1) * (coordinateDrawClock t p + (p.1 + 1) ^ degree +
        (p.1 + 1) * ((encNat (b p.2)).length + 1) + (e p.2).length + 1)))
      (fun p => ProbOracleComp.sample (collectCounts draw p)) := by
  let input := encProd encUnary e
  let st := encCoordinateState e
  obtain ⟨Tinit, Sinit, hTi, _, hconvert⟩ := ComputableInPolyTime.unary_to_binary.exists_computableInO
  have hTi' : PolyBounded (fun d : ℕ => d) Tinit := by
    simpa only [encUnary_apply, List.length_replicate] using hTi
  obtain ⟨ci, degree, hinitclock⟩ := hTi'.exists_le
  have hsmall : ComputableInO (fun s : σ => (0, [], s)) e
      (encProd encNat (encProd (encList encNat) e)) (fun x => (e x).length)
      (fun x => (e x).length) := by
    have hz : ComputableInDegree (fun _ : σ => 0) e encNat 1 0 := .const 0
    have hn : ComputableInDegree (fun _ : σ => []) e (encList encNat) 1 0 := .const []
    have hid : ComputableInDegree (fun s : σ => s) e e 1 1 := .of_eq fun _ => rfl
    exact .of_linear (hz.prod (hn.prod hid))
  have hinit : ComputableInO initialCoordinateState input st
      (fun p => (input p).length + Tinit p.1 + (input p).length)
      (fun p => (input p).length + Sinit p.1 + (input p).length) :=
    (hconvert.comp (ComputableInO.fst encUnary e)).prod
      (hsmall.comp_linear (ComputableInO.snd encUnary e))
  obtain ⟨cl, hloop⟩ := exists_tidy_coordinateStateLoop hdraw hb
  obtain ⟨cp, hcomp⟩ := exists_tidy_preprocess_inO hloop hinit
  change ComputesTidilyInTimeOn (Operation := Empty) input (encList encNat) _
    (fun p => ProbOracleComp.sample ((fun x : CoordinateState σ => x.2.2.1) <$>
      OracleComp.iterate p.1 (coordinateRound draw) (initialCoordinateState p))) at hcomp
  simp only [finish_collectCounts] at hcomp
  refine ⟨cp * (ci + 6 + cl * 11), degree, hcomp.mono fun p => ?_⟩
  let B := (encNat (b p.2)).length
  let P := (p.1 + 1) * (B + 1)
  let units := coordinateDrawClock t p + (p.1 + 1) ^ degree + P + (e p.2).length + 1
  let total := (p.1 + 1) * units
  have hd : p.1 + 1 ≤ P := Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
  have hB : B + 1 ≤ P := Nat.le_mul_of_pos_left _ (Nat.succ_pos p.1)
  have hacc : p.1 * (2 * B + 1) ≤ 2 * P := calc
    _ ≤ (p.1 + 1) * (2 * (B + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by dsimp only [P]; ring
  have hboundLoop :
      cl * ((p.1 + 1) * coordinateStateRoundBudget e b t (initialCoordinateState p)) ≤
        cl * 11 * total := by
    have hcore : coordinateStateRoundBudget e b t (initialCoordinateState p) ≤ 11 * units := by
      simp only [coordinateStateRoundBudget, coordinateStateLengthBound, initialCoordinateState,
        Nat.add_zero, Nat.zero_add, encList_nil, List.length_nil]
      change coordinateDrawClock t p +
        (4 * p.1 + 2 * (p.1 * (2 * B + 1)) + (e p.2).length + 3) + B + 1 ≤ _
      dsimp only [units]
      omega
    calc
      _ ≤ cl * ((p.1 + 1) * (11 * units)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcore)
      _ = _ := by dsimp only [total]; ring
  have hlen : (input p).length + (input p).length + 1 ≤ 6 * units := by
    simp only [input, length_encProd, encUnary_apply, List.length_replicate, units]
    omega
  have hfront : (input p).length + Tinit p.1 + (input p).length + 1 ≤ (ci + 6) * total := by
    have ho : units ≤ total := Nat.le_mul_of_pos_left _ (Nat.succ_pos p.1)
    have hp : (p.1 + 1) ^ degree ≤ units := by dsimp only [units]; omega
    have hcalc := Nat.add_le_add ((hinitclock p.1).trans
      (Nat.mul_le_mul_left ci (hp.trans ho))) (hlen.trans (Nat.mul_le_mul_left 6 ho))
    rw [Nat.add_mul]
    omega
  change cp * ((input p).length + Tinit p.1 + (input p).length +
      cl * ((p.1 + 1) * coordinateStateRoundBudget e b t (initialCoordinateState p)) + 1) ≤
    (cp * (ci + 6 + cl * 11)) * total
  calc
    _ = cp * (((input p).length + Tinit p.1 + (input p).length + 1) +
      cl * ((p.1 + 1) * coordinateStateRoundBudget e b t (initialCoordinateState p))) := by
        rw [Nat.add_right_comm _ (cl * _) 1]
    _ ≤ cp * ((ci + 6) * total + cl * 11 * total) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hfront hboundLoop)
    _ = _ := by ring

end LevelledHE.Lib.AmpSizeAlt

end
