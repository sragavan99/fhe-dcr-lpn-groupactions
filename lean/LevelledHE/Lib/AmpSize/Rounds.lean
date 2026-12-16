module

public import LevelledHE.Lib.AmpSize.Streaming
public import LevelledHE.Lib.AmpSizeAlt.RetainedCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-! Explicit clocks for streaming repetitions with a fixed context and a bounded accumulator. -/

@[expose] public section

namespace LevelledHE.Lib.AmpSize

open Cslib Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM
open Turing.MultiTapePTM.Internal.Oracle

/-- Lift a deterministic computation to a tidy probabilistic phase at its explicit clock. -/
theorem exists_tidy_pure_of_inO {α β Op : Type} [DecidableEq Op] [Finite Op]
    {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} {T S : α → ℕ} (hf : ComputableInO f ei eo T S) :
    ∃ c, ComputesTidilyInTimeOn (Operation := Op) ei eo (fun a => c * (T a + 1))
      (fun a => pure (f a)) := by
  obtain ⟨c, ⟨_, _, _, M, hM⟩, _⟩ := MultiTapeTM.Internal.NormalForm.inO hf
  refine ⟨c, inferInstance, _, _, inferInstance, ofDeterministic M, fun a => ?_⟩
  simpa only [map_pure] using ComputesTidily.of_deterministic (Operation := Op) (hM a)

private abbrev RepeatState (δ σ : Type) := ℕ × (δ × σ)

/-- Frame the binary countdown, accumulator and copied context. -/
def repeatEncoding {δ σ : Type} (acc : δ ↪ List Bool) (context : σ ↪ List Bool) :
    (ℕ × (δ × σ)) ↪ List Bool :=
  encProd encNat (encProd acc context)

private def repeatRound {δ σ Op : Type} (draw : σ → FunctionOracleComp Op Bool)
    (update : δ → Bool → δ) (state : RepeatState δ σ) :
    FunctionOracleComp Op (RepeatState δ σ) :=
  (fun b => (state.1 - 1, update state.2.1 b, state.2.2)) <$> draw state.2.2

private theorem iterate_repeatRound {δ σ Op : Type} (draw : σ → FunctionOracleComp Op Bool)
    (update : δ → Bool → δ) (k : ℕ) (state : RepeatState δ σ) :
    OracleComp.iterate k (repeatRound draw update) state =
      (fun x => (state.1 - k, x, state.2.2)) <$>
        OracleComp.iterate k (fun x => update x <$> draw state.2.2) state.2.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ih, bind_map_left, map_bind]
    simp only [repeatRound, Functor.map_map, Nat.sub_sub]

private theorem repeatRound_clock {δ σ Op : Type} [DecidableEq Op]
    {acc : δ ↪ List Bool} {context : σ ↪ List Bool}
    {update : δ → Bool → δ} {draw : σ → FunctionOracleComp Op Bool} {t : σ → ℕ}
    (hupdate : ComputableInDegree (fun p : δ × Bool => update p.1 p.2)
      (encProd acc encBool) acc 1 1) (hdraw : ComputesTidilyInTimeOn context encBool t draw) :
    ∃ c, ComputesTidilyInTimeOn (repeatEncoding acc context) (repeatEncoding acc context)
      (fun p => c * (t p.2.2 + 3 * (repeatEncoding acc context p).length + 3))
      (repeatRound draw update) := by
  let e := repeatEncoding acc context
  let pair := encProd acc context
  let input := encProd e encBool
  have hprepare' : ComputableInO (fun p : RepeatState δ σ => p.2.2) e context
      (fun p => (e p).length) (fun p => (e p).length) :=
    ComputableInO.of_linear ((ComputableInDegree.snd encNat pair).snd')
  have hkeep : ComputableInO (fun p : RepeatState δ σ => delimit (e p)) e encBits
      (fun p => (e p).length) (fun p => (e p).length) :=
    ComputableInO.of_linear (.of_delimit fun _ => rfl)
  have hs := ComputableInDegree.fst e encBool
  have hb := ComputableInDegree.snd e encBool
  have hcount := ComputableInDegree.natPred_le hs.fst' (by decide : max 1 1 ≤ 1) (by decide : 1 ≤ 1)
  have hacc := hupdate.comp (hs.snd'.fst'.prod hb)
  have hpost : ComputableInDegree
      (fun p : RepeatState δ σ × Bool => (p.1.1 - 1, update p.1.2.1 p.2, p.1.2.2))
      input e 1 1 := hcount.prod (hacc.prod hs.snd'.snd')
  obtain ⟨c, hc⟩ := LevelledHE.Lib.AmpSizeAlt.exists_computesTidily_map_with_retained
    (post := fun p : RepeatState δ σ × Bool => (p.1.1 - 1, update p.1.2.1 p.2, p.1.2.2))
    (finish := fun p => 2 * (e p).length + 2)
    hdraw hprepare' hkeep (ComputableInO.of_linear hpost) (fun p _ _ _ z _ => by
      simp only [Cslib.Encoding.length_encProd, encBool_apply, List.length_singleton]
      omega)
  refine ⟨c, hc.mono fun p => Nat.mul_le_mul_left c ?_⟩
  dsimp only [e]
  omega

private theorem repeatEncoding_ne_nil {δ σ : Type} (acc : δ ↪ List Bool)
    (context : σ ↪ List Bool) (p : RepeatState δ σ) : repeatEncoding acc context p ≠ [] := by
  intro hz
  have hlen := congrArg List.length hz
  simp [repeatEncoding] at hlen

/-- Repeat a fixed Boolean experiment with one binary countdown and an updated accumulator. The
clock is linear in the number of rounds times the sum of the experiment clock and the largest
encoded state. The context is only copied. -/
theorem exists_tidy_repeatAccumulate {δ σ Op : Type} [DecidableEq Op] [Finite Op]
    {acc : δ ↪ List Bool} {context : σ ↪ List Bool}
    {update : δ → Bool → δ} {draw : σ → FunctionOracleComp Op Bool} {t : σ → ℕ}
    {L : ℕ × (δ × σ) → ℕ}
    (hupdate : ComputableInDegree (fun p : δ × Bool => update p.1 p.2) (encProd acc encBool) acc 1 1)
    (hdraw : ComputesTidilyInTimeOn context encBool t draw)
    (hL : ∀ (a : ℕ × (δ × σ)) (c : ℕ) (outcomes : List Bool),
      c ≤ a.1 → outcomes.length ≤ a.1 →
      (repeatEncoding acc context (c, outcomes.foldl update a.2.1, a.2.2)).length ≤ L a) :
    ∃ C, ComputesTidilyInTimeOn (repeatEncoding acc context) acc
      (fun a => C * ((a.1 + 1) * (t a.2.2 + L a + 1)))
      (fun a => OracleComp.iterate a.1 (fun x => update x <$> draw a.2.2) a.2.1) := by
  let e := repeatEncoding acc context
  let pair := encProd acc context
  let body := repeatRound draw update
  let test (x : RepeatState δ σ) : List Bool := if x.1 = 0 then [] else [true]
  have htest : ComputableInDegree test e encBits 1 1 := by
    have hcase := ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits)
      (fun b : Bool => if b then [] else [true])
    exact ((hcase.comp (ComputableInDegree.natIsZero.comp (ComputableInDegree.fst encNat pair))).mono
      (by decide) (by decide)).of_enc_eq (fun x => by simp [test])
  obtain ⟨ct, ht⟩ := exists_tidy_pure_of_inO (Op := Op) (ComputableInO.of_linear htest)
  obtain ⟨cs, hs⟩ := repeatRound_clock hupdate hdraw
  let invariant (a : RepeatState δ σ) (i : ℕ) (x : RepeatState δ σ) :=
    x.1 ≤ a.1 ∧ x.2.2 = a.2.2 ∧
      ∃ outcomes : List Bool, outcomes.length = i ∧ x.2.1 = outcomes.foldl update a.2.1
  have hbase (a : RepeatState δ σ) : invariant a 0 a := ⟨le_rfl, rfl, [], rfl, rfl⟩
  have hpreserve (a : RepeatState δ σ) (i : ℕ) (x : RepeatState δ σ) (hi : i < a.1)
      (hx : invariant a i x) (y : RepeatState δ σ) (hy : y ∈ OracleComp.support (body x)) :
      invariant a (i + 1) y := by
    obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨hrem, hctx, outcomes, hlen, hfold⟩ := hx
    refine ⟨(Nat.sub_le _ _).trans hrem, hctx, outcomes ++ [b], ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hlen]
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
  have hbound (a : RepeatState δ σ) (i : ℕ) (x : RepeatState δ σ) (hi : i ≤ a.1)
      (hx : invariant a i x) : (e x).length ≤ L a := by
    obtain ⟨hrem, hctx, outcomes, hlen, hfold⟩ := hx
    have h := hL a x.1 outcomes hrem (hlen ▸ hi)
    simpa only [← hfold, ← hctx, Prod.mk.eta] using h
  let sumTime (a : RepeatState δ σ) := t a.2.2 + L a + 1
  let roundTime (a : RepeatState δ σ) := (2 * ct + 3 * cs) * sumTime a
  have hclock (a : RepeatState δ σ) (i : ℕ) (x : RepeatState δ σ) (hi : i ≤ a.1)
      (hx : invariant a i x) :
      2 * (ct * ((e x).length + 1)) + cs * (t x.2.2 + 3 * (e x).length + 3) ≤ roundTime a := by
    have hle := hbound a i x hi hx
    calc
      _ ≤ 2 * (ct * sumTime a) + cs * (3 * sumTime a) := by
        rw [hx.2.1]
        gcongr <;> dsimp only [sumTime] <;> omega
      _ = _ := by dsimp only [roundTime]; ring
  have hloop := ComputesTidilyInTimeOn.iterate_to_zero (remaining := Prod.fst) hs
    (repeatEncoding_ne_nil acc context) ht
    (fun x hpos y hy => by
      obtain ⟨b, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      change x.1 - 1 + 1 = x.1
      omega)
    invariant hbase hpreserve hclock hbound
  have hout : ComputableInO (fun p : RepeatState δ σ => p.2.1) e acc
      (fun p => (e p).length) (fun p => (e p).length) :=
    ComputableInO.of_linear ((ComputableInDegree.snd encNat pair).fst')
  obtain ⟨co, ho⟩ := exists_tidy_pure_of_inO (Op := Op) hout
  have hcomp := hloop.bind (u := fun a => co * (L a + 1)) ho (fun a State oracle s z hz => by
    have hz' := ProbOracleComp.mem_support_of_mem oracle hz
    have hzInv := OracleComp.iterate_invariant (invariant a) (hbase a)
      (fun i x hi hx => hpreserve a i x hi hx) z.1 hz'
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hbound a _ _ le_rfl hzInv) 1))
  have hprogram : (fun a => OracleComp.iterate a.1 body a >>= fun x => pure x.2.1) =
      (fun a => OracleComp.iterate a.1 (fun x => update x <$> draw a.2.2) a.2.1) := by
    funext a
    rw [bind_pure_comp, iterate_repeatRound, Functor.map_map]
    simp only [id_map']
  rw [hprogram] at hcomp
  refine ⟨5 * (2 * ct + 3 * cs + 68) + co + 9, hcomp.mono fun a => ?_⟩
  let total := (a.1 + 1) * sumTime a
  have hsmall : L a + 1 ≤ total := by
    calc
      _ ≤ sumTime a := by dsimp only [sumTime]; omega
      _ ≤ total := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hstorage : L a ≤ total := by omega
  have hone : 1 ≤ total := by omega
  have hround : roundTime a + 10 * L a + 33 ≤ (2 * ct + 3 * cs + 43) * sumTime a := by
    have hLsum : L a ≤ sumTime a := by dsimp only [sumTime]; omega
    have hpos : 1 ≤ sumTime a := by dsimp only [sumTime]; omega
    calc
      _ ≤ roundTime a + 10 * sumTime a + 33 * sumTime a := by
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hLsum) _)
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 33 hpos)
      _ = _ := by dsimp only [roundTime]; ring
  have hmain : (a.1 + 1) * (roundTime a + 10 * L a + 33) + 8 * L a + 17 ≤
      (2 * ct + 3 * cs + 68) * total := by
    calc
      _ ≤ (a.1 + 1) * ((2 * ct + 3 * cs + 43) * sumTime a) + 8 * total + 17 * total :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hround)
          (Nat.mul_le_mul_left 8 hstorage))
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 17 hone)
      _ = _ := by dsimp only [total]; ring
  change 5 * ((a.1 + 1) * (roundTime a + 10 * L a + 33) + 8 * L a + 17) +
    co * (L a + 1) + 9 ≤ (5 * (2 * ct + 3 * cs + 68) + co + 9) * total
  calc
    _ ≤ 5 * ((2 * ct + 3 * cs + 68) * total) + co * total + 9 * total :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 hmain) (Nat.mul_le_mul_left co hsmall))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 9 hone)
    _ = _ := by ring

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem foldl_addSuccess_le (outcomes : List Bool) (initial : ℕ) :
    outcomes.foldl addSuccess initial ≤ initial + outcomes.length := by
  induction outcomes generalizing initial with
  | nil => simp
  | cons b tail ih =>
    rw [List.foldl_cons, List.length_cons]
    exact (ih _).trans (by cases b <;> simp [addSuccess]; omega)

private theorem addSuccess_degree :
    ComputableInDegree (fun p : ℕ × Bool => addSuccess p.1 p.2)
      (encProd encNat encBool) encNat 1 1 := by
  have hBit := ComputableInDegree.of_finite (encIn := encBool) (encMid := encNat)
    (fun b : Bool => if b = true then 1 else 0)
  exact ComputableInDegree.natAdd_le (ComputableInDegree.fst encNat encBool)
    (hBit.comp (ComputableInDegree.snd encNat encBool)) (by decide) (by decide)

/-- A repeated experiment keeps both its remaining rounds and its current success count in binary.
The context may include an arbitrary advised input whose length is charged linearly. -/
theorem exists_tidy_countSuccesses {σ Op : Type} [DecidableEq Op] [Finite Op]
    {context : σ ↪ List Bool} {draw : σ → FunctionOracleComp Op Bool} {t : σ → ℕ}
    (hdraw : ComputesTidilyInTimeOn context encBool t draw) :
    ∃ C, ComputesTidilyInTimeOn (repeatEncoding encNat context) encNat
      (fun a => C * ((a.1 + 1) * (t a.2.2 + 2 * (encNat a.1).length +
        2 * (encNat (a.2.1 + a.1)).length + (context a.2.2).length + 3)))
      (fun a => OracleComp.iterate a.1 (fun x => addSuccess x <$> draw a.2.2) a.2.1) := by
  obtain ⟨C, h⟩ := exists_tidy_repeatAccumulate
    (L := fun a => 2 * (encNat a.1).length + 2 * (encNat (a.2.1 + a.1)).length +
      (context a.2.2).length + 2) addSuccess_degree hdraw (fun a c outcomes hc houtcomes => by
    have hl := length_encNat_mono hc
    have hf := length_encNat_mono ((foldl_addSuccess_le outcomes a.2.1).trans
      (Nat.add_le_add_left houtcomes _))
    simp only [repeatEncoding, Cslib.Encoding.length_encProd]
    omega)
  refine ⟨C, h.mono fun a => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)⟩
  omega

/-- Validate candidates as soon as they are produced, keeping only the disjunction of their
validation bits and the binary countdown. -/
theorem exists_tidy_anyTrial {σ Op : Type} [DecidableEq Op] [Finite Op]
    {context : σ ↪ List Bool} {draw : σ → FunctionOracleComp Op Bool} {t : σ → ℕ}
    (hdraw : ComputesTidilyInTimeOn context encBool t draw) :
    ∃ C, ComputesTidilyInTimeOn (repeatEncoding encBool context) encBool
      (fun a => C * ((a.1 + 1) * (t a.2.2 + 2 * (encNat a.1).length +
        (context a.2.2).length + 5)))
      (fun a => OracleComp.iterate a.1 (fun x => (fun b => x || b) <$> draw a.2.2) a.2.1) := by
  have hOr : ComputableInDegree (fun b : Bool × Bool => b.1 || b.2)
      (encProd encBool encBool) encBool 1 1 :=
    (ComputableInDegree.of_finite _).mono le_rfl (Nat.zero_le _)
  obtain ⟨C, h⟩ := exists_tidy_repeatAccumulate
    (L := fun a => 2 * (encNat a.1).length + (context a.2.2).length + 4)
    hOr hdraw (fun a c outcomes hc _ => by
      have hl := length_encNat_mono hc
      simp only [repeatEncoding, Cslib.Encoding.length_encProd, encBool_apply, List.length_singleton]
      omega)
  refine ⟨C, h.mono fun a => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)⟩
  omega

end LevelledHE.Lib.AmpSize

end
