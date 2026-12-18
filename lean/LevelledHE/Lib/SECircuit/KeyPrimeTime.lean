module

public import LevelledHE.Defs.SE.LevelledMachines
public import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.GLevelled.Timing
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

@[expose] public section

namespace LevelledHE.Lib.SECircuit

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)
open Polynomial

abbrev KeyPrimeTape := ((ℕ × ℕ) × Option ℕ) × Option ℕ

abbrev encKeyPrimeTape : KeyPrimeTape ↪ List Bool :=
  encProd (encProd encKeyGenInput (encOption encNat)) (encOption encNat)

def keyGenSize (a : ℕ × ℕ) : ℕ := (a.2 + 1) * (a.1 + 1)

/-- For failed setup tests the results of these draws are discarded. The minimum input of
three gives a sampler clock on every scale, and on passing tests the input is exactly t. -/
def keyPrimeLength (a : ℕ × ℕ) : ℕ := max 3 (SE.params a.1).t

theorem keyPrimeLength_of_tests {a : ℕ × ℕ} (h : SE.SetupTests a.1) :
    keyPrimeLength a = (SE.params a.1).t :=
  max_eq_right ((by decide : 3 ≤ 64).trans h.t_ge)

noncomputable def keyPrimeTape (P : SE.PrimeSampler) (a : ℕ × ℕ) : ProbComp KeyPrimeTape := do
  let p ← P.run (keyPrimeLength a)
  let q ← P.run (keyPrimeLength a)
  pure ((a, p), q)

private theorem encKeyGenInput_length (a : ℕ × ℕ) :
    (encKeyGenInput a).length ≤ 3 * keyGenSize a := by
  simp only [encKeyGenInput, length_encProd, encUnary_apply, List.length_replicate]
  have h₁ : a.1 + 1 ≤ keyGenSize a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₂ : a.2 + 1 ≤ keyGenSize a := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

private theorem keyPrimeLength_polyTime : ComputableInPolyTime keyPrimeLength encKeyGenInput encUnary := by
  have ht := paramT_unary.comp (Efficiency.unary_logLam.comp (fst encUnary encUnary))
  exact (unary_max' (const 3) ht).of_enc_eq fun a => by
    simp only [Function.comp_apply, keyPrimeLength, SE.params]

/-- The explicit time schedule composes two calls to the supplied machine. Framing
constants from the explicit-time capture rules are chosen before the sampler. -/
theorem keyPrimeTape_timed (samplerClock : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      TimedOn encKeyGenInput encKeyPrimeTape (keyPrimeTape P)
        (fun _ : Unit => Set.univ) (fun _ a => q.eval (keyGenSize a)) := by
  let encMid := encProd encKeyGenInput (encOption encNat)
  let len := C 3 * X
  have htlen (a : ℕ × ℕ) : (encKeyGenInput a).length ≤ len.eval (keyGenSize a) := by
    simpa only [len, eval_mul, eval_C, eval_X] using encKeyGenInput_length a
  obtain ⟨tLen, htLen⟩ := keyPrimeLength_polyTime.exists_polynomial_eval_length_le X
  let t := tLen.comp len
  have ht (a : ℕ × ℕ) : keyPrimeLength a ≤ t.eval (keyGenSize a) := by
    simp only [t, eval_comp]
    have h := htLen a
    simp only [eval_X, encUnary_apply, List.length_replicate] at h
    exact h.trans (tLen.monotone_eval (htlen a))
  let prime := samplerClock.comp t
  obtain ⟨before, tb, sb, hbefore, hb⟩ := Efficiency.detTimedOn_of_polyTime keyPrimeLength_polyTime
    (U := fun _ : Unit => Set.univ) (size := fun _ => keyGenSize) ⟨len, fun _ a _ => htlen a⟩
  have hprepare2 := keyPrimeLength_polyTime.comp (fst encKeyGenInput (encOption encNat))
  obtain ⟨after, ta, sa, hafter, ha⟩ := Efficiency.detTimedOn_of_polyTime hprepare2
    (U := fun _ : Unit => Set.univ) (size := fun _ a => (encMid a).length)
    ⟨X, fun _ _ _ => by simp only [eval_X, encMid]; exact le_rfl⟩
  obtain ⟨ck, hkeep⟩ := ComputesInTimeOn.keep_input (input := encMid)
  obtain ⟨cb, hbind⟩ := ComputesInTimeOn.bind_with (input := encKeyGenInput)
  let first := 2 * before + prime + 4
  let middle := 2 * len + 1 + first
  let second := C ck * (middle + 1) + 2 * after.comp middle + prime + 4
  let q := C cb * (len + 1) + 2 * first + second + 4
  refine ⟨q, fun P hP => ?_⟩
  obtain ⟨tp, hprime, hp⟩ := P.runsInTime
  have htp (a : ℕ × ℕ) : tp (keyPrimeLength a) ≤ prime.eval (keyGenSize a) := by
    have hs : keyPrimeLength a ∈ ({n : ℕ | 3 ≤ n} : Set ℕ) := by
      change 3 ≤ max 3 (SE.params a.1).t
      exact le_max_left _ _
    have h := hp () (keyPrimeLength a) hs
    rw [hP] at h
    exact h.trans (by
      simp only [prime, eval_comp]
      exact samplerClock.monotone_eval (ht a))
  have hd₁ := hprime.preprocess hbefore
  have hd₂ := hkeep (hprime.preprocess hafter)
  have ht₁ (a : ℕ × ℕ) :
      2 * tb a + tp (keyPrimeLength a) + 4 ≤ first.eval (keyGenSize a) := by
    simp only [first, eval_add, eval_mul, eval_ofNat]
    have h : tb a ≤ before.eval (keyGenSize a) := hb () a (Set.mem_univ a)
    have hp := htp a
    omega
  have hbound₂ (a : ℕ × ℕ) (b : Option ℕ)
      (h : b ∈ (P.run (keyPrimeLength a)).eval.support) :
      ck * ((encMid (a, b)).length + 1) + (2 * ta (a, b) + tp (keyPrimeLength a) + 4) ≤
        second.eval (keyGenSize a) := by
    have hlen : (encMid (a, b)).length ≤ middle.eval (keyGenSize a) := by
      have h0 := (hd₁.length_le a h).trans (ht₁ a)
      have h1 := htlen a
      rw [show (encMid (a, b)).length = 2 * (encKeyGenInput a).length + 1 + (encOption encNat b).length from
        length_encProd encKeyGenInput (encOption encNat) (a, b)]
      simp only [middle, eval_add, eval_mul, eval_ofNat, eval_one]
      omega
    have htail : ta (a, b) ≤ after.eval (middle.eval (keyGenSize a)) :=
      (ha () (a, b) (Set.mem_univ _)).trans (after.monotone_eval hlen)
    have hframe := Nat.mul_le_mul_left ck (Nat.add_le_add_right hlen 1)
    have htailPrime := htp a
    simp only [second, eval_add, eval_mul, eval_C, eval_ofNat, eval_comp, eval_one]
    omega
  have hmachine := hbind (right := encKeyPrimeTape)
    (second := fun a b => (fun c => ((a, b), c)) <$> P.run (keyPrimeLength a))
    (t₂' := fun a => second.eval (keyGenSize a)) hd₁ hd₂ hbound₂
  refine ⟨_, hmachine.congr (fun a => by
    simp only [keyPrimeTape, map_eq_bind_pure_comp]
    rfl), fun _ a _ => ?_⟩
  have hf := Nat.mul_le_mul_left 2 (ht₁ a)
  have hframe := Nat.mul_le_mul_left cb (Nat.add_le_add_right (htlen a) 1)
  simp only [q, eval_add, eval_mul, eval_C, eval_ofNat, eval_one]
  omega

/-- A fixed strict continuation can use the retained security parameter and depth as
well as the prime outputs. Its schedule is bounded using the encoded tape length. -/
theorem keyPrimeTape_bind_timed {β : Type} {out : β ↪ List Bool}
    {finish : KeyPrimeTape → ProbComp β} (samplerClock : Polynomial ℕ)
    (hf : IsPPTOn encKeyPrimeTape out finish) :
    ∃ q : Polynomial ℕ, ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      TimedOn encKeyGenInput out (fun a => keyPrimeTape P a >>= finish)
        (fun _ : Unit => Set.univ) (fun _ a => q.eval (keyGenSize a)) := by
  obtain ⟨p, hp⟩ := keyPrimeTape_timed samplerClock
  obtain ⟨t, ht, hrun⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hf
  obtain ⟨c, d, hb⟩ := ht.exists_le
  let q := 2 * p + C c * (p + 1) ^ d + 4
  refine ⟨q, fun P hP => ?_⟩
  obtain ⟨tr, hmachine, hr⟩ := hp P hP
  let tail (a : ℕ × ℕ) := c * (p.eval (keyGenSize a) + 1) ^ d
  have htail (a : ℕ × ℕ) (x : KeyPrimeTape) (hx : x ∈ (keyPrimeTape P a).eval.support) :
      t x ≤ tail a := by
    have hlen := (hmachine.length_le a hx).trans (hr () a (Set.mem_univ a))
    exact (hb x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
  refine ⟨_, hmachine.bind hrun htail, fun _ a _ => ?_⟩
  simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_ofNat, eval_one, tail]
  have h : tr a ≤ p.eval (keyGenSize a) := hr () a (Set.mem_univ a)
  omega

/-- Specialize the prime tape and a fixed continuation to depth zero for Closed KeyGen. -/
theorem keyPrimeTape_bind_zero_timed {β : Type} {out : β ↪ List Bool}
    {finish : KeyPrimeTape → ProbComp β} (samplerClock : Polynomial ℕ)
    (hf : IsPPTOn encKeyPrimeTape out finish) :
    ∃ q : Polynomial ℕ, ∀ P : SE.PrimeSampler, P.clock = samplerClock →
      TimedOn encUnary out (fun lam => keyPrimeTape P (lam, 0) >>= finish)
        (fun _ : Unit => Set.univ) (fun _ lam => q.eval lam) := by
  obtain ⟨p, hp⟩ := keyPrimeTape_bind_timed samplerClock hf
  have hprep : ComputableInPolyTime (fun lam : ℕ => (lam, 0)) encUnary encKeyGenInput :=
    id'.prod (const 0)
  obtain ⟨q, hq⟩ := Efficiency.detTimedOn_of_polyTime hprep
    (U := fun _ : Unit => Set.univ) (size := fun _ lam => lam)
    ⟨X, fun _ _ _ => by simp [encUnary_apply]⟩
  refine ⟨2 * q + p.comp (X + 1) + 4, fun P hP => ?_⟩
  have h := GLevelled.timedOn_preprocess
    (laterBudget := fun _ lam => (p.comp (X + 1)).eval lam) hq (hp P hP) ?_
  · simpa only [eval_add, eval_mul, eval_ofNat] using h
  · intro _ lam _
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [keyGenSize, eval_comp, eval_add, eval_X, eval_one, Nat.zero_add, Nat.one_mul, le_refl]

end LevelledHE.Lib.SECircuit

end
