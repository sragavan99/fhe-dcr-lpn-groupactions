module

public import LevelledHE.Lib.GRead.ExpansionRead
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Tactic.Realize

@[expose] public section

namespace LevelledHE.Lib.GRead

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Parameters for extracting one lane's assignment digits from a mask. -/
structure DigitArgs where
  mask : ℕ
  bits : ℕ
  primes : ℕ
  lane : ℕ
  modulus : ℕ

word_enc_structure encDigitArgs : DigitArgs where
  mask : wordWords,
  bits : wordWords,
  primes : wordWords,
  lane : wordWords,
  modulus : wordWords

instance : WordEncoding DigitArgs := ⟨5, encDigitArgs⟩

/-- Extract the next digit and add it to the lane's table sum. -/
def digitSumStep (a : DigitArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (d, (k, total)) := a
  let shift := (d.lane * d.primes + k) * d.bits
  let digit := (d.mask >>> shift) % d.modulus
  pure (k + 1, total + digit)

/-- Bounds needed to realize the digit extraction's arithmetic instructions. -/
def DigitSumStepSafe (w : ℕ) (a : DigitArgs × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let (d, (k, total)) := a
  0 < d.modulus ∧ Fits w 1 ∧ Fits w (k + 1) ∧
    Fits w (d.lane * d.primes + k) ∧ Fits w ((d.lane * d.primes + k) * d.bits) ∧
    Fits w (total + (d.mask >>> ((d.lane * d.primes + k) * d.bits)) % d.modulus)

private theorem digitSumStep_realizes :
    Realizes .exact digitSumStep WordEncoding.encode WordEncoding.encode DigitSumStepSafe (fun _ _ => 0) := by
  unfold digitSumStep
  realize
  all_goals
    obtain ⟨hd, _, hk, hbase, hshift, hsum⟩ := h
    first | exact hd.ne' | exact hk | exact hbase | exact hshift | exact hsum

/-- Sum the packed assignment digits at one lane position. -/
def digitSumProg (d : DigitArgs) : Memory.Prog ℕ := do
  let result ← iterate digitSumStep d d.primes (0, 0)
  pure result.2

/-- Instruction safety domain of the digit sum. -/
def DigitSumSafe (w : ℕ) (d : DigitArgs) (s : Memory.State) : Prop :=
  iterationSafe digitSumStep DigitSumStepSafe w d d.primes (0, 0) s

/-- Realize the digit sum with one arithmetic step per prime. -/
theorem digitSumProg_realizes :
    Realizes .exact digitSumProg WordEncoding.encode wordWords DigitSumSafe (fun d _ => d.primes) := by
  unfold digitSumProg
  realize [digitSumStep_realizes]

  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    exact le_rfl

/-- The sum program uses no memory and returns the arithmetic sum of the packed digits. -/
theorem digitSumProg_spec {w : ℕ} (d : DigitArgs) (s : Memory.State)
    (hmod : 0 < d.modulus) (hfit₁ : Fits w (d.primes + 1))
    (hfit₂ : Fits w ((d.lane + 1) * d.primes * (d.bits + 1)))
    (hfit₃ : Fits w ((d.primes + 1) * d.modulus)) :
    DigitSumSafe w d s ∧ Memory.FramedTriple w s (digitSumProg d) 0 ∅
      (fun r t => r = ∑ k ∈ Finset.range d.primes,
        (d.mask >>> ((d.lane * d.primes + k) * d.bits)) % d.modulus ∧ t = s) := by
  let digit (k : ℕ) := (d.mask >>> ((d.lane * d.primes + k) * d.bits)) % d.modulus
  obtain ⟨hsafe, hspec⟩ := Memory.FramedTriple.iterate (body := digitSumStep)
    (safe := DigitSumStepSafe) (d := d) (c := 0) (n := d.primes) (a₀ := (0, 0))
    (S := ∅) (Q := fun (r : ℕ × ℕ) t => r.2 = ∑ k ∈ Finset.range d.primes, digit k ∧ t = s)
    (fun k (a : ℕ × ℕ) t => a.1 = k ∧ a.2 = ∑ j ∈ Finset.range k, digit j ∧ t = s)
    ⟨rfl, by simp, rfl⟩
    (fun k hk ⟨i, acc⟩ t ⟨hi, ha, ht⟩ _ => by
      dsimp only at hi ha
      subst i
      have hbase : d.lane * d.primes + k ≤ (d.lane + 1) * d.primes := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hk.le _
      have hshift₂ : (d.lane * d.primes + k) * d.bits ≤
          (d.lane + 1) * d.primes * (d.bits + 1) := Nat.mul_le_mul hbase (Nat.le_succ _)
      have hacc : acc ≤ k * d.modulus := by
        rw [ha]
        calc
          _ ≤ ∑ _j ∈ Finset.range k, d.modulus := Finset.sum_le_sum fun i _ => (Nat.mod_lt _ hmod).le
          _ = _ := by simp
      have hadd : acc + digit k ≤ (d.primes + 1) * d.modulus := by
        calc
          _ ≤ k * d.modulus + d.modulus := Nat.add_le_add hacc (Nat.mod_lt _ hmod).le
          _ ≤ _ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hk.le)
      have hbfit : (d.lane + 1) * d.primes ≤ (d.lane + 1) * d.primes * (d.bits + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      refine ⟨⟨hmod, hfit₁.of_le (by omega), hfit₁.of_le (by omega),
        hfit₂.of_le (hbase.trans hbfit), hfit₂.of_le hshift₂, hfit₃.of_le hadd⟩, ?_⟩
      rw [show digitSumStep (d, k, acc) = pure (k + 1, acc + digit k) from rfl]
      refine Memory.FramedTriple.pure ⟨rfl, ?_, ht⟩
      rw [Finset.sum_range_succ, ha])
    (fun _ _ h _ => h.2)
  refine ⟨hsafe, ?_⟩
  unfold digitSumProg
  refine (Memory.FramedTriple.call (c₂ := 0) (k := fun result => pure result.2)
    (Q := fun r t => r = ∑ k ∈ Finset.range d.primes, digit k ∧ t = s) hspec subset_rfl
    (fun _ _ h _ => Memory.FramedTriple.pure h)).mono (by simp) (fun _ _ h => h)

end LevelledHE.Lib.GRead

end
