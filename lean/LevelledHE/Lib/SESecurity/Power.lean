module

public import LevelledHE.Lib.SESecurity.Modular

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith SE

/-- Each power step squares the accumulator and conditionally multiplies by the base.
Both copies of the square reuse the accumulator supplied as an input wire. -/
private def powStep (w : ℕ) : NandCircuit (w + (w + (w + 1))) w :=
  let input := w + (w + (w + 1))
  let modulus : NandCircuit input w := nandWiring (Sum.inl ∘ Fin.castAdd (w + (w + 1)))
  let base : NandCircuit input w :=
    nandWiring (Sum.inl ∘ Fin.natAdd w ∘ Fin.castAdd (w + 1))
  let accum : NandCircuit input w :=
    nandWiring (Sum.inl ∘ Fin.natAdd w ∘ Fin.natAdd w ∘ Fin.castAdd 1)
  let digit : NandCircuit input 1 := nandWiring (Sum.inl ∘ Fin.natAdd w ∘ Fin.natAdd w ∘ Fin.natAdd w)
  let sq := nandComp (wordMulMod w) (modulus.append (accum.append accum))
  let prod := nandComp (wordMulMod w) (modulus.append (sq.append base))
  nandComp (wordSelect w) (sq.append (prod.append digit))

private theorem powStep_size (w : ℕ) (hw : 0 < w) : (powStep w).size ≤ 163 * w ^ 2 := by
  simp only [powStep, nandComp_size, Circuit.size_append, nandWiring_size, Nat.zero_add,
    Nat.add_zero, wordSelect_size]
  have h := wordMulMod_size_le w hw
  have hW : w ≤ w ^ 2 := by nlinarith
  omega

private theorem powStep_eval (w m x r : ℕ) (b : Bool) (hm : 0 < m)
    (hmw : 2 * m ≤ 2 ^ w) (hm2 : m ^ 2 < 2 ^ w) (hx : x < m) (hr : r < m) :
    (powStep w).eval (Fin.append (bitsOf w m) (Fin.append (bitsOf w x)
      (Fin.append (bitsOf w r) (fun _ => b)))) =
      bitsOf w (r ^ 2 * x ^ b.toNat % m) := by
  have hm' : m < 2 ^ w := by omega
  have hrr : r * r < 2 ^ w := by
    rw [pow_two] at hm2
    exact (Nat.mul_lt_mul_of_lt_of_le hr hr.le hm).trans hm2
  have hrs : r * r % m < m := Nat.mod_lt _ hm
  have hsx : r * r % m * x < 2 ^ w := by
    rw [pow_two] at hm2
    exact (Nat.mul_lt_mul_of_lt_of_le hrs hx.le hm).trans hm2
  simp only [powStep, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
    Sum.elim_inl, Fin.append_left, Fin.append_right]
  rw [wordMulMod_eval w m r r hm hmw (hr.trans hm') hrr,
    wordMulMod_eval w m (r * r % m) x hm hmw (hrs.trans hm') hsx, wordSelect_eval]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, pow_zero, Nat.mul_one, pow_two]
  · simp only [ite_true, Bool.toNat_true, pow_one, pow_two, Nat.mod_mul_mod]

private def powPrefix (w : ℕ) : (j : ℕ) → (j ≤ w) → NandCircuit (w + (w + w)) w
  | 0, _ =>
    nandComp (wordRemainder w)
      (nandWiring (Fin.addCases (fun i : Fin w => Sum.inr ((1 : ℕ).testBit i))
        (Sum.inl ∘ Fin.castAdd (w + w))))
  | j + 1, hj =>
    let input := w + (w + w)
    let modulus : NandCircuit input w := nandWiring (Sum.inl ∘ Fin.castAdd (w + w))
    let base : NandCircuit input w := nandWiring (Sum.inl ∘ Fin.natAdd w ∘ Fin.castAdd w)
    let digit : NandCircuit input 1 := nandWiring (fun _ =>
      Sum.inl (Fin.natAdd w (Fin.natAdd w ⟨w - (j + 1), by omega⟩)))
    nandComp (powStep w) (modulus.append (base.append ((powPrefix w j (by omega)).append digit)))

private theorem powPrefix_size (w j : ℕ) (hw : 0 < w) (hj : j ≤ w) :
    (powPrefix w j hj).size ≤ w * (19 * (w + 1) + 4 * w) + j * (163 * w ^ 2) := by
  induction j with
  | zero => simp [powPrefix]
  | succ j ih =>
    simp only [powPrefix, nandComp_size, Circuit.size_append, nandWiring_size, Nat.zero_add,
      Nat.add_zero]
    rw [Nat.add_mul j 1, Nat.one_mul]
    have h := (ih (by omega : j ≤ w))
    have hs := powStep_size w hw
    omega

private theorem powPrefix_eval (w j m x e : ℕ) (hw : 0 < w) (hj : j ≤ w) (hm : 0 < m)
    (hmw : 2 * m ≤ 2 ^ w) (hm2 : m ^ 2 < 2 ^ w) (hx : x < m) (he : e < 2 ^ w) :
    (powPrefix w j hj).eval (Fin.append (bitsOf w m) (Fin.append (bitsOf w x) (bitsOf w e))) =
      bitsOf w (x ^ (e / 2 ^ (w - j)) % m) := by
  induction j with
  | zero =>
    simp only [powPrefix, nandComp_eval, Nat.sub_zero, Nat.div_eq_of_lt he, pow_zero]
    have hInput :
        (nandWiring (Fin.addCases (fun i : Fin w => Sum.inr ((1 : ℕ).testBit i))
          (Sum.inl ∘ Fin.castAdd (w + w)))).eval
          (Fin.append (bitsOf w m) (Fin.append (bitsOf w x) (bitsOf w e))) =
          Fin.append (bitsOf w 1) (bitsOf w m) := by
      rw [nandWiring_eval]
      funext i
      induction i using Fin.addCases with
      | left i => simp only [Fin.addCases_left, Sum.elim_inr, id_eq, Fin.append_left]; rfl
      | right i =>
        simp only [Fin.addCases_right, Function.comp_apply, Sum.elim_inl, Fin.append_right,
          Fin.append_left]
    rw [hInput, wordRemainder_eval w 1 m (Nat.one_lt_two_pow (by omega)) hm hmw]
  | succ j ih =>
    let k := w - (j + 1)
    have hk : w - j = k + 1 := by dsimp only [k]; omega
    have hrem : x ^ (e / 2 ^ (w - j)) % m < m := Nat.mod_lt _ hm
    simp only [powPrefix, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
      Sum.elim_inl, Fin.append_left, Fin.append_right, ih (by omega)]
    have hEval := powStep_eval w m x (x ^ (e / 2 ^ (w - j)) % m) (e.testBit k)
      hm hmw hm2 hx hrem
    change (powStep w).eval (Fin.append (bitsOf w m) (Fin.append (bitsOf w x)
      (Fin.append (bitsOf w (x ^ (e / 2 ^ (w - j)) % m)) (fun _ => e.testBit k)))) =
      bitsOf w (x ^ (e / 2 ^ k) % m)
    let r := x ^ (e / 2 ^ (w - j))
    rw [hEval]
    change bitsOf w ((r % m) ^ 2 * x ^ (e.testBit k).toNat % m) = _
    rw [Nat.mul_mod ((r % m) ^ 2), ← Nat.pow_mod r 2 m, ← Nat.mul_mod]
    dsimp only [r]
    rw [← pow_mul, ← pow_add]
    congr 2
    rw [hk, Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]
    apply congrArg (fun a : ℕ => x ^ a)
    have h := Nat.mod_add_div (e / 2 ^ k) 2
    omega

private def wordPowMod (w : ℕ) : NandCircuit (w + (w + w)) w :=
  powPrefix w w le_rfl

private theorem wordPowMod_size (w : ℕ) (hw : 0 < w) : (wordPowMod w).size ≤ 205 * w ^ 3 := by
  have h := powPrefix_size w w hw le_rfl
  have hw₂ : w ^ 2 ≤ w ^ 3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hw
  have hw₁ : w ≤ w ^ 2 := by nlinarith
  change (wordPowMod w).size ≤ _ at h
  nlinarith only [h, hw₂, hw₁]

private theorem wordPowMod_eval (w m x e : ℕ) (hw : 0 < w) (hm : 0 < m)
    (hmw : 2 * m ≤ 2 ^ w) (hm2 : m ^ 2 < 2 ^ w) (hx : x < m) (he : e < 2 ^ w) :
    (wordPowMod w).eval (Fin.append (bitsOf w m) (Fin.append (bitsOf w x) (bitsOf w e))) =
      bitsOf w (x ^ e % m) := by
  simpa only [wordPowMod, Nat.sub_self, pow_zero, Nat.div_one] using
    powPrefix_eval w w m x e hw le_rfl hm hmw hm2 hx he

/-- Square-and-multiply with the loop initialized at `1 % N²`, also valid for `N = 1`. -/
@[no_expose] def simPowMod (t : ℕ) :
    let w := simWordWidth t
    NandCircuit (w + (w + w)) w :=
  let w := simWordWidth t
  let modulus := nandComp (wordSquare w) (nandWiring (Sum.inl ∘ Fin.castAdd (w + w)))
  let args := nandWiring (Sum.inl ∘ Fin.natAdd w)
  nandComp (wordPowMod w) (modulus.append args)

theorem simPowMod_size_le (t : ℕ) (ht : 0 < t) : (simPowMod t).size ≤ 216 * simWordWidth t ^ 3 := by
  let w := simWordWidth t
  have hw : 0 < w := by dsimp only [w, simWordWidth]; omega
  have h₁ := wordSquare_size_le w hw
  have h₂ := wordPowMod_size w hw
  have hw₂ : w ^ 2 ≤ w ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hw
  change (simPowMod t).size ≤ 216 * w ^ 3
  simp only [simPowMod, nandComp_size, Circuit.size_append, nandWiring_size, Nat.zero_add, Nat.add_zero]
  change (wordSquare w).size + (wordPowMod w).size ≤ 216 * w ^ 3
  omega

theorem simPowMod_eval (t : ℕ) (ht : 0 < t) (N x e : ℕ) (hN : 0 < N) (hN' : N < 2 ^ (4 * t))
    (hx : x < N ^ 2) (he : e < 2 ^ simWordWidth t) :
    let w := simWordWidth t
    (simPowMod t).eval (Fin.append (bitsOf w N) (Fin.append (bitsOf w x) (bitsOf w e))) =
      bitsOf w (x ^ e % N ^ 2) := by
  let w := simWordWidth t
  have hw : 0 < w := by dsimp only [w, simWordWidth]; omega
  obtain ⟨hm, hmw, hm2⟩ := simModulus_bounds t N ht hN hN' true
  change 0 < N ^ 2 at hm
  change 2 * N ^ 2 ≤ 2 ^ w at hmw
  have hN2 : N ^ 2 < 2 ^ w := by omega
  have hNw : N < 2 ^ w := hN'.trans_le (Nat.pow_le_pow_right (by decide) (by
    dsimp only [w, simWordWidth]; omega))
  simp only [simPowMod, nandComp_eval, nandAppend_eval, nandWiring_eval, Function.comp_apply,
    Sum.elim_inl, Fin.append_left, Fin.append_right]
  rw [wordSquare_eval w N hNw hN2]
  exact wordPowMod_eval w (N ^ 2) x e hw hm hmw hm2 hx he

end LevelledHE.Lib.SESecurity

end
