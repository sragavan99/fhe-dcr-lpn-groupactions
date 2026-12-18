module

public import LevelledHE.Lib.SESecurity.Power
public import LevelledHE.Lib.SESecurity.CappedRange

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits Arith SE

/-- A circuit computing one simulator register on the designated inputs.
Each block records its own width, gate bound and arithmetic value. -/
structure WordBlock {α : Type} {n : ℕ} (input : α → Fin n → Bool)
    (w : ℕ) (value : α → ℕ) (cost : ℕ) where
  circuit : NandCircuit n w
  size_le : circuit.size ≤ cost
  evaluate : ∀ a, circuit.eval (input a) = bitsOf w (value a)

namespace WordBlock

variable {α : Type} {n w d e : ℕ} {input : α → Fin n → Bool}
variable {x y z : α → ℕ}

/-- Wiring from the designated inputs has zero gate cost. -/
def wire (select : Fin w → Fin n ⊕ Bool)
    (h : ∀ a i, (select i).elim (input a) id = (x a).testBit i) :
    WordBlock input w x 0 :=
  ⟨nandWiring select, by simp, fun a => by rw [nandWiring_eval]; exact funext (h a)⟩

def constant (input : α → Fin n → Bool) (w value : ℕ) :
    WordBlock input w (fun _ => value) 0 :=
  wire (fun i => Sum.inr (value.testBit i)) (fun _ _ => rfl)

def changeValue (X : WordBlock input w x d) (h : ∀ a, x a = y a) : WordBlock input w y d :=
  ⟨X.circuit, X.size_le, fun a => (X.evaluate a).trans (congrArg _ (h a))⟩

def increaseCost (X : WordBlock input w x d) (h : d ≤ e) : WordBlock input w x e :=
  ⟨X.circuit, X.size_le.trans h, X.evaluate⟩

def sliceLow {v : ℕ} (X : WordBlock input w x d) (hv : v ≤ w) : WordBlock input v x d :=
  ⟨nandProject X.circuit (Fin.castLE hv), by simpa using X.size_le, fun a => by
    rw [nandProject_eval, X.evaluate]; rfl⟩

/-- Wiring implements the right shift of a word known to fit its width. -/
def shiftRight (X : WordBlock input w x d) (s : ℕ) (hx : ∀ a, x a < 2 ^ w) :
    WordBlock input w (fun a => x a / 2 ^ s) d :=
  ⟨nandComp (nandWiring fun i => if h : i.val + s < w then Sum.inl ⟨i.val + s, h⟩ else Sum.inr false)
      X.circuit,
    by simpa using X.size_le,
    fun a => by
      rw [nandComp_eval, X.evaluate, nandWiring_eval]
      funext i
      simp only [bitsOf, Nat.testBit_div_two_pow]
      split
      · rfl
      · rename_i h
        exact (Nat.testBit_lt_two_pow ((hx a).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))).symm⟩

def add (X : WordBlock input w x d) (Y : WordBlock input w y e)
    (hx : ∀ a, x a < 2 ^ w) (hy : ∀ a, y a < 2 ^ w) :
    WordBlock input w (fun a => x a + y a) (d + e + 9 * w) :=
  ⟨nandComp (lowAdder w) (X.circuit.append Y.circuit),
    by simpa only [nandComp_size, Circuit.size_append, lowAdder_size] using
      Nat.add_le_add_right (Nat.add_le_add X.size_le Y.size_le) (9 * w),
    fun a => by
      simp only [nandComp_eval, nandAppend_eval, X.evaluate, Y.evaluate]
      exact lowAdder_eval _ _ _ (hx a) (hy a)⟩

def subtract (X : WordBlock input w x d) (Y : WordBlock input w y e)
    (hx : ∀ a, x a < 2 ^ w) (hy : ∀ a, y a < 2 ^ w) (hyx : ∀ a, y a ≤ x a) :
    WordBlock input w (fun a => x a - y a) (d + e + 19 * (w + 1)) :=
  ⟨nandProject (nandComp (wordSubtract w) (X.circuit.append Y.circuit)) Fin.castSucc,
    by simp only [nandProject_size, nandComp_size, Circuit.size_append, wordSubtract_size];
       exact Nat.add_le_add_right (Nat.add_le_add X.size_le Y.size_le) _,
    fun a => by
      simp only [nandProject_eval, nandComp_eval, nandAppend_eval, X.evaluate, Y.evaluate,
        wordSubtract_eval _ _ _ (hx a) (hy a)]
      change bitsOf w (x a + 2 ^ (w + 1) - y a) = bitsOf w (x a - y a)
      have h := hyx a
      rw [show x a + 2 ^ (w + 1) - y a = (x a - y a) + 2 * 2 ^ w by rw [pow_succ]; omega,
        ← bits_of_mod_two_pow w (x a - y a + 2 * 2 ^ w), Nat.add_mul_mod_self_right,
        bits_of_mod_two_pow]⟩

def square (X : WordBlock input w x d) (hw : 0 < w)
    (hx : ∀ a, x a < 2 ^ w) (hx2 : ∀ a, x a ^ 2 < 2 ^ w) :
    WordBlock input w (fun a => x a ^ 2) (d + 11 * w ^ 2) :=
  ⟨nandComp (wordSquare w) X.circuit,
    by rw [nandComp_size]; exact Nat.add_le_add X.size_le (wordSquare_size_le w hw),
    fun a => by rw [nandComp_eval, X.evaluate]; exact wordSquare_eval _ _ (hx a) (hx2 a)⟩

def simPow {t s₁ s₂ s₃ : ℕ} {N x e : α → ℕ}
    (M : WordBlock input (simWordWidth t) N s₁) (X : WordBlock input (simWordWidth t) x s₂)
    (E : WordBlock input (simWordWidth t) e s₃) (ht : 0 < t)
    (hN : ∀ a, 0 < N a) (hN' : ∀ a, N a < 2 ^ (4 * t))
    (hx : ∀ a, x a < N a ^ 2) (he : ∀ a, e a < 2 ^ simWordWidth t) :
    WordBlock input (simWordWidth t) (fun a => x a ^ e a % N a ^ 2)
      (s₁ + (s₂ + s₃) + 216 * simWordWidth t ^ 3) :=
  ⟨nandComp (simPowMod t) (M.circuit.append (X.circuit.append E.circuit)),
    by rw [nandComp_size, Circuit.size_append, Circuit.size_append];
       exact Nat.add_le_add (Nat.add_le_add M.size_le (Nat.add_le_add X.size_le E.size_le))
         (simPowMod_size_le t ht),
    fun a => by
      simp only [nandComp_eval, nandAppend_eval, M.evaluate, X.evaluate, E.evaluate]
      exact simPowMod_eval t ht _ _ _ (hN a) (hN' a) (hx a) (he a)⟩

def simMul {t s₁ s₂ s₃ : ℕ} {N x y : α → ℕ}
    (M : WordBlock input (simWordWidth t) N s₁) (X : WordBlock input (simWordWidth t) x s₂)
    (Y : WordBlock input (simWordWidth t) y s₃) (ht : 0 < t)
    (hN : ∀ a, 0 < N a) (hN' : ∀ a, N a < 2 ^ (4 * t))
    (hx : ∀ a, x a < N a ^ 2) (hy : ∀ a, y a < N a ^ 2) :
    WordBlock input (simWordWidth t) (fun a => x a * y a % N a ^ 2)
      (s₁ + (s₂ + s₃) + 64 * simWordWidth t ^ 2) :=
  ⟨nandComp (simMulMod t true) (M.circuit.append (X.circuit.append Y.circuit)),
    by rw [nandComp_size, Circuit.size_append, Circuit.size_append];
       exact Nat.add_le_add (Nat.add_le_add M.size_le (Nat.add_le_add X.size_le Y.size_le))
         (simMulMod_size_le t ht true),
    fun a => by
      simp only [nandComp_eval, nandAppend_eval, M.evaluate, X.evaluate, Y.evaluate]
      exact simMulMod_eval t ht true _ _ _ (hN a) (hN' a) (hx a) (hy a)⟩

def cappedRange {t k : ℕ} {m : α → ℕ}
    (M : WordBlock input (simWordWidth t) (fun a => m a - 1) k)
    (coins : α → Fin (cappedRangeCoinCount t) → Bool)
    (select : Fin (cappedRangeCoinCount t) → Fin n)
    (hSelect : ∀ a i, input a (select i) = coins a i)
    (hm : ∀ a, 0 < m a) (hm' : ∀ a, m a ≤ 2 ^ simWordWidth t) :
    WordBlock input (simWordWidth t) (fun a => cappedRangeWithCoins t (m a) (List.ofFn (coins a)))
      (k + simWordWidth t * (19 * (simWordWidth t + 1)) +
        t ^ 2 * (8 * simWordWidth t + 19 * (simWordWidth t + 1))) :=
  ⟨nandComp (simCappedRange t) (M.circuit.append (nandWiring (Sum.inl ∘ select))),
    by simp only [nandComp_size, Circuit.size_append, nandWiring_size, Nat.add_zero, simCappedRange_size];
       have h := M.size_le
       omega,
    fun a => by
      simp only [nandComp_eval, nandAppend_eval, M.evaluate, nandWiring_eval, Function.comp_apply,
        Sum.elim_inl, hSelect]
      exact simCappedRange_eval t _ (hm a) (hm' a) (coins a)⟩

private def nandAll (n : ℕ) : List (Fin n) → NandCircuit n 1
  | [] => nandWiring (fun _ => Sum.inr true)
  | i :: is =>
    andGate.comp ((nandWiring (fun _ : Fin 1 => Sum.inl i)).append (nandAll n is))

private theorem nandAll_size (n : ℕ) (is : List (Fin n)) :
    (nandAll n is).size = 2 * is.length := by
  induction is with
  | nil => simp [nandAll]
  | cons i is ih => simp [nandAll, ih, Nat.mul_add, Nat.add_comm]

private theorem nandAll_eval (n : ℕ) (is : List (Fin n)) (x : Fin n → Bool) :
    (nandAll n is).eval x 0 = is.all x := by
  induction is with
  | nil => simp [nandAll]
  | cons i is ih =>
    rw [NandCircuit.eval, nandAll, Circuit.eval_comp, Circuit.eval_append]
    change andGate.eval nandInterpretation
      (Fin.append ((nandWiring (fun _ : Fin 1 => Sum.inl i)).eval x) ((nandAll n is).eval x)) 0 = _
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    simp only [and_gate_eval]
    rw [h0, h1, Fin.append_left, Fin.append_right, ih, nandWiring_eval]
    rfl

private theorem toNat_all {ι : Type} (is : List ι) (f : ι → Bool) :
    (is.all f).toNat = (is.map fun i => (f i).toNat).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.all_cons, List.map_cons, List.prod_cons, ← ih]
    cases f i <;> cases is.all f <;> rfl

/-- The product of selected exponent digits is a one-bit word, obtained by
conjoining the dictionary's selected wires. -/
@[no_expose] noncomputable def monomial {ell : ℕ} (X : WordBlock input w x d) (I : Finset (Fin ell))
    (hell : ell ≤ w) :
    WordBlock input w (fun a => SE.monomialValue (x a) I) (d + 2 * ell) :=
  let select : Fin ell → Fin w := Fin.castLE hell
  let test := nandComp (nandAll w (I.toList.map select)) X.circuit
  let pad : NandCircuit 1 w := nandWiring (fun i => if i.val = 0 then Sum.inl 0 else Sum.inr false)
  ⟨nandComp pad test, by
    have hlen : I.toList.length ≤ ell := by
      simpa using Finset.card_le_univ I
    simp only [pad, test, nandComp_size, nandWiring_size, Nat.add_zero, nandAll_size,
      List.length_map]
    exact Nat.add_le_add X.size_le (Nat.mul_le_mul_left _ hlen), fun a => by
    have hmon :
        ((I.toList.map select).all (bitsOf w (x a))).toNat = SE.monomialValue (x a) I := by
      rw [toNat_all, List.map_map, Finset.prod_map_toList]
      rfl
    simp only [pad, test, nandComp_eval, nandWiring_eval, X.evaluate]
    funext i
    rw [← hmon]
    change (if i.val = 0 then Sum.inl (0 : Fin 1) else Sum.inr false).elim
      ((nandAll w (I.toList.map select)).eval (bitsOf w (x a))) id =
      (((I.toList.map select).all (bitsOf w (x a))).toNat).testBit i
    split_ifs with hi
    · rw [Sum.elim_inl, nandAll_eval, hi]
      cases (I.toList.map select).all (bitsOf w (x a)) <;> decide
    · simp only [Sum.elim_inr, id_eq]
      apply (Nat.testBit_lt_two_pow ?_).symm
      have hPow : 2 ≤ 2 ^ i.val := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i.val)
      cases (I.toList.map select).all (bitsOf w (x a)) <;> simp_all⟩


end WordBlock

/-- A block of the serialized simulator output. -/
structure OutputBlock {α : Type} {n : ℕ} (input : α → Fin n → Bool)
    (value : α → List Bool) (width budget : ℕ) where
  circuit : NandCircuit n width
  size_le : circuit.size ≤ budget
  evaluate : ∀ a, List.ofFn (circuit.eval (input a)) = value a

namespace OutputBlock

variable {α : Type} {n w v d e : ℕ} {input : α → Fin n → Bool}
variable {f g : α → List Bool}
variable {x : α → ℕ}

def changeValue (A : OutputBlock input f w d) (h : ∀ a, f a = g a) :
    OutputBlock input g w d :=
  ⟨A.circuit, A.size_le, fun a => (A.evaluate a).trans (h a)⟩

def changeWidth (A : OutputBlock input f w d) (h : w = v) : OutputBlock input f v d :=
  h ▸ A

def const (input : α → Fin n → Bool) (word : List Bool) :
    OutputBlock input (fun _ => word) word.length 0 :=
  ⟨nandWiring (fun i => Sum.inr (word.get i)), by simp, fun a => by
    simp only [nandWiring_eval, Sum.elim_inr, id_eq]
    exact List.ofFn_get word⟩

def emit (A : WordBlock input w x d) : OutputBlock input (fun a => writeBits w (x a)) w d :=
  ⟨A.circuit, A.size_le, fun a => by rw [A.evaluate]; rfl⟩

def append (A : OutputBlock input f w d) (B : OutputBlock input g v e) :
    OutputBlock input (fun a => f a ++ g a) (w + v) (d + e) :=
  ⟨A.circuit.append B.circuit, by rw [Circuit.size_append]; exact Nat.add_le_add A.size_le B.size_le,
    fun a => by rw [nandAppend_eval, List.ofFn_fin_append, A.evaluate, B.evaluate]⟩

/-- Assemble a list of equally sized fields, charging each circuit once. -/
def concat {ι : Type} (is : List ι) (f : ι → α → List Bool) (A : ∀ i, OutputBlock input (f i) w d) :
    OutputBlock input (fun a => is.flatMap fun i => f i a) (is.length * w) (is.length * d) :=
  match is with
  | [] => by simpa only [List.flatMap_nil, List.length_nil, Nat.zero_mul] using const input []
  | i :: is =>
    have hWidth : w + is.length * w = (i :: is).length * w := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hCost : d + is.length * d = (i :: is).length * d := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    hCost ▸ (append (A i) (concat is f A)).changeWidth hWidth

end OutputBlock


end LevelledHE.Lib.SESecurity

end
