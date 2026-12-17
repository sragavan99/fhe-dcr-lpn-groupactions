module

public import LevelledHE.Lib.SESecurity.SimulatorFields

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib.Circuits SE

private theorem findSome_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Parameters and fixed position of the one-sample simulator. -/
structure SimulatorContext where
  p : SE.SchemeParams
  L : ℕ
  j : ℕ
  b : Bool
  t_pos : 0 < p.t
  ell_le : p.ell ≤ 4 * p.t
  j_pos : 1 ≤ j
  j_le : j ≤ p.U L

namespace SimulatorContext

abbrev Input (S : SimulatorContext) := ChainInput S.p S.L
abbrev w (S : SimulatorContext) := simWordWidth S.p.t
abbrev Word (S : SimulatorContext) (f : S.Input → ℕ) (cost : ℕ) :=
  WordBlock (ChainInput.wires (p := S.p) (L := S.L)) S.w f cost
abbrev Output (S : SimulatorContext) (f : S.Input → List Bool) (width cost : ℕ) :=
  OutputBlock (ChainInput.wires (p := S.p) (L := S.L)) f width cost

def positions (S : SimulatorContext) : List ChainPosition := chainPositions S.p.J (S.p.M S.L)

def targetKey (S : SimulatorContext) : ℕ :=
  (S.positions.getD (S.j - 1) .challenge).keyIndex

def exponentOffset (S : SimulatorContext) (i : ℕ) : ℕ :=
  (if i < S.targetKey then i else i - 1) * S.p.ell

def exponent (S : SimulatorContext) (i : ℕ) (a : S.Input) : ℕ :=
  if i = S.targetKey then 0 else a.tapeNumber (S.exponentOffset i) S.p.ell

def exponents (S : SimulatorContext) (a : S.Input) : List ℕ :=
  (List.range (S.p.M S.L)).map fun i => S.exponent i a

def power (S : SimulatorContext) (i : ℕ) (a : S.Input) : ℕ :=
  if i = S.targetKey then a.field 2 else publicPower a.modulus (a.field 1) (S.exponent i a)

def powers (S : SimulatorContext) (a : S.Input) : List ℕ :=
  (List.range (S.p.M S.L)).map fun i => S.power i a

def plaintext (S : SimulatorContext) (pos : ChainPosition) (a : S.Input) : ℕ :=
  pos.plaintext (SE.dictionaryList S.p.toTransitionParams) a.modulus S.b (S.exponents a)

def rangeOffset (S : SimulatorContext) (i slot : ℕ) : ℕ :=
  (S.p.M S.L - 1) * S.p.ell +
    (3 * (if i + 1 < S.j then i else i - 1) + slot) * cappedRangeCoinCount S.p.t

def drawRange (S : SimulatorContext) (i slot m : ℕ) (a : S.Input) : ℕ :=
  cappedRangeWithCoins S.p.t m ((List.ofFn a.tape).drop (S.rangeOffset i slot))

theorem w_pos (S : SimulatorContext) : 0 < S.w := by
  have h := S.t_pos
  change 0 < 16 * S.p.t
  omega

theorem ell_le_w (S : SimulatorContext) : S.p.ell ≤ S.w := by
  have h := S.ell_le
  change S.p.ell ≤ 16 * S.p.t
  omega

theorem q_le_w (S : SimulatorContext) : 4 * S.p.t ≤ S.w := by
  change 4 * S.p.t ≤ 16 * S.p.t
  omega

theorem w_le_w_sq (S : SimulatorContext) : S.w ≤ S.w ^ 2 := by
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ S.w_pos

theorem w_sq_le_cube (S : SimulatorContext) : S.w ^ 2 ≤ S.w ^ 3 := by
  rw [pow_succ]
  exact Nat.le_mul_of_pos_right _ S.w_pos

theorem t_le_w (S : SimulatorContext) : S.p.t ≤ S.w := by
  change S.p.t ≤ 16 * S.p.t
  omega

theorem field_lt_word (S : SimulatorContext) (i : Fin 5) (a : S.Input) :
    a.field i < 2 ^ S.w :=
  (a.field_lt i).trans_le (Nat.pow_le_pow_right (by decide) S.q_le_w)

theorem modulus_sq_lt_word (S : SimulatorContext) (a : S.Input) : a.modulus ^ 2 < 2 ^ S.w :=
  a.modulus_sq_lt.trans_le (Nat.pow_le_pow_right (by decide) S.q_le_w)

theorem targetKey_lt (S : SimulatorContext) : S.targetKey < S.p.M S.L := by
  have hM : 0 < S.p.M S.L := by unfold SE.SchemeParams.M; omega
  have hlen : S.positions.length = S.p.U S.L := length_chainPositions _ _
  have h := S.j_le
  have hpos := S.j_pos
  have hj : S.j - 1 < S.positions.length := by omega
  unfold targetKey
  rw [List.getD_eq_getElem _ _ hj]
  exact keyIndex_lt_of_mem_chainPositions hM (List.getElem_mem hj)

private theorem exp_end_le (S : SimulatorContext) (i : ℕ) (hi : i < S.p.M S.L)
    (hk : i ≠ S.targetKey) :
    S.exponentOffset i + S.p.ell ≤ chainStepCoinCount S.p S.L := by
  unfold exponentOffset
  let idx := if i < S.targetKey then i else i - 1
  have hidx : idx + 1 ≤ S.p.M S.L - 1 := by
    have h := S.targetKey_lt
    dsimp only [idx]
    split <;> omega
  change idx * S.p.ell + S.p.ell ≤ _
  have hm := Nat.mul_le_mul_right S.p.ell hidx
  rw [Nat.add_mul, Nat.one_mul] at hm
  exact hm.trans (Nat.le_add_right _ _)

@[no_expose] def exponentWord (S : SimulatorContext) (i : ℕ) (hi : i < S.p.M S.L) :
    S.Word (S.exponent i) 0 := by
  by_cases h : i = S.targetKey
  · exact (WordBlock.constant ChainInput.wires S.w 0).changeValue fun a => by simp [exponent, h]
  · exact (ChainInput.tapeNumberBlock S.p S.L (S.exponentOffset i) S.p.ell
      (exp_end_le S i hi h)).changeValue fun a => by simp [exponent, h]

theorem exponent_lt_word (S : SimulatorContext) (i : ℕ) (a : S.Input) :
    S.exponent i a < 2 ^ S.w := by
  by_cases h : i = S.targetKey
  · simp [exponent, h]
  · rw [exponent, ite_eq_right h]
    exact (ChainInput.tapeNumber_lt (S.exponentOffset i) S.p.ell a).trans_le
      (Nat.pow_le_pow_right (by decide) S.ell_le_w)

theorem publicPower_eq_nat (N g x : ℕ) : publicPower N g x = g ^ x % N ^ 2 := by
  rw [publicPower, ← Nat.cast_pow, ZMod.val_natCast]

theorem power_lt (S : SimulatorContext) (i : ℕ) (a : S.Input) :
    S.power i a < a.modulus ^ 2 := by
  by_cases h : i = S.targetKey
  · simpa only [power, ite_eq_left h, ChainInput.field] using a.residue_lt 2 (by decide)
  · rw [power, ite_eq_right h, publicPower_eq_nat]
    exact Nat.mod_lt _ (pow_pos (by have h := a.modulus_one_lt; omega) _)

def powWord (S : SimulatorContext) {x e : S.Input → ℕ} {sx se : ℕ}
    (X : S.Word x sx) (E : S.Word e se) (hx : ∀ a, x a < a.modulus ^ 2)
    (he : ∀ a, e a < 2 ^ S.w) :
    S.Word (fun a => x a ^ e a % a.modulus ^ 2) (sx + se + 216 * S.w ^ 3) :=
  (WordBlock.simPow (ChainInput.fieldBlock S.p S.L 0) X E S.t_pos
    (fun a => (Nat.zero_lt_one.trans a.modulus_one_lt)) ChainInput.modulus_lt hx he).increaseCost (by simp only [Nat.zero_add]; exact le_rfl)

def mulWord (S : SimulatorContext) {x y : S.Input → ℕ} {sx sy : ℕ}
    (X : S.Word x sx) (Y : S.Word y sy) (hx : ∀ a, x a < a.modulus ^ 2)
    (hy : ∀ a, y a < a.modulus ^ 2) :
    S.Word (fun a => x a * y a % a.modulus ^ 2) (sx + sy + 64 * S.w ^ 2) :=
  (WordBlock.simMul (ChainInput.fieldBlock S.p S.L 0) X Y S.t_pos
    (fun a => Nat.zero_lt_one.trans a.modulus_one_lt) ChainInput.modulus_lt hx hy).increaseCost (by simp only [Nat.zero_add]; exact le_rfl)

def powerWord (S : SimulatorContext) (i : ℕ) (hi : i < S.p.M S.L) :
    S.Word (S.power i) (216 * S.w ^ 3) := by
  by_cases h : i = S.targetKey
  · exact ((ChainInput.fieldBlock S.p S.L 2).changeValue (fun a => by simp [power, h])).increaseCost
      (Nat.zero_le _)
  · have hvalue (a : S.Input) :
        (a.field 1) ^ S.exponent i a % a.modulus ^ 2 = S.power i a := by
      simp only [power, ite_eq_right h, publicPower_eq_nat]
    simpa only [Nat.zero_add] using
      (S.powWord (ChainInput.fieldBlock S.p S.L 1) (S.exponentWord i hi)
        (fun a => a.residue_lt 1 (by decide)) (S.exponent_lt_word i)).changeValue hvalue

theorem exponents_getD (S : SimulatorContext) (i : ℕ) (a : S.Input) (hi : i < S.p.M S.L) :
    (S.exponents a).getD i 0 = S.exponent i a := by
  have h : i < (S.exponents a).length := by simpa only [exponents, List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ h]
  simp only [exponents, List.getElem_map, List.getElem_range]

theorem powers_getD (S : SimulatorContext) (i : ℕ) (a : S.Input) (hi : i < S.p.M S.L) :
    (S.powers a).getD i 0 = S.power i a := by
  have h : i < (S.powers a).length := by simpa only [powers, List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ h]
  simp only [powers, List.getElem_map, List.getElem_range]

private theorem plaintext_le (S : SimulatorContext) (pos : ChainPosition) (a : S.Input) :
    S.plaintext pos a ≤ a.modulus := by
  cases pos with
  | challenge =>
    change a.modulus / 2 * S.b.toNat ≤ a.modulus
    cases S.b <;> simp [Nat.div_le_self]
  | table k i =>
    change (∏ j ∈ (SE.dictionaryList S.p.toTransitionParams).getD i ∅,
      (SE.truePoint ((S.exponents a).getD k 0) j).toNat) ≤ a.modulus
    apply le_trans _ a.modulus_one_lt.le
    exact Finset.prod_le_one fun i _ => by cases SE.truePoint ((S.exponents a).getD k 0) i <;> decide

theorem plaintext_lt_word (S : SimulatorContext) (pos : ChainPosition) (a : S.Input) :
    S.plaintext pos a < 2 ^ S.w := (S.plaintext_le pos a).trans_lt (S.field_lt_word 0 a)

noncomputable def plaintextWord (S : SimulatorContext) (pos : ChainPosition) (hp : pos ∈ S.positions) :
    S.Word (S.plaintext pos) (2 * S.w) := by
  cases pos with
  | challenge =>
    cases hb : S.b
    · exact ((WordBlock.constant ChainInput.wires S.w 0).changeValue (fun a => by
        simp [plaintext, ChainPosition.plaintext, hb])).increaseCost (Nat.zero_le _)
    · exact (((ChainInput.fieldBlock S.p S.L 0).shiftRight 1 (S.field_lt_word 0)).changeValue
        (fun a => by simp [plaintext, ChainPosition.plaintext, hb])).increaseCost (Nat.zero_le _)
  | table k i =>
    have hi := ((table_mem_chainPositions S.p.J (S.p.M S.L) k i).mp hp).1
    let I := (SE.dictionaryList S.p.toTransitionParams).getD i ∅
    refine (((S.exponentWord k (by omega)).monomial I S.ell_le_w).changeValue ?_).increaseCost ?_
    · intro a
      simp only [plaintext, ChainPosition.plaintext, S.exponents_getD k a (by omega), I]
    · simp only [Nat.zero_add, SE.SchemeParams.toTransitionParams]
      exact Nat.mul_le_mul_left 2 S.ell_le_w

def onePlusModulus (S : SimulatorContext) :
    S.Word (fun a => 1 + a.modulus) (9 * S.w) := by
  simpa only [Nat.zero_add] using
    (WordBlock.constant ChainInput.wires S.w 1).add (ChainInput.fieldBlock S.p S.L 0)
      (fun _ => Nat.one_lt_two_pow S.w_pos.ne') (S.field_lt_word 0)

theorem onePlusModulus_lt_sq {p : SE.SchemeParams} {L : ℕ} (a : ChainInput p L) : 1 + a.modulus < a.modulus ^ 2 := by
  have h := a.modulus_one_lt
  nlinarith

theorem rangeOffset_end_le (S : SimulatorContext) (i slot : ℕ) (hi : i < S.p.U S.L)
    (hne : i + 1 ≠ S.j) (hs : slot < 3) :
    S.rangeOffset i slot + cappedRangeCoinCount S.p.t ≤ chainStepCoinCount S.p S.L := by
  let off := if i + 1 < S.j then i else i - 1
  have hOff : off + 1 ≤ S.p.U S.L - 1 := by
    have hj := S.j_le
    have hp := S.j_pos
    dsimp only [off]
    split <;> omega
  have hCount := Nat.mul_le_mul_right (cappedRangeCoinCount S.p.t)
    (show 3 * off + slot + 1 ≤ 3 * (S.p.U S.L - 1) by omega)
  rw [Nat.add_mul (3 * off + slot) 1, Nat.one_mul] at hCount
  unfold chainStepCoinCount
  change (S.p.M S.L - 1) * S.p.ell + (3 * off + slot) * cappedRangeCoinCount S.p.t + _ ≤ _
  omega

@[no_expose] def rangeWord (S : SimulatorContext) (i slot : ℕ) (hi : i < S.p.U S.L) (hne : i + 1 ≠ S.j)
    (hs : slot < 3) (square : Bool) :
    S.Word (fun a => S.drawRange i slot (if square then a.modulus ^ 2 else a.modulus) a)
      (160 * S.w ^ 3) := by
  let m (a : S.Input) := if square then a.modulus ^ 2 else a.modulus
  let X : S.Word m (11 * S.w ^ 2) := by
    by_cases h : square
    · have hM (a : S.Input) : a.modulus ^ 2 = m a := (ite_eq_left h).symm
      simpa only [Nat.zero_add] using
        ((ChainInput.fieldBlock S.p S.L 0).square S.w_pos
          (S.field_lt_word 0) S.modulus_sq_lt_word).changeValue hM
    · have hM (a : S.Input) : a.modulus = m a := (ite_eq_right h).symm
      exact ((ChainInput.fieldBlock S.p S.L 0).changeValue hM).increaseCost (Nat.zero_le _)
  have hM (a : S.Input) : 0 < m a := by
    have hp := a.modulus_one_lt
    dsimp only [m]
    split <;> positivity
  have hM' (a : S.Input) : m a < 2 ^ S.w := by
    dsimp only [m]
    split
    · exact S.modulus_sq_lt_word a
    · exact S.field_lt_word 0 a
  let bound := X.subtract (WordBlock.constant ChainInput.wires S.w 1)
    hM' (fun _ => Nat.one_lt_two_pow S.w_pos.ne') (fun a => hM a)
  let start := S.rangeOffset i slot
  have hStart := S.rangeOffset_end_le i slot hi hne hs
  let coins (a : S.Input) := a.rangeTape start hStart
  let select (j : Fin (cappedRangeCoinCount S.p.t)) :
      Fin (20 * S.p.t + chainStepCoinCount S.p S.L) :=
    Fin.natAdd (20 * S.p.t) ⟨start + j.val, by dsimp only [start]; omega⟩
  have hSelect (a : S.Input) (j : Fin (cappedRangeCoinCount S.p.t)) :
      a.wires (select j) = coins a j := by simp only [ChainInput.wires, select, Fin.append_right]; rfl
  refine ((bound.cappedRange coins select hSelect hM (fun a => (hM' a).le)).changeValue ?_).increaseCost ?_
  · intro a
    unfold drawRange
    rw [show (List.ofFn (coins a)) = ((List.ofFn a.tape).drop start).take (cappedRangeCoinCount S.p.t)
      from ChainInput.ofFn_rangeTape start hStart a]
    unfold cappedRangeWithCoins
    congr 1
    apply findSome_congr
    intro row hrow
    have hCap : Nat.clog 2 (m a) ≤ S.w :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (hM' a).le
    have hRemain : S.w ≤ cappedRangeCoinCount S.p.t - row * S.w := by
      have hr := Nat.mul_le_mul_right S.w (Nat.succ_le_of_lt (List.mem_range.mp hrow))
      rw [Nat.succ_mul] at hr
      change S.w ≤ S.p.t ^ 2 * S.w - row * S.w
      omega
    change (if natOfBits ((((List.ofFn a.tape).drop start).take (cappedRangeCoinCount S.p.t)).drop
        (row * S.w) |>.take (Nat.clog 2 (m a))) < m a then _ else _) = _
    rw [List.drop_take, List.take_take, min_eq_left (hCap.trans hRemain), List.drop_drop]
  · have hw := S.w_pos
    have hww := S.w_le_w_sq
    have hww' := S.w_sq_le_cube
    have hMask := Nat.mul_le_mul_left S.w (show 19 * (S.w + 1) ≤ 38 * S.w by omega)
    have hDraw := Nat.mul_le_mul (Nat.pow_le_pow_left S.t_le_w 2)
      (show 8 * S.w + 19 * (S.w + 1) ≤ 46 * S.w by omega)
    change 11 * S.w ^ 2 + 0 + 19 * (S.w + 1) +
      S.w * (19 * (S.w + 1)) + S.p.t ^ 2 * (8 * S.w + 19 * (S.w + 1)) ≤ 160 * S.w ^ 3
    nlinarith only [hw, hww, hww', hMask, hDraw]

end SimulatorContext

end LevelledHE.Lib.SESecurity

end
