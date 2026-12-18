module

public import LevelledHE.Lib.SESecurity.Modular
public import LevelledHE.Lib.SECycle.ShiftLaw
import LevelledHE.Sanity.Samplers
import CslibFrontier.Computability.Circuit.Boolean.Gates
import CslibFrontier.Computability.Circuit.Boolean.Substitution

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM Lib.SESecurity

private def nandBlock {n k : ℕ} (C : NandCircuit n k) : Circuit Boolean.signature n k :=
  (C.simulate (fun _ => Boolean.nandCircuit)).comp
    (Boolean.substituteCircuit (Fin.append Sum.inl (![Sum.inr false, Sum.inr true])))

@[simp] private theorem nandBlock_size {n k : ℕ} (C : NandCircuit n k) :
    (nandBlock C).size = 2 + 2 * C.size := by
  simp [nandBlock]

@[simp] private theorem nandBlock_eval {n k : ℕ} (C : NandCircuit n k) (x : Fin n → Bool) :
    (nandBlock C).eval Boolean.interpretation x = C.eval x := by
  unfold nandBlock NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_simulate _ _ (by
    intro op x
    funext j
    exact Boolean.eval_nandCircuit x j)]
  congr 1
  rw [Boolean.eval_substituteCircuit]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Boolean.substitute]
  · fin_cases i <;> simp [Boolean.substitute]

private theorem bit_extends {k : ℕ} (f : Fin k ↪ Fin (k + k)) (u N a : ℕ)
    (hN : N < 2 ^ k) (x : Fin (k + k) → Bool)
    (hx : ∀ i, x (f i) = N.testBit i) :
    (Boolean.substituteCircuit (fun i : Fin u =>
      if h : i.val + a < k then Sum.inl (f ⟨i.val + a, h⟩) else Sum.inr false)).eval
        Boolean.interpretation x = bitsOf u (N / 2 ^ a) := by
  rw [Boolean.eval_substituteCircuit]
  funext i
  rw [bitsOf, Nat.testBit_div_two_pow]
  by_cases h : i.val + a < k
  · simp [Boolean.substitute, h, hx]
  · have hb : N.testBit (i.val + a) = false := Nat.testBit_lt_two_pow
      (hN.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [Boolean.substitute, h, hb]

/-- The exact arithmetic shift for two width-`4t` input fields, with one gate left
for the true flag used by the table-free IND-CPA view. -/
theorem exists_lastResidueShift (t : ℕ) (ht : 0 < t) :
    let k := 4 * t
    ∃ C : Circuit Boolean.signature (k + k) k,
      C.size + 1 ≤ SE.keyCycleShiftBudget t ∧
      ∀ N B : ℕ, 1 < N → N < 2 ^ k → B < 2 ^ k → B < N ^ 2 →
        C.eval Boolean.interpretation (Fin.append (bitsOf k N) (bitsOf k B)) =
          bitsOf k (B * (1 + N * (N / 2)) % N ^ 2) := by
  let k := 4 * t
  let w := SE.simWordWidth t
  have hkw : k ≤ w := by dsimp [k, w, SE.simWordWidth]; omega
  have hw : 0 < w := by dsimp [w, SE.simWordWidth]; omega
  let add := rippleAdder w
  let mulMod := simMulMod t true
  let Nword (a : ℕ) : Circuit Boolean.signature (k + k) w := Boolean.substituteCircuit fun i =>
    if h : i.val + a < k then Sum.inl (Fin.castAdd k ⟨i.val + a, h⟩) else Sum.inr false
  let Bword : Circuit Boolean.signature (k + k) w := Boolean.substituteCircuit fun i =>
    if h : i.val + 0 < k then Sum.inl (Fin.natAdd k ⟨i.val + 0, h⟩) else Sum.inr false
  let one : Circuit Boolean.signature (k + k) w := Boolean.substituteCircuit fun i =>
    Sum.inr ((1 : ℕ).testBit i)
  let prod := (nandBlock (wordProduct w)).comp ((Nword 0).append (Nword 1))
  let sum := (Circuit.wiring Boolean.signature Fin.castSucc).comp
    ((nandBlock add).comp (one.append prod))
  let result := (nandBlock mulMod).comp ((Nword 0).append (Bword.append sum))
  let C := (Circuit.wiring Boolean.signature (Fin.castLE hkw)).comp result
  refine ⟨C, ?_, ?_⟩
  · simp only [C, result, sum, prod, one, Nword, Bword, Circuit.size_comp, Circuit.size_append,
      Circuit.size_wiring, Boolean.size_substituteCircuit, nandBlock_size, Nat.add_zero,
      SE.keyCycleShiftBudget]
    have hsc := wordProduct_size_le w hw
    have hm : mulMod.size ≤ 64 * w ^ 2 := simMulMod_size_le t ht true
    have ha : add.size = 9 * w := rippleAdder_size w
    change _ ≤ 2 ^ 14 * w ^ 2
    have hwl : w ≤ w ^ 2 := Nat.le_self_pow (by decide) _
    have hwp : 1 ≤ w ^ 2 := hw.trans_le hwl
    norm_num
    omega
  · intro N B hN hNw hBw hB
    let x := Fin.append (bitsOf k N) (bitsOf k B)
    have hNread (a : ℕ) : (Nword a).eval Boolean.interpretation x = bitsOf w (N / 2 ^ a) :=
      bit_extends (Fin.castAddEmb k) w N a hNw x (by simp [x, bitsOf])
    have hBread : Bword.eval Boolean.interpretation x = bitsOf w B := by
      refine (bit_extends (Fin.natAddEmb k) w B 0 hBw x (fun i => ?_)).trans (by simp)
      change (Fin.append (bitsOf k N) (bitsOf k B)) (Fin.natAdd k i) = _
      exact Fin.append_right _ _ _
    have hone : one.eval Boolean.interpretation x = bitsOf w 1 := by
      dsimp only [one]
      rw [Boolean.eval_substituteCircuit]
      rfl
    have hpow : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hkw
    have hNwide := hNw.trans_le hpow
    have hN2 : N ^ 2 < 2 ^ w := by
      have h := Nat.pow_lt_pow_left hNw (by decide : 2 ≠ 0)
      rw [← pow_mul] at h
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [k, w, SE.simWordWidth]; omega))
    have hsumBound : 1 + N * (N / 2) < N ^ 2 := by
      have hi : N / 2 + 1 ≤ N := by omega
      have hstep := Nat.mul_le_mul_left N hi
      rw [Nat.mul_add, Nat.mul_one, ← pow_two] at hstep
      omega
    have hprodWide : N * (N / 2) < 2 ^ w := (by omega : N * (N / 2) < N ^ 2).trans hN2
    have hprod : prod.eval Boolean.interpretation x = bitsOf w (N * (N / 2)) := by
      simp only [prod, Circuit.eval_comp, Circuit.eval_append, nandBlock_eval, hNread, pow_zero,
        Nat.div_one, pow_one]
      exact wordProduct_eval w N (N / 2) hNwide hprodWide
    have hsum : sum.eval Boolean.interpretation x = bitsOf w (1 + N * (N / 2)) := by
      simp only [sum, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append, nandBlock_eval,
        hone, hprod]
      have h1 : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
      have h := rippleAdder_eval w 1 _ h1 hprodWide
      change add.eval _ = _ at h
      rw [h]
      rfl
    have hf : mulMod.eval (Fin.append (bitsOf w N) (Fin.append (bitsOf w B) (bitsOf w (1 + N * (N / 2))))) =
        bitsOf w (B * (1 + N * (N / 2)) % N ^ 2) :=
      simMulMod_eval t ht true N B (1 + N * (N / 2)) hN.pos hNw hB hsumBound
    change C.eval Boolean.interpretation x = _
    simp only [C, result, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append, nandBlock_eval,
      hNread, pow_zero, Nat.div_one, hBread, hsum]
    rw [hf]
    rfl

private theorem bitsOf_natOfBits_ofFn {k : ℕ} (x : BitString k) :
    bitsOf k (natOfBits (List.ofFn x)) = x := by
  rw [Sanity.Samplers.natOfBits_ofFn]
  funext i
  exact Nat.testBit_ofBits_lt _ _ i.isLt

private theorem ofFn_word_slice {n k offset : ℕ} (hoff : offset + k ≤ n)
    {word : List Bool} (hlen : word.length = n) :
    List.ofFn (fun i : Fin k => BitString.ofList n word ⟨offset + i.val, by omega⟩) =
      (word.drop offset).take k := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop, hlen]; omega) ?_
  intro i hi hj
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, BitString.ofList, List.getElem_take, List.getElem_drop]
  exact List.getD_eq_getElem _ _ (by omega)

/-- Wire the public modulus and final residue to the arithmetic shift, and preserve all
preceding bits. The gate bound does not depend on the number of table rows. -/
theorem exists_keyCycleShiftCircuit (t n : ℕ) (ht : 0 < t) (hk : 4 * t ≤ n) :
    ∃ C : Circuit Boolean.signature n n,
      C.size + 1 ≤ SE.keyCycleShiftBudget t ∧
      ∀ word : List Bool, word.length = n →
        let N := natOfBits (word.take (4 * t))
        let B := natOfBits (word.drop (n - 4 * t))
        1 < N → N < 2 ^ (4 * t) → B < 2 ^ (4 * t) → B < N ^ 2 →
        C.eval Boolean.interpretation (BitString.ofList n word) = BitString.ofList n (SE.keyCycleShift t word) := by
  let k := 4 * t
  obtain ⟨R, hRsize, hR⟩ := exists_lastResidueShift t ht
  let first : Fin k → Fin n := fun i => ⟨i, i.isLt.trans_le hk⟩
  let last : Fin k → Fin n := fun i => ⟨n - k + i, by omega⟩
  let pref : Fin (n - k) → Fin n := fun i => ⟨i, i.isLt.trans_le (Nat.sub_le _ _)⟩
  let R' := R.comp ((Circuit.wiring Boolean.signature first).append (Circuit.wiring Boolean.signature last))
  let changeWord := (Circuit.wiring Boolean.signature pref).append R'
  let C := (Circuit.wiring Boolean.signature (Fin.cast (Nat.sub_add_cancel hk).symm)).comp changeWord
  refine ⟨C, ?_, ?_⟩
  · simpa only [C, changeWord, R', Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      Nat.add_zero, Nat.zero_add] using hRsize
  · intro word hword N B hN hNw hBw hB
    let x := BitString.ofList n word
    have hfirst : List.ofFn (x ∘ first) = word.take k := by
      simpa only [x, first, Function.comp_def, Nat.zero_add, List.drop_zero] using ofFn_word_slice (n := n) (k := k)
        (offset := 0) (by omega) hword
    have hlast : List.ofFn (x ∘ last) = word.drop (n - k) := by
      have hlen : (word.drop (n - k)).length ≤ k := by simp only [List.length_drop, hword]; omega
      simpa only [x, last, Function.comp_def, List.take_of_length_le hlen] using ofFn_word_slice
        (n := n) (k := k) (offset := n - k) (by omega) hword
    have hpref : List.ofFn (x ∘ pref) = word.take (n - k) := by
      simpa only [x, pref, Function.comp_def, Nat.zero_add, List.drop_zero] using ofFn_word_slice (n := n) (k := n - k)
        (offset := 0) (by omega) hword
    have hnBits : x ∘ first = bitsOf k N := by
      change x ∘ first = bitsOf k (natOfBits (word.take k))
      rw [← hfirst, bitsOf_natOfBits_ofFn]
    have hbBits : x ∘ last = bitsOf k B := by
      change x ∘ last = bitsOf k (natOfBits (word.drop (n - k)))
      rw [← hlast, bitsOf_natOfBits_ofFn]
    have hshift := hR N B hN hNw hBw hB
    let shifted := B * (1 + N * (N / 2)) % N ^ 2
    have hwShift : SE.keyCycleShift t word = List.ofFn (Fin.append (x ∘ pref) (bitsOf k shifted)) := by
      rw [List.ofFn_fin_append, hpref]
      simp only [SE.keyCycleShift, hword, k, shifted, B, N, writeBits]
      rfl
    change C.eval Boolean.interpretation x = _
    simp only [C, changeWord, R', Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      hnBits, hbBits, hwShift]
    have hshift' : R.eval Boolean.interpretation (Fin.append (bitsOf k N) (bitsOf k B)) =
        bitsOf k shifted := hshift
    rw [hshift']
    funext i
    simp only [Function.comp_apply, Fin.cast, BitString.ofList]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact (Nat.sub_add_cancel (show k ≤ n from hk)).symm ▸ i.isLt),
      List.getElem_ofFn]

theorem keyCycleView_encoded_fields (t : ℕ) (v : SE.KeyCycleView)
    (hN : v.publicData.N < 2 ^ (4 * t)) (hB : v.challenge.2 < 2 ^ (4 * t)) :
    natOfBits ((SE.encKeyCycleView t v).take (4 * t)) = v.publicData.N ∧
      natOfBits ((SE.encKeyCycleView t v).drop ((SE.encKeyCycleView t v).length - 4 * t)) =
        v.challenge.2 := by
  let k := 4 * t
  let pref := SE.publicResiduesWord t v.publicData ++ v.table.flatMap (SE.pairWord t) ++
    writeBits k v.challenge.1
  have hword : SE.encKeyCycleView t v = pref ++ writeBits k v.challenge.2 := by
    simp only [SE.encKeyCycleView, SE.pairWord, pref, k, List.append_assoc]
  have hfirst : (SE.encKeyCycleView t v).take k = writeBits k v.publicData.N := by
    simp only [SE.encKeyCycleView, SE.publicResiduesWord, List.append_assoc, k]
    exact List.take_left' (Sanity.Levelled.length_writeBits _ _)
  refine ⟨?_, ?_⟩
  · rw [hfirst, Sanity.Levelled.natOfBits_writeBits hN]
  · rw [hword, List.length_append, Sanity.Levelled.length_writeBits, Nat.add_sub_cancel,
      List.drop_left, Sanity.Levelled.natOfBits_writeBits hB]

theorem keyCycleView_encoded_field_bounds {P : SE.PrimeSampler} {π : SE.TransitionParams}
    (ht : π.t ∈ P.lengths) (z : Bool) {v : SE.KeyCycleView}
    (hv : v ∈ (SE.keyCycleView P π (SE.keyCycleChallenge z)).support) :
    let w := SE.encKeyCycleView π.t v
    let N := natOfBits (w.take (4 * π.t))
    let B := natOfBits (w.drop (w.length - 4 * π.t))
    1 < N ∧ N < 2 ^ (4 * π.t) ∧ B < 2 ^ (4 * π.t) ∧ B < N ^ 2 := by
  simp only [SE.keyCycleView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨⟨N, g, x⟩, hdraw, table, _, c, hc, rfl⟩ := hv
  have hmod := (seddhSetup_support ht hdraw).1
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
  have hN2 := modulus_squared_lt_word_bound hmod
  have hNw : N < 2 ^ (4 * π.t) := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hN2
  have hBc := keyCycleChallenge_high_support hN.pos g x z hc
  have hBw := hBc.trans hN2
  let view : SE.KeyCycleView := ⟨⟨N, g, SE.publicPower N g x⟩, table, c⟩
  let w := SE.encKeyCycleView π.t view
  have hf := keyCycleView_encoded_fields π.t view hNw hBw
  let n := natOfBits (w.take (4 * π.t))
  let b := natOfBits (w.drop (w.length - 4 * π.t))
  change 1 < n ∧ n < 2 ^ (4 * π.t) ∧ b < 2 ^ (4 * π.t) ∧ b < n ^ 2
  dsimp only [n, b, w]
  rw [hf.1, hf.2]
  exact ⟨hN, hNw, hBw, hBc⟩

theorem keyCycleGame_encoded_field_bounds {P : SE.PrimeSampler} {lam : ℕ} (hd : SE.KeyCycleDefined P lam)
    (z : Bool) {word : List Bool} (hw : word ∈ (SE.keyCycleGame P lam z).support) :
    let t := (SE.params lam).t
    let N := natOfBits (word.take (4 * t))
    let B := natOfBits (word.drop (word.length - 4 * t))
    1 < N ∧ N < 2 ^ (4 * t) ∧ B < 2 ^ (4 * t) ∧ B < N ^ 2 := by
  let π := (SE.params lam).toTransitionParams
  have hlaw : SE.keyCycleGame P lam z =
      (SE.keyCycleView P π (SE.keyCycleChallenge z)).map (SE.encKeyCycleView π.t) :=
    keyCycleGameWith_of_defined (P := P) (lam := lam) (π := π) hd.1 hd.2 _
  rw [hlaw, PMF.mem_support_map_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact keyCycleView_encoded_field_bounds (π := π) hd.2 z hv

end LevelledHE.Lib.SECycle

end
